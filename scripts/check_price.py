#!/usr/bin/env python3
"""
Multi-ticker price checker — odpalany przez GitHub Actions.

- Czyta data/config.json: lista tickerów, każdy z własnym harmonogramem,
  progami, walutą, źródłem (stooq), opcją weekdaysOnly.
- Dla każdego tickera: jeśli aktualny czas Europe/Warsaw mieści się w jednym
  z jego slotów (z tolerancją 30 min) — pobiera kurs i ewentualnie wysyła push.
- Scheduled run może też nadrobić ostatni pominięty slot z bieżącego dnia,
  jeśli GitHub opóźni lub pominie cron.
- Workflow_dispatch (FORCE_NOTIFY=true) backfilluje najnowszy minięty slot dziś.
- Stan zapisywany do data/last_run.json pod kluczem ticker.id.

Wymagane zmienne środowiskowe (GitHub Secrets):
  VAPID_PRIVATE_KEY  — PEM
  VAPID_PUBLIC_KEY   — URL-safe base64 (informacyjnie)
  VAPID_SUBJECT      — np. mailto:owner@example.com
  FORCE_NOTIFY       — "true" wymusza wysyłkę dla testów (workflow_dispatch)
"""
from __future__ import annotations

import csv
import io
import json
import os
import re
import smtplib
import sys
import time
from email.message import EmailMessage
from statistics import median
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from zoneinfo import ZoneInfo

import requests
from bs4 import BeautifulSoup
from pywebpush import webpush, WebPushException

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
CFG_PATH = DATA / "config.json"
SUB_PATH = DATA / "subscription.json"
STATE_PATH = DATA / "last_run.json"
STATUS_PATH = DATA / "status.json"
MICRO_PATH = DATA / "market_micro.json"

YAHOO_CHART_HOSTS = (
    "https://query1.finance.yahoo.com/v8/finance/chart/{symbol}",
    "https://query2.finance.yahoo.com/v8/finance/chart/{symbol}",
)
YAHOO_USER_AGENT = "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36"
NBP_USD_URL = "https://api.nbp.pl/api/exchangerates/rates/a/usd/?format=json"
ASSET_CLASS_LABELS = {
    "bonds": "Obligacje",
    "equities": "Akcje",
    "gold": "Złoto",
}

WARSAW = ZoneInfo("Europe/Warsaw")
TOLERANCE_MINUTES = 30  # GitHub Actions throttluje cron — daj zapas
HISTORY_DAYS = 5
MICRO_TIMEOUT = 20
MICRO_BOOK_LEVELS = 12
MICRO_TRADES_LIMIT = 25
MICRO_DELAY_MINUTES = 15
MICRO_HISTORY_POINTS = 72
MICRO_VOLUME_SPIKE_MULTIPLIER = 2.5
MICRO_VOLUME_SPIKE_MIN = 1500
MICRO_SOURCES = {
    "oml": {
        "symbol": "OML",
        "book_url": "https://gragieldowa.pl/spolka_arkusz_zl/spolka/oml",
        "trades_url": "https://www.biznesradar.pl/transakcje/OML",
        "trades_fallback_url": "https://gragieldowa.pl/spolka_transakcje/spolka/oml",
    }
}
COINGECKO_IDS = {
    "btc": "bitcoin",
    "btcusd": "bitcoin",
    "bitcoin": "bitcoin",
}
USER_AGENT = "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36"



@dataclass
class Quote:
    symbol: str
    date: str
    time: str
    close: float
    open_: float
    high: float
    low: float
    volume: int


@dataclass
class MicroTrade:
    time: str
    price: float
    volume: int
    timestamp: str


@dataclass
class MicroLevel:
    price: float
    volume: int
    value: float
    orders: int


def log(msg: str) -> None:
    print(f"[checker] {msg}", flush=True)


def load_json(path: Path, default):
    if not path.exists():
        return default
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception as e:
        log(f"WARN: nie mogę zparsować {path.name}: {e}")
        return default


def save_json(path: Path, obj) -> None:
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False), encoding="utf-8")


def normalize_config(cfg: dict) -> list[dict]:
    """Zwraca listę tickerów. Wspiera nowy (tickers: [...]) i stary (płaski) schemat."""
    if isinstance(cfg, dict) and isinstance(cfg.get("tickers"), list):
        return cfg["tickers"]
    # Stary, płaski schemat → wbuduj jednoelementową listę
    return [{
        "id": "oml",
        "name": cfg.get("name", "OML"),
        "ticker": cfg.get("ticker", "OML"),
        "source": cfg.get("source", "stooq"),
        "currency": cfg.get("currency", "PLN"),
        "lower": cfg.get("lower"),
        "upper": cfg.get("upper"),
        "schedule": cfg.get("schedule", ["09:30", "14:30", "17:30"]),
        "weekdaysOnly": cfg.get("weekdaysOnly", True),
    }]


def slot_for_ticker(now: datetime, t: dict) -> str | None:
    if t.get("weekdaysOnly", True) and now.weekday() >= 5:
        return None
    for slot in t.get("schedule", []):
        try:
            hh, mm = map(int, slot.split(":"))
        except ValueError:
            continue
        s = now.replace(hour=hh, minute=mm, second=0, microsecond=0)
        e = s + timedelta(minutes=TOLERANCE_MINUTES)
        if s <= now < e:
            return slot
    return None


def latest_past_slot_for_ticker(now: datetime, t: dict) -> str | None:
    if t.get("weekdaysOnly", True) and now.weekday() >= 5:
        return None
    past = []
    for slot in t.get("schedule", []):
        try:
            hh, mm = map(int, slot.split(":"))
        except ValueError:
            continue
        s = now.replace(hour=hh, minute=mm, second=0, microsecond=0)
        if s <= now:
            past.append((s, slot))
    if not past:
        return None
    return sorted(past)[-1][1]


def latest_unprocessed_past_slot_for_ticker(now: datetime, t: dict, ts: dict) -> str | None:
    if t.get("weekdaysOnly", True) and now.weekday() >= 5:
        return None
    today = now.date().isoformat()
    last_by_slot = ts.get("lastBySlot", {})
    past = []
    for slot in t.get("schedule", []):
        try:
            hh, mm = map(int, slot.split(":"))
        except ValueError:
            continue
        s = now.replace(hour=hh, minute=mm, second=0, microsecond=0)
        if s > now:
            continue
        entry = last_by_slot.get(slot)
        if entry and entry.get("checkedAt", "").startswith(today):
            continue
        past.append((s, slot))
    if not past:
        return None
    return sorted(past)[-1][1]


def fetch_quote_stooq(ticker: str) -> Quote | None:
    url = f"https://stooq.com/q/l/?s={ticker.lower()}&f=sd2t2ohlcv&h&e=csv"
    log(f"GET {url}")
    r = requests.get(url, timeout=15, headers={"User-Agent": USER_AGENT})
    r.raise_for_status()
    rows = list(csv.DictReader(io.StringIO(r.text)))
    if not rows:
        log(f"Brak danych dla {ticker}")
        return None
    row = rows[0]
    if (row.get("Close") or "").upper() in ("N/D", "", "N/A"):
        log(f"Stooq nie zwrócił close dla {ticker}: {row}")
        return None

    def f(x):
        try: return float(x)
        except (TypeError, ValueError): return float("nan")

    def i(x):
        try: return int(x)
        except (TypeError, ValueError): return 0

    return Quote(
        symbol=row.get("Symbol", ticker.upper()),
        date=row.get("Date", ""),
        time=row.get("Time", ""),
        close=f(row.get("Close")),
        open_=f(row.get("Open")),
        high=f(row.get("High")),
        low=f(row.get("Low")),
        volume=i(row.get("Volume")),
    )


def parse_volume_int(text: str) -> int:
    cleaned = normalize_ws(text).replace(" ", "")
    if not cleaned:
        return 0
    # European thousands with dots: e.g. '1.000', '23.852', '1.234.567'
    if re.match(r"^\d{1,3}(\.\d{3})+$", cleaned):
        cleaned = cleaned.replace(".", "")
        try:
            return int(cleaned)
        except ValueError:
            return 0
    # Numbers with commas or decimal dots: e.g. '1,00', '1.0', '100,00', '20.00'
    cleaned = cleaned.replace(",", ".")
    try:
        val = float(cleaned)
        return int(round(val))
    except ValueError:
        return 0


def apply_cumulative_volumes(rows: list[dict]) -> list[dict]:
    # GraGieldowa column 'Wolumen' reports per-trade volume, not cumulative volume.
    return rows


def fetch_quote_gragieldowa(ticker: str, now: datetime | None = None) -> Quote | None:
    ticker_id = ticker.lower()
    url = f"https://gragieldowa.pl/spolka_transakcje/spolka/{ticker_id}"
    soup = fetch_html(url)
    now = now or datetime.now(tz=WARSAW)

    table = None
    for candidate in soup.find_all("table", class_="data maintable"):
        headers = [normalize_ws(th.get_text(" ", strip=True)) for th in candidate.find_all("th")]
        if {"Lp", "Czas", "Kurs", "Wolumen"}.issubset(set(headers)):
            table = candidate
            break
    if table is None:
        log(f"GraGieldowa nie zwróciła tabeli transakcji dla {ticker}")
        return None

    rows = []
    for row in table.find_all("tr"):
        cells = row.find_all("td")
        if len(cells) != 4:
            continue
        try:
            lp = int(normalize_ws(cells[0].get_text(" ", strip=True)))
            time = normalize_ws(cells[1].get_text(" ", strip=True))
            price = parse_pl_float(cells[2].get_text(" ", strip=True))
            volume = parse_volume_int(cells[3].get_text(" ", strip=True))
        except (TypeError, ValueError):
            continue
        if not re.match(r"^\d{2}:\d{2}:\d{2}$", time):
            continue
        rows.append({"lp": lp, "time": time, "price": price, "volume": volume})

    if not rows:
        log(f"GraGieldowa nie zwróciła transakcji dla {ticker}")
        return None

    rows.sort(key=lambda item: item["lp"])

    open_row = rows[0]
    close_row = rows[-1]
    prices = [row["price"] for row in rows]
    return Quote(
        symbol=ticker.upper(),
        date=now.date().isoformat(),
        time=close_row["time"],
        close=close_row["price"],
        open_=open_row["price"],
        high=max(prices),
        low=min(prices),
        volume=sum(row["volume"] for row in rows),
    )


def fetch_quote_coingecko(ticker: str) -> Quote | None:
    coin_id = COINGECKO_IDS.get(ticker.lower())
    if not coin_id:
        log(f"Brak mapowania CoinGecko dla {ticker}")
        return None
    url = (
        "https://api.coingecko.com/api/v3/simple/price"
        f"?ids={coin_id}&vs_currencies=usd&include_24hr_vol=true"
    )
    log(f"GET {url}")
    r = requests.get(url, timeout=15, headers={"User-Agent": USER_AGENT})
    r.raise_for_status()
    data = r.json().get(coin_id, {})
    price = data.get("usd")
    if price is None:
        log(f"CoinGecko nie zwrócił ceny dla {ticker}: {data}")
        return None
    now = datetime.now(tz=WARSAW)
    close = float(price)
    return Quote(
        symbol=ticker.upper(),
        date=now.date().isoformat(),
        time=now.strftime("%H:%M:%S"),
        close=close,
        open_=close,
        high=close,
        low=close,
        volume=int(float(data.get("usd_24h_vol") or 0)),
    )


def fetch_quote_biznesradar(ticker: str) -> Quote | None:
    ticker_id = ticker.upper()
    url = f"https://www.biznesradar.pl/notowania/{ticker_id}"
    try:
        soup = fetch_html(url)
    except Exception as e:
        log(f"BiznesRadar błąd pobierania notowań dla {ticker}: {e}")
        return None

    data = {}
    for tr in soup.find_all("tr"):
        cells = [c.get_text(" ", strip=True) for c in tr.find_all(["th", "td"])]
        if len(cells) >= 2:
            key = cells[0].strip().rstrip(":").strip().lower()
            val = cells[1].strip()
            data[key] = val

    if "kurs" not in data:
        log(f"BiznesRadar brak kursu w tabeli dla {ticker}")
        return None

    try:
        close = parse_pl_float(data["kurs"])
        open_ = parse_pl_float(data.get("otwarcie", str(close)))
        min_ = parse_pl_float(data.get("min", str(close)))
        max_ = parse_pl_float(data.get("max", str(close)))
        vol = parse_volume_int(data.get("wolumen", "0"))
        time_str = data.get("data", datetime.now(tz=WARSAW).strftime("%H:%M"))
        if len(time_str) == 5:
            time_str += ":00"

        date_str = datetime.now(tz=WARSAW).date().isoformat()
        for th in soup.find_all("th"):
            m = re.search(r"(\d{2})\.(\d{2})\.(\d{4})", th.get_text(strip=True))
            if m:
                date_str = f"{m.group(3)}-{m.group(2)}-{m.group(1)}"
                break

        return Quote(
            symbol=ticker_id,
            date=date_str,
            time=time_str,
            close=close,
            open_=open_,
            high=max_,
            low=min_,
            volume=vol,
        )
    except Exception as e:
        log(f"BiznesRadar błąd parsowania danych dla {ticker}: {e}")
        return None


def fetch_quote(t: dict) -> Quote | None:
    src = (t.get("source") or "stooq").lower()
    sym = t.get("ticker", t.get("id", "")).strip()
    if src == "stooq":
        return fetch_quote_stooq(sym)
    if src in ("gragieldowa", "biznesradar"):
        quote = fetch_quote_biznesradar(sym) if src == "biznesradar" else fetch_quote_gragieldowa(sym)
        if quote is None:
            log(f"Fallback quote fetcher dla {sym}: próba BiznesRadar...")
            quote = fetch_quote_biznesradar(sym)
        return quote
    if src == "coingecko":
        return fetch_quote_coingecko(sym)
    log(f"Nieznane źródło: {src!r}")
    return None


def send_push(subscription: dict, payload: dict) -> None:
    priv = os.environ.get("VAPID_PRIVATE_KEY", "").strip()
    sub_claim = os.environ.get("VAPID_SUBJECT", "mailto:owner@example.com").strip()
    if not priv:
        raise RuntimeError("Brak VAPID_PRIVATE_KEY w zmiennych środowiskowych.")

    import tempfile
    fd, pem_path = tempfile.mkstemp(suffix=".pem", text=True)
    try:
        with os.fdopen(fd, "w") as f:
            f.write(priv if priv.endswith("\n") else priv + "\n")
        webpush(
            subscription_info=subscription,
            data=json.dumps(payload),
            vapid_private_key=pem_path,
            vapid_claims={"sub": sub_claim},
            ttl=3600,
        )
    finally:
        try: os.unlink(pem_path)
        except OSError: pass


def send_email_alert(subject: str, body_text: str) -> list[str]:
    """Wysyła alert e-mail przez Resend API i/lub SMTP (zależnie od ustawionych sekretów)."""
    to_raw = os.environ.get("ALERT_EMAIL_TO", "").strip()
    if not to_raw:
        log("[email] brak ALERT_EMAIL_TO — pomijam wysyłkę e-mail")
        return []
    recipients = [addr.strip() for addr in to_raw.split(",") if addr.strip()]
    if not recipients:
        return []

    sent_channels: list[str] = []

    resend_key = os.environ.get("RESEND_API_KEY", "").strip()
    if resend_key:
        email_from = os.environ.get("ALERT_EMAIL_FROM", "").strip() or "INVEST Alert <onboarding@resend.dev>"
        try:
            r = requests.post(
                "https://api.resend.com/emails",
                headers={
                    "Authorization": f"Bearer {resend_key}",
                    "Content-Type": "application/json",
                },
                json={
                    "from": email_from,
                    "to": recipients,
                    "subject": subject,
                    "text": body_text,
                },
                timeout=20,
            )
            r.raise_for_status()
            log(f"[email] Wysłano przez Resend do {', '.join(recipients)}: {subject}")
            sent_channels.append("resend")
        except Exception as e:
            log(f"[email] Błąd Resend: {e}")

    smtp_host = os.environ.get("SMTP_HOST", "").strip()
    smtp_user = os.environ.get("SMTP_USER", "").strip()
    smtp_pass = os.environ.get("SMTP_PASS", "").strip()
    if smtp_host and smtp_user and smtp_pass and "resend" not in sent_channels:
        smtp_port = int(os.environ.get("SMTP_PORT", "587").strip() or "587")
        email_from = os.environ.get("ALERT_EMAIL_FROM", "").strip() or smtp_user
        try:
            msg = EmailMessage()
            msg["Subject"] = subject
            msg["From"] = email_from
            msg["To"] = ", ".join(recipients)
            msg.set_content(body_text)

            if smtp_port == 465:
                with smtplib.SMTP_SSL(smtp_host, smtp_port, timeout=20) as server:
                    server.login(smtp_user, smtp_pass)
                    server.send_message(msg)
            else:
                with smtplib.SMTP(smtp_host, smtp_port, timeout=20) as server:
                    server.starttls()
                    server.login(smtp_user, smtp_pass)
                    server.send_message(msg)
            log(f"[email] Wysłano przez SMTP ({smtp_host}:{smtp_port}) do {', '.join(recipients)}: {subject}")
            sent_channels.append("smtp")
        except Exception as e:
            log(f"[email] Błąd SMTP: {e}")

    if not resend_key and not (smtp_host and smtp_user and smtp_pass):
        log("[email] brak RESEND_API_KEY ani konfiguracji SMTP — pomijam wysyłkę e-mail")

    return sent_channels


def fetch_yahoo_chart(symbol: str, range_: str = "6mo", interval: str = "1d") -> dict:
    last_err: Exception | None = None
    data = None
    attempts = [
        (YAHOO_CHART_HOSTS[0], 0.0),
        (YAHOO_CHART_HOSTS[1], 0.8),
        (YAHOO_CHART_HOSTS[0], 2.0),
        (YAHOO_CHART_HOSTS[1], 3.0),
    ]
    for host_tpl, wait_s in attempts:
        if wait_s > 0:
            time.sleep(wait_s)
        url = host_tpl.format(symbol=symbol)
        log(f"GET {url}?range={range_}&interval={interval}")
        try:
            r = requests.get(
                url,
                params={"range": range_, "interval": interval},
                timeout=20,
                headers={"User-Agent": YAHOO_USER_AGENT, "Accept": "application/json"},
            )
            if r.status_code in (429, 500, 502, 503, 504):
                last_err = RuntimeError(f"HTTP {r.status_code} for {url}")
                log(f"[yahoo] {last_err} — ponawiam...")
                continue
            r.raise_for_status()
            data = r.json()
            break
        except Exception as e:
            last_err = e
            log(f"[yahoo] błąd {url}: {e}")

    if data is None:
        raise RuntimeError(f"Nie udało się pobrać {symbol} z Yahoo Finance: {last_err}")

    results = (data.get("chart") or {}).get("result") or []
    if not results:
        raise RuntimeError(f"Yahoo Finance zwrócił pusty wynik dla {symbol}")
    res = results[0]
    meta = res.get("meta") or {}
    price = meta.get("regularMarketPrice")
    if price is None:
        raise RuntimeError(f"Yahoo Finance nie zwrócił regularMarketPrice dla {symbol}")
    price = float(price)

    timestamps = res.get("timestamp") or []
    quote_block = ((res.get("indicators") or {}).get("quote") or [{}])[0]
    highs = quote_block.get("high") or []
    closes = quote_block.get("close") or []

    peak = price
    peak_date = None
    for idx, ts_val in enumerate(timestamps):
        h = highs[idx] if idx < len(highs) else None
        c = closes[idx] if idx < len(closes) else None
        candidate = h if (h is not None and h > 0) else (c if (c is not None and c > 0) else None)
        if candidate is not None and float(candidate) > peak:
            peak = float(candidate)
            if ts_val is not None:
                peak_date = datetime.fromtimestamp(int(ts_val), tz=WARSAW).date().isoformat()

    market_ts = meta.get("regularMarketTime")
    market_at = (
        datetime.fromtimestamp(int(market_ts), tz=WARSAW).isoformat()
        if market_ts
        else None
    )
    if peak_date is None and market_at:
        peak_date = market_at[:10]

    return {
        "symbol": symbol,
        "price": price,
        "currency": meta.get("currency") or "",
        "exchange": meta.get("exchangeName") or "",
        "marketAt": market_at,
        "peak": peak,
        "peakDate": peak_date,
        "range": range_,
        "source": "yahoo",
    }


def fetch_nbp_usd_pln() -> dict:
    log(f"GET {NBP_USD_URL}")
    r = requests.get(NBP_USD_URL, timeout=15, headers={"User-Agent": USER_AGENT})
    r.raise_for_status()
    rate = r.json()["rates"][0]
    mid = float(rate["mid"])
    eff_date = rate.get("effectiveDate")
    return {
        "symbol": "USDPLN",
        "price": mid,
        "currency": "PLN",
        "exchange": "NBP",
        "marketAt": f"{eff_date}T12:00:00+01:00" if eff_date else None,
        "peak": mid,
        "peakDate": eff_date,
        "range": "spot",
        "source": "nbp",
    }


def fetch_fx_rate(symbol: str = "USDPLN=X") -> dict:
    try:
        return fetch_yahoo_chart(symbol, range_="6mo", interval="1d")
    except Exception as e:
        log(f"[portfolio] Yahoo FX ({symbol}) nie powiódł się: {e}")
        if "USDPLN" in symbol.upper():
            return fetch_nbp_usd_pln()
        raise


def convert_price_to_usd(price: float, quote_currency: str, gbp_usd: float | None) -> tuple[float, str | None]:
    cur = (quote_currency or "USD").strip()
    if cur == "USD":
        return price, None
    if cur in ("GBp", "GBX"):
        if gbp_usd is None:
            raise RuntimeError("Brak kursu GBP/USD do przeliczenia ceny z GBp na USD")
        return (price / 100.0) * gbp_usd, "GBp→USD"
    if cur == "GBP":
        if gbp_usd is None:
            raise RuntimeError("Brak kursu GBP/USD do przeliczenia ceny z GBP na USD")
        return price * gbp_usd, "GBP→USD"
    raise RuntimeError(f"Nieobsługiwana waluta kwotowania: {quote_currency}")


def evaluate_portfolio_alerts(
    fx_rate: float,
    fx_cfg: dict,
    positions_out: list[dict],
    allocation_out: dict,
    total_usd: float,
    thresholds: dict,
) -> list[dict]:
    alerts: list[dict] = []
    alert_high = fx_cfg.get("alertHigh")
    alert_low = fx_cfg.get("alertLow")
    dd_warn = float(thresholds.get("etfDrawdownPct", 8.0))
    dd_red = float(thresholds.get("etfDrawdownRedPct", max(dd_warn + 2.0, 10.0)))
    drift_warn = float(thresholds.get("allocationDriftPp", 5.0))
    drift_red = float(thresholds.get("allocationDriftRedPp", max(drift_warn + 2.0, 7.0)))

    if alert_high is not None and fx_rate >= float(alert_high):
        alerts.append({
            "id": "fx_high",
            "type": "fx",
            "severity": "red",
            "title": f"USD/PLN ≥ {float(alert_high):.2f}",
            "message": f"USD/PLN osiągnął {fx_rate:.4f} PLN (próg górny: {float(alert_high):.2f} PLN) — sprawdź realizację lub rebalans.",
        })
    if alert_low is not None and fx_rate <= float(alert_low):
        alerts.append({
            "id": "fx_low",
            "type": "fx",
            "severity": "red",
            "title": f"USD/PLN ≤ {float(alert_low):.2f}",
            "message": f"USD/PLN spadł do {fx_rate:.4f} PLN (próg dolny: {float(alert_low):.2f} PLN).",
        })

    for pos in positions_out:
        dd = pos.get("drawdownPct")
        if dd is None:
            continue
        pos_dd_warn = float(pos["drawdownWarnPct"]) if pos.get("drawdownWarnPct") is not None else dd_warn
        pos_dd_red = float(pos["drawdownRedPct"]) if pos.get("drawdownRedPct") is not None else dd_red
        if dd <= -pos_dd_warn:
            sym = pos["symbol"]
            sev = "red" if dd <= -pos_dd_red else "yellow"
            peak_str = f"{pos['peakNative']:.2f} {pos['quoteCurrency']}" if pos.get("peakNative") is not None else "—"
            alerts.append({
                "id": f"etf_drawdown_{pos['id']}",
                "type": "drawdown",
                "severity": sev,
                "symbol": sym,
                "title": f"{sym} {dd:.1f}% od szczytu",
                "message": f"{sym} spadł o {abs(dd):.2f}% od lokalnego szczytu ({peak_str} z {pos.get('peakDate') or '?'}). Próg: -{pos_dd_warn:.1f}%.",
            })

    if total_usd > 0:
        for cls_key, info in allocation_out.items():
            drift = info.get("driftPp")
            if drift is None:
                continue
            if abs(drift) > drift_warn:
                sev = "red" if abs(drift) >= drift_red else "yellow"
                label = info.get("label") or cls_key
                direction = "powyżej" if drift > 0 else "poniżej"
                alerts.append({
                    "id": f"alloc_drift_{cls_key}",
                    "type": "allocation",
                    "severity": sev,
                    "assetClass": cls_key,
                    "title": f"Alokacja {label}: {drift:+.1f} pp",
                    "message": f"{label}: {info['actualPct']:.1f}% vs cel {info['targetPct']:.1f}% ({abs(drift):.1f} pp {direction} celu, próg: {drift_warn:.1f} pp).",
                })

    return alerts


def should_send_alert(
    alert: dict,
    prev_active_ids: set[str],
    alert_history: dict[str, str],
    now: datetime,
    cooldown_hours: float,
) -> bool:
    aid = alert["id"]
    if aid not in prev_active_ids:
        return True
    last_sent = alert_history.get(aid)
    if not last_sent:
        return True
    try:
        last_dt = datetime.fromisoformat(last_sent)
        if last_dt.tzinfo is None:
            last_dt = last_dt.replace(tzinfo=WARSAW)
        return (now - last_dt) >= timedelta(hours=cooldown_hours)
    except ValueError:
        return True


def build_portfolio_alert_body(snapshot: dict, alerts: list[dict], is_test: bool = False) -> tuple[str, str]:
    fx = snapshot["fx"]
    totals = snapshot["totals"]
    be = snapshot["breakEven"]

    if is_test and not alerts:
        subject = f"INVEST Portfel (TEST) · USD/PLN {fx['rate']:.2f}"
    elif len(alerts) == 1:
        subject = f"INVEST Alert: {alerts[0]['title']}"
    else:
        subject = f"INVEST Alert: {len(alerts)} warunki ({snapshot['alertLevel'].upper()})"

    lines: list[str] = []
    if alerts:
        lines.append("AKTYWNE ALERTY:")
        for a in alerts:
            marker = "🔴" if a["severity"] == "red" else "🟡"
            lines.append(f"{marker} {a['title']} — {a['message']}")
        lines.append("")
    else:
        lines.append("🟢 Brak aktywnych alertów — wszystkie warunki w widełkach.")
        lines.append("")

    lines.append(f"Wartość portfela: {totals['usd']:,.2f} USD / {totals['pln']:,.2f} PLN".replace(",", " "))
    lines.append(
        f"USD/PLN: {fx['rate']:.4f} PLN | Próg break-even: {be['rate']:.2f} PLN "
        f"(brakuje {be['pctToBreakEven']:+.2f}% / {be['gapPln']:+.4f} PLN)"
    )
    if totals["usd"] == 0:
        lines.append("Uwaga: ustaw liczbę jednostek (shares) w data/config.json, aby wyliczać wartość portfela i alokację.")
    lines.append("")
    lines.append("Pozycje:")
    for pos in snapshot["positions"]:
        dd_str = f"{pos['drawdownPct']:+.2f}%" if pos.get("drawdownPct") is not None else "—"
        conv_note = f" ({pos['currencyConversion']})" if pos.get("currencyConversion") else ""
        lines.append(
            f"- {pos['symbol']}: {pos['priceUsd']:.2f} USD{conv_note} | "
            f"od szczytu: {dd_str} | {pos['shares']} szt. = {pos['valueUsd']:.2f} USD"
        )
    lines.append("")
    lines.append(f"Stan z: {snapshot['updatedAt']}")
    return subject, "\n".join(lines)


def process_portfolio(
    cfg: dict,
    now: datetime,
    state: dict,
    subscription: dict | None,
    test_push: bool,
    dry_run: bool,
) -> dict | None:
    p_cfg = cfg.get("portfolio")
    if not isinstance(p_cfg, dict):
        return None

    fx_cfg = p_cfg.get("fx") or {}
    thresholds = p_cfg.get("thresholds") or {}
    targets = p_cfg.get("targetAllocation") or {"bonds": 40, "equities": 50, "gold": 10}
    positions_cfg = p_cfg.get("positions") or []
    peak_range = thresholds.get("peakRange") or "6mo"
    cooldown_hours = float(thresholds.get("alertCooldownHours", 24))
    break_even_rate = float(fx_cfg.get("breakEven", 5.0))

    fx_symbol = fx_cfg.get("symbol") or "USDPLN=X"
    fx_data = fetch_fx_rate(fx_symbol)
    usdpln = float(fx_data["price"])
    log(f"[portfolio] USD/PLN = {usdpln:.4f} ({fx_data['source']})")

    gbp_usd: float | None = None
    positions_raw: list[tuple[dict, dict]] = []
    errors: list[str] = []

    for pos in positions_cfg:
        sym = (pos.get("yahooSymbol") or pos.get("symbol") or "").strip()
        if not sym:
            continue
        time.sleep(0.4)
        try:
            chart = fetch_yahoo_chart(sym, range_=peak_range, interval="1d")
            positions_raw.append((pos, chart))
            if chart["currency"] in ("GBp", "GBX", "GBP") and gbp_usd is None:
                try:
                    gbp_chart = fetch_yahoo_chart("GBPUSD=X", range_="5d", interval="1d")
                    gbp_usd = float(gbp_chart["price"])
                    log(f"[portfolio] GBP/USD = {gbp_usd:.4f} (do przeliczenia {sym})")
                except Exception as e_fx:
                    log(f"[portfolio] Błąd pobierania GBPUSD=X: {e_fx}")
                    errors.append(f"GBPUSD=X: {e_fx}")
        except Exception as e:
            log(f"[portfolio] Błąd pobierania {sym}: {e}")
            errors.append(f"{sym}: {e}")

    positions_out: list[dict] = []
    class_totals_usd: dict[str, float] = {k: 0.0 for k in targets}
    total_usd = 0.0

    for pos, chart in positions_raw:
        pid = pos.get("id") or pos["symbol"].lower()
        shares = float(pos.get("shares") or 0)
        asset_class = pos.get("assetClass") or "equities"
        native_price = float(chart["price"])
        quote_cur = chart["currency"] or "USD"
        try:
            price_usd, conv_note = convert_price_to_usd(native_price, quote_cur, gbp_usd)
        except Exception as e:
            log(f"[portfolio] Błąd przeliczenia {pos['symbol']}: {e}")
            errors.append(f"{pos['symbol']} conversion: {e}")
            continue

        peak_native = float(chart["peak"]) if chart.get("peak") else native_price
        drawdown_pct = ((native_price / peak_native) - 1.0) * 100.0 if peak_native > 0 else 0.0
        value_usd = shares * price_usd
        value_pln = value_usd * usdpln

        total_usd += value_usd
        class_totals_usd[asset_class] = class_totals_usd.get(asset_class, 0.0) + value_usd

        positions_out.append({
            "id": pid,
            "symbol": pos["symbol"],
            "name": pos.get("name") or pos["symbol"],
            "assetClass": asset_class,
            "shares": shares,
            "quoteCurrency": quote_cur,
            "currencyConversion": conv_note,
            "priceNative": round(native_price, 4),
            "priceUsd": round(price_usd, 4),
            "pricePln": round(price_usd * usdpln, 4),
            "peakNative": round(peak_native, 4),
            "peakDate": chart.get("peakDate"),
            "drawdownPct": round(drawdown_pct, 2),
            "valueUsd": round(value_usd, 2),
            "valuePln": round(value_pln, 2),
            "marketAt": chart.get("marketAt"),
            "drawdownWarnPct": float(pos["drawdownWarnPct"]) if pos.get("drawdownWarnPct") is not None else None,
            "drawdownRedPct": float(pos["drawdownRedPct"]) if pos.get("drawdownRedPct") is not None else None,
        })

    for item in positions_out:
        item["weightPct"] = round((item["valueUsd"] / total_usd) * 100.0, 2) if total_usd > 0 else 0.0

    total_pln = total_usd * usdpln
    gap_pln = break_even_rate - usdpln
    pct_to_break_even = ((break_even_rate / usdpln) - 1.0) * 100.0 if usdpln > 0 else 0.0
    fx_loss_pct = ((usdpln / break_even_rate) - 1.0) * 100.0 if break_even_rate > 0 else 0.0
    break_even_pln = total_usd * break_even_rate
    pnl_vs_be_pln = total_pln - break_even_pln

    allocation_out: dict[str, dict] = {}
    for cls_key, target_pct in targets.items():
        val_usd = class_totals_usd.get(cls_key, 0.0)
        actual_pct = (val_usd / total_usd) * 100.0 if total_usd > 0 else None
        drift_pp = (actual_pct - float(target_pct)) if actual_pct is not None else None
        allocation_out[cls_key] = {
            "label": ASSET_CLASS_LABELS.get(cls_key, cls_key),
            "targetPct": round(float(target_pct), 2),
            "actualPct": round(actual_pct, 2) if actual_pct is not None else None,
            "driftPp": round(drift_pp, 2) if drift_pp is not None else None,
            "valueUsd": round(val_usd, 2),
            "valuePln": round(val_usd * usdpln, 2),
        }

    alerts = evaluate_portfolio_alerts(usdpln, fx_cfg, positions_out, allocation_out, total_usd, thresholds)
    if any(a["severity"] == "red" for a in alerts) or len(alerts) >= 2:
        alert_level = "red"
        alert_label = f"Sprawdź warunek ({len(alerts)} alerty)" if len(alerts) != 1 else "Sprawdź warunek (pilny alert)"
    elif alerts:
        alert_level = "yellow"
        alert_label = f"Sprawdź warunek ({alerts[0]['title']})"
    else:
        alert_level = "green"
        alert_label = "Nic nie rób — wszystko w widełkach"

    p_state = state.setdefault("portfolio", {})
    prev_active_ids = set(p_state.get("activeAlertIds") or [])
    alert_history = dict(p_state.get("alertHistory") or {})

    alerts_to_send = [
        a for a in alerts
        if should_send_alert(a, prev_active_ids, alert_history, now, cooldown_hours)
    ]

    snapshot = {
        "updatedAt": now.isoformat(),
        "name": p_cfg.get("name") or "Portfel USD/LSE",
        "fx": {
            "pair": "USD/PLN",
            "rate": round(usdpln, 4),
            "source": fx_data["source"],
            "marketAt": fx_data.get("marketAt"),
            "gbpUsd": round(gbp_usd, 4) if gbp_usd is not None else None,
            "alertHigh": fx_cfg.get("alertHigh"),
            "alertLow": fx_cfg.get("alertLow"),
        },
        "breakEven": {
            "rate": round(break_even_rate, 4),
            "gapPln": round(gap_pln, 4),
            "pctToBreakEven": round(pct_to_break_even, 2),
            "fxLossPct": round(fx_loss_pct, 2),
            "portfolioPlnAtBreakEven": round(break_even_pln, 2),
            "pnlVsBreakEvenPln": round(pnl_vs_be_pln, 2),
        },
        "totals": {
            "usd": round(total_usd, 2),
            "pln": round(total_pln, 2),
            "hasShares": total_usd > 0,
        },
        "thresholds": thresholds,
        "allocation": allocation_out,
        "positions": positions_out,
        "alertLevel": alert_level,
        "alertLabel": alert_label,
        "alerts": alerts,
        "errors": errors,
    }

    should_notify = bool(alerts_to_send) or test_push
    delivered: list[str] = []
    if should_notify and not dry_run:
        subject, body_text = build_portfolio_alert_body(
            snapshot,
            alerts_to_send if alerts_to_send else alerts,
            is_test=(test_push and not alerts_to_send),
        )
        # 1) Web Push
        if subscription and os.environ.get("VAPID_PRIVATE_KEY", "").strip():
            push_body = (
                f"{alert_label}. USD/PLN: {usdpln:.2f} (do {break_even_rate:.2f}: {pct_to_break_even:+.1f}%)."
                if not alerts_to_send
                else f"{alerts_to_send[0]['title']} — {alerts_to_send[0]['message']}"
            )
            payload = {
                "title": subject,
                "body": push_body,
                "tag": f"portfolio-{alert_level}",
                "data": {"tab": "portfolio", "alertLevel": alert_level, "usdpln": round(usdpln, 4)},
            }
            try:
                send_push(subscription, payload)
                log(f"[portfolio] Push wysłany: {subject}")
                delivered.append("push")
            except WebPushException as e:
                log(f"[portfolio] WebPushException: {e}")
                if hasattr(e, "response") and e.response is not None and e.response.status_code in (404, 410):
                    log("Subskrypcja wygasła — wyczyść data/subscription.json i włącz powiadomienia w PWA ponownie.")
        else:
            log("[portfolio] Push pominięty (brak subskrypcji lub VAPID_PRIVATE_KEY)")

        # 2) E-mail (Resend lub SMTP)
        email_enabled = (p_cfg.get("email") or {}).get("enabled", True)
        if email_enabled:
            delivered.extend(send_email_alert(subject, body_text))

        if delivered and alerts_to_send:
            for a in alerts_to_send:
                alert_history[a["id"]] = now.isoformat()
            p_state["lastAlert"] = {
                "title": subject,
                "body": body_text,
                "level": alert_level,
                "channels": delivered,
                "alertIds": [a["id"] for a in alerts_to_send],
                "at": now.isoformat(),
            }
    elif should_notify and dry_run:
        subject, _ = build_portfolio_alert_body(snapshot, alerts_to_send or alerts, is_test=(test_push and not alerts_to_send))
        log(f"[portfolio] DRY_RUN — nie wysyłam powiadomienia: {subject}")

    p_state["activeAlertIds"] = [a["id"] for a in alerts]
    p_state["alertHistory"] = alert_history
    p_state["lastCheck"] = now.isoformat()
    p_state["fxRate"] = snapshot["fx"]["rate"]
    p_state["totalUsd"] = snapshot["totals"]["usd"]
    p_state["totalPln"] = snapshot["totals"]["pln"]
    p_state["pctToBreakEven"] = snapshot["breakEven"]["pctToBreakEven"]
    p_state["alertLevel"] = alert_level
    p_state["alertCount"] = len(alerts)

    save_json(STATUS_PATH, snapshot)
    log(
        f"[portfolio] Zapisano status.json | total={total_usd:.2f} USD / {total_pln:.2f} PLN | "
        f"do {break_even_rate:.2f} PLN: {pct_to_break_even:+.2f}% | level={alert_level} ({len(alerts)} alertów)"
    )
    return snapshot


def fmt_price(value: float, currency: str) -> str:
    # USD ma 2 miejsca, PLN ma 2 miejsca, BTC w USD wyświetlamy bez groszy dla czytelności
    if currency.upper() == "USD" and value >= 1000:
        return f"{value:,.0f} {currency}".replace(",", " ")
    return f"{value:.2f} {currency}"


def normalize_ws(text: str) -> str:
    return re.sub(r"\s+", " ", (text or "").replace("\xa0", " ")).strip()


def parse_pl_float(text: str) -> float:
    cleaned = normalize_ws(text).replace(" ", "").replace(",", ".")
    return float(cleaned)


def parse_pl_int(text: str) -> int:
    cleaned = normalize_ws(text).replace(" ", "").replace(",", "")
    return int(cleaned)


def fetch_html(url: str) -> BeautifulSoup:
    log(f"GET {url}")
    r = requests.get(url, timeout=MICRO_TIMEOUT, headers={"User-Agent": USER_AGENT})
    r.raise_for_status()
    return BeautifulSoup(r.text, "html.parser")


def text_lines(text: str) -> list[str]:
    return [normalize_ws(line) for line in text.splitlines() if normalize_ws(line)]


def parse_book_table(soup: BeautifulSoup, table_id: str) -> list[MicroLevel]:
    table = soup.find("table", id=table_id)
    if table is None:
        return []

    levels: list[MicroLevel] = []
    for row in table.select("tbody tr"):
        cells = row.find_all("td")
        if len(cells) < 4:
            continue
        try:
            levels.append(MicroLevel(
                price=parse_pl_float(cells[0].get_text(" ", strip=True)),
                volume=parse_pl_int(cells[1].get("data-text") or cells[1].get_text(" ", strip=True)),
                value=parse_pl_float(cells[2].get_text(" ", strip=True)),
                orders=int(normalize_ws(cells[3].get_text(" ", strip=True))),
            ))
        except (TypeError, ValueError):
            continue
        if len(levels) >= MICRO_BOOK_LEVELS:
            break
    return levels


def parse_book_updated_at_from_soup(soup: BeautifulSoup, now: datetime) -> datetime:
    text = soup.get_text("\n")
    lines = text_lines(text)
    return parse_book_updated_at(lines, now)


def parse_trades_table(soup: BeautifulSoup, trade_date) -> list[MicroTrade]:
    table = None
    for candidate in soup.find_all("table", class_="data maintable"):
        headers = [normalize_ws(th.get_text(" ", strip=True)) for th in candidate.find_all("th")]
        if {"Czas", "Kurs", "Wolumen"}.issubset(set(headers)):
            table = candidate
            break
    if table is None:
        return []

    rows = []
    for row in table.find_all("tr"):
        cells = row.find_all("td")
        if len(cells) != 4:
            continue
        lp_raw = normalize_ws(cells[0].get_text(" ", strip=True))
        time = normalize_ws(cells[1].get_text(" ", strip=True))
        price_raw = normalize_ws(cells[2].get_text(" ", strip=True))
        volume_raw = normalize_ws(cells[3].get_text(" ", strip=True))
        if not re.match(r"^\d{2}:\d{2}:\d{2}$", time):
            continue
        try:
            lp = int(lp_raw)
            dt = datetime.strptime(f"{trade_date.isoformat()} {time}", "%Y-%m-%d %H:%M:%S").replace(tzinfo=WARSAW)
            rows.append({
                "lp": lp,
                "time": time,
                "price": parse_pl_float(price_raw),
                "volume": parse_volume_int(volume_raw),
                "timestamp": dt.isoformat(),
            })
        except ValueError:
            continue
    rows.sort(key=lambda item: item["lp"])
    trades = [
        MicroTrade(
            time=row["time"],
            price=row["price"],
            volume=row["volume"],
            timestamp=row["timestamp"],
        )
        for row in rows
    ]
    trades.sort(key=lambda t: t.timestamp)
    return trades


def parse_trades_biznesradar(soup: BeautifulSoup, default_date: datetime.date) -> tuple[list[MicroTrade], datetime.date, bool]:
    table = soup.find("table", class_="qTableFull")
    if not table:
        return [], default_date, False

    trade_date = default_date
    first_th = table.find("th")
    if first_th:
        m = re.search(r"(\d{2})\.(\d{2})\.(\d{4})", first_th.get_text(strip=True))
        if m:
            trade_date = datetime.strptime(f"{m.group(3)}-{m.group(2)}-{m.group(1)}", "%Y-%m-%d").date()

    trades: list[MicroTrade] = []
    for tr in table.find_all("tr"):
        tds = tr.find_all("td")
        if len(tds) < 7:
            continue
        time_str = normalize_ws(tds[0].get_text(" ", strip=True))
        lp_str = normalize_ws(tds[1].get_text(" ", strip=True))
        kurs_str = normalize_ws(tds[2].get_text(" ", strip=True))
        vol_str = normalize_ws(tds[5].get_text(" ", strip=True))
        val_str = normalize_ws(tds[6].get_text(" ", strip=True))

        if not re.match(r"^\d{2}:\d{2}:\d{2}$", time_str):
            continue

        try:
            lp = int(lp_str)
            price = parse_pl_float(kurs_str)
            volume = parse_volume_int(vol_str)
            val = parse_pl_float(val_str)

            # Verification: individual trade volume * price must align with transaction value
            calc_val = price * volume
            if abs(calc_val - val) > max(3.0, val * 0.05):
                log(f"Odrzucono transakcję {lp} ({time_str}): rozbieżność kurs/wolumen/wartość (kurs={price}, vol={volume}, val={val})")
                continue

            dt = datetime.strptime(f"{trade_date.isoformat()} {time_str}", "%Y-%m-%d %H:%M:%S").replace(tzinfo=WARSAW)
            trades.append(MicroTrade(
                time=time_str,
                price=price,
                volume=volume,
                timestamp=dt.isoformat(),
            ))
        except (ValueError, TypeError):
            continue

    trades.sort(key=lambda t: t.timestamp)
    verified = len(trades) > 0
    return trades, trade_date, verified


def parse_book_updated_at(lines: list[str], now: datetime) -> datetime:
    for line in lines:
        m = re.search(r"Ostatnia aktualizacja:\s*(\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2})", line)
        if m:
            return datetime.strptime(m.group(1), "%Y-%m-%d %H:%M:%S").replace(tzinfo=WARSAW)
    return now


def parse_book_side(lines: list[str], marker: str, stop_marker: str | None) -> list[MicroLevel]:
    started = False
    levels: list[MicroLevel] = []
    pattern = re.compile(r"^(\d+[.,]\d+)\s+([\d ]+)\s+([\d ]+,\d+)\s+(\d+)\s+[\d.,]+\s*%$")

    for line in lines:
        if not started:
            if marker in line:
                started = True
            continue
        if stop_marker and stop_marker in line:
            break
        m = pattern.match(line)
        if not m:
            continue
        levels.append(MicroLevel(
            price=parse_pl_float(m.group(1)),
            volume=parse_pl_int(m.group(2)),
            value=parse_pl_float(m.group(3)),
            orders=int(m.group(4)),
        ))
        if len(levels) >= MICRO_BOOK_LEVELS:
            break
    return levels


def parse_trade_date(lines: list[str], now: datetime) -> datetime.date:
    for line in lines:
        m = re.search(r"(\d{4}-\d{2}-\d{2})", line)
        if m:
            return datetime.strptime(m.group(1), "%Y-%m-%d").date()
    return now.date()


def parse_trades(lines: list[str], trade_date) -> list[MicroTrade]:
    trades: list[MicroTrade] = []
    pattern = re.compile(r"^\d+\s+(\d{2}:\d{2}:\d{2})\s+(\d+[.,]\d+)\s+([\d ]+)$")

    for line in lines:
        m = pattern.match(line)
        if not m:
            continue
        dt = datetime.strptime(f"{trade_date.isoformat()} {m.group(1)}", "%Y-%m-%d %H:%M:%S").replace(tzinfo=WARSAW)
        trades.append(MicroTrade(
            time=m.group(1),
            price=parse_pl_float(m.group(2)),
            volume=parse_pl_int(m.group(3)),
            timestamp=dt.isoformat(),
        ))
    trades.sort(key=lambda t: t.timestamp)
    return trades


def level_to_dict(level: MicroLevel) -> dict:
    return {
        "price": level.price,
        "volume": level.volume,
        "value": level.value,
        "orders": level.orders,
    }


def trade_to_dict(trade: MicroTrade) -> dict:
    return {
        "time": trade.time,
        "price": trade.price,
        "volume": trade.volume,
        "timestamp": trade.timestamp,
    }


def summarize_pressure(trades: list[MicroTrade], latest_dt: datetime, window: timedelta) -> dict:
    window_start = latest_dt - window
    recent = [t for t in trades if datetime.fromisoformat(t.timestamp) >= window_start]

    uptick_volume = 0
    downtick_volume = 0
    flat_volume = 0
    previous_price = None
    last_direction = 0

    for trade in recent:
        if previous_price is None:
            flat_volume += trade.volume
        elif trade.price > previous_price:
            uptick_volume += trade.volume
            last_direction = 1
        elif trade.price < previous_price:
            downtick_volume += trade.volume
            last_direction = -1
        else:
            if last_direction > 0:
                uptick_volume += trade.volume
            elif last_direction < 0:
                downtick_volume += trade.volume
            else:
                flat_volume += trade.volume
        previous_price = trade.price

    total_volume = sum(t.volume for t in recent)
    trade_count = len(recent)
    avg_trade_size = (total_volume / trade_count) if trade_count else 0.0
    dominance = 0.0
    directional_total = uptick_volume + downtick_volume
    if directional_total > 0:
        dominance = (uptick_volume - downtick_volume) / directional_total

    return {
        "windowStart": window_start.isoformat(),
        "windowEnd": latest_dt.isoformat(),
        "tradeCount": trade_count,
        "totalVolume": total_volume,
        "avgTradeSize": round(avg_trade_size, 2),
        "uptickVolume": uptick_volume,
        "downtickVolume": downtick_volume,
        "flatVolume": flat_volume,
        "dominance": round(dominance, 4),
        "cumulativeDelta": uptick_volume - downtick_volume,
        "latestTrades": [trade_to_dict(t) for t in recent[-MICRO_TRADES_LIMIT:]][::-1],
    }


def summarize_unverified_pressure(trades: list[MicroTrade], latest_dt: datetime, window: timedelta) -> dict:
    window_start = latest_dt - window
    recent = [t for t in trades if datetime.fromisoformat(t.timestamp) >= window_start]
    total_volume = sum(t.volume for t in recent)
    trade_count = len(recent)
    avg_trade_size = (total_volume / trade_count) if trade_count else 0.0
    return {
        "windowStart": window_start.isoformat(),
        "windowEnd": latest_dt.isoformat(),
        "tradeCount": trade_count,
        "totalVolume": total_volume,
        "avgTradeSize": round(avg_trade_size, 2),
        "uptickVolume": None,
        "downtickVolume": None,
        "flatVolume": None,
        "dominance": None,
        "cumulativeDelta": None,
        "latestTrades": [trade_to_dict(t) for t in recent[-MICRO_TRADES_LIMIT:]][::-1],
    }


def build_book_wall_signal(side: str, levels: list[MicroLevel]) -> dict | None:
    if len(levels) < 3:
        return None
    volumes = [level.volume for level in levels]
    baseline = median(volumes)
    strongest = max(levels, key=lambda level: level.volume)
    if baseline <= 0 or strongest.volume < baseline * 3:
        return None
    return {
        "side": side,
        "price": strongest.price,
        "volume": strongest.volume,
        "orders": strongest.orders,
        "strengthVsMedian": round(strongest.volume / baseline, 2),
        "message": f"{side.upper()} wall detected at {strongest.price:.2f}",
    }


def build_volume_spike_signal(current_volume: int, prior_volumes: list[int]) -> dict | None:
    prior = [v for v in prior_volumes if v > 0]
    if len(prior) < 3 or current_volume < MICRO_VOLUME_SPIKE_MIN:
        return None
    baseline = median(prior)
    if baseline <= 0:
        return None
    ratio = current_volume / baseline
    if ratio < MICRO_VOLUME_SPIKE_MULTIPLIER:
        return None
    return {
        "currentVolume": current_volume,
        "baselineVolume": round(baseline, 2),
        "ratio": round(ratio, 2),
        "message": "abnormal volume detected",
    }


def snapshot_from_entry(entry: dict) -> dict:
    metrics = entry.get("metrics", {})
    signals = entry.get("signals", {})
    book_wall = signals.get("bookWall") or {}
    volume_spike = signals.get("volumeSpike") or {}
    return {
        "scrapedAt": entry.get("scrapedAt"),
        "updatedAt": entry.get("updatedAt"),
        "orderBookImbalance": metrics.get("orderBookImbalance"),
        "pressureDominance5m": metrics.get("pressureDominance5m"),
        "cumulativeDelta5m": metrics.get("cumulativeDelta5m"),
        "totalVolume5m": metrics.get("totalVolume5m"),
        "tradeCount5m": metrics.get("tradeCount5m"),
        "bookWallSide": book_wall.get("side"),
        "bookWallPrice": book_wall.get("price"),
        "volumeSpikeRatio": volume_spike.get("ratio"),
        "tradesVerified": metrics.get("tradesVerified", False),
    }


def merge_micro_history(previous: dict | None, entry: dict) -> list[dict]:
    history = previous.get("snapshots", []) if isinstance(previous, dict) else []
    history = [point for point in history if point.get("scrapedAt") != entry.get("scrapedAt")]
    history.append(snapshot_from_entry(entry))
    history.sort(key=lambda point: point.get("scrapedAt", ""))
    return history[-MICRO_HISTORY_POINTS:]


def build_micro_entry(ticker_id: str, now: datetime, previous: dict | None = None) -> dict:
    src = MICRO_SOURCES[ticker_id]
    book_soup = fetch_html(src["book_url"])

    trades_source = "biznesradar.pl"
    trades: list[MicroTrade] = []
    trade_date = now.date()
    verified = False

    try:
        trades_soup = fetch_html(src["trades_url"])
        trades, trade_date, verified = parse_trades_biznesradar(trades_soup, now.date())
        if not trades:
            raise RuntimeError(f"BiznesRadar nie zwrócił transakcji dla {ticker_id}")
    except Exception as e:
        log(f"[{ticker_id}] Błąd pobierania transakcji z BiznesRadar: {e}")
        fallback_url = src.get("trades_fallback_url")
        if fallback_url:
            try:
                log(f"[{ticker_id}] Próba pobrania transakcji z fallbacku ({fallback_url})...")
                fb_soup = fetch_html(fallback_url)
                fb_lines = text_lines(fb_soup.get_text("\n"))
                fb_trade_date = parse_trade_date(fb_lines, now)
                trades = parse_trades_table(fb_soup, fb_trade_date)
                trade_date = fb_trade_date
                trades_source = "gragieldowa.pl (niezweryfikowane)"
                verified = False
            except Exception as e_fb:
                log(f"[{ticker_id}] Fallback transakcji również nie powiódł się: {e_fb}")

    if not trades:
        raise RuntimeError(f"Nie udało się pobrać ani sparsować transakcji dla {ticker_id}")

    latest_trade_dt = datetime.fromisoformat(trades[-1].timestamp)
    updated_at = latest_trade_dt

    book_updated_at = parse_book_updated_at_from_soup(book_soup, now)
    bids = parse_book_table(book_soup, "arkusz_left")
    asks = parse_book_table(book_soup, "arkusz_right")
    book_is_stale = False
    if (not bids or not asks) and isinstance(previous, dict):
        previous_book = previous.get("book") or {}
        bids = [MicroLevel(**level) for level in previous_book.get("bids", []) if isinstance(level, dict)]
        asks = [MicroLevel(**level) for level in previous_book.get("asks", []) if isinstance(level, dict)]
        book_is_stale = bool(bids and asks)
    if not bids or not asks:
        log(f"[{ticker_id}] arkusz zleceń pusty — zapisuję analizę transakcji bez arkusza")

    if verified:
        pressure_1h = summarize_pressure(trades, latest_trade_dt, timedelta(hours=1))
        pressure_5m = summarize_pressure(trades, latest_trade_dt, timedelta(minutes=5))
    else:
        pressure_1h = summarize_unverified_pressure(trades, latest_trade_dt, timedelta(hours=1))
        pressure_5m = summarize_unverified_pressure(trades, latest_trade_dt, timedelta(minutes=5))

    bid_volume_top = sum(l.volume for l in bids)
    ask_volume_top = sum(l.volume for l in asks)
    imbalance = 0.0
    if bid_volume_top + ask_volume_top > 0:
        imbalance = (bid_volume_top - ask_volume_top) / (bid_volume_top + ask_volume_top)

    best_bid = bids[0].price if bids else None
    best_ask = asks[0].price if asks else None
    book_wall = build_book_wall_signal("bid", bids) or build_book_wall_signal("ask", asks)
    spread = round(best_ask - best_bid, 4) if best_bid is not None and best_ask is not None else None

    provisional_entry = {
        "symbol": src["symbol"],
        "source": "gragieldowa.pl",
        "scrapedAt": now.isoformat(),
        "marketDate": trade_date.isoformat(),
        "updatedAt": updated_at.isoformat(),
        "delayMinutes": MICRO_DELAY_MINUTES,
        "book": {
            "bids": [level_to_dict(level) for level in bids],
            "asks": [level_to_dict(level) for level in asks],
            "topBid": best_bid,
            "topAsk": best_ask,
            "spread": spread,
            "stale": book_is_stale,
            "updatedAt": book_updated_at.isoformat() if book_is_stale else updated_at.isoformat(),
        },
        "trades": {
            "latest": [trade_to_dict(t) for t in trades[-MICRO_TRADES_LIMIT:]][::-1],
            "latestTimestamp": trades[-1].timestamp,
            "count": len(trades),
            "verified": verified,
            "source": trades_source,
        },
        "metrics": {
            "tradesVerified": verified,
            "orderBookImbalance": round(imbalance, 4),
            "bidVolumeTop": bid_volume_top,
            "askVolumeTop": ask_volume_top,
            "tradeCount1h": pressure_1h["tradeCount"],
            "avgTradeSize1h": pressure_1h["avgTradeSize"],
            "uptickVolume1h": pressure_1h["uptickVolume"],
            "downtickVolume1h": pressure_1h["downtickVolume"],
            "flatVolume1h": pressure_1h["flatVolume"],
            "pressureDominance1h": pressure_1h["dominance"],
            "totalVolume1h": pressure_1h["totalVolume"],
            "tradeCount5m": pressure_5m["tradeCount"],
            "avgTradeSize5m": pressure_5m["avgTradeSize"],
            "uptickVolume5m": pressure_5m["uptickVolume"],
            "downtickVolume5m": pressure_5m["downtickVolume"],
            "pressureDominance5m": pressure_5m["dominance"],
            "totalVolume5m": pressure_5m["totalVolume"],
            "cumulativeDelta5m": pressure_5m["cumulativeDelta"],
        },
        "pressure1h": pressure_1h,
        "pressure5m": pressure_5m,
        "signals": {
            "bookWall": book_wall,
            "volumeSpike": None,
            "rollingImbalance5m": None,
        },
    }

    snapshots = merge_micro_history(previous, provisional_entry)
    if verified:
        previous_5m_volumes = [int(point.get("totalVolume5m") or 0) for point in snapshots[:-1]]
        volume_spike = build_volume_spike_signal(pressure_5m["totalVolume"], previous_5m_volumes)
    else:
        volume_spike = None

    recent_snapshots = [
        point for point in snapshots
        if point.get("scrapedAt")
        and datetime.fromisoformat(point["scrapedAt"]) >= now - timedelta(minutes=25)
    ]
    cum_delta_recent = (
        sum(int(point.get("cumulativeDelta5m") or 0) for point in recent_snapshots if point.get("cumulativeDelta5m") is not None)
        if verified else None
    )
    rolling_imbalance = {
        "points": len(recent_snapshots),
        "sum": round(sum(float(point.get("orderBookImbalance") or 0.0) for point in recent_snapshots), 4),
        "avg": round(
            sum(float(point.get("orderBookImbalance") or 0.0) for point in recent_snapshots) / max(len(recent_snapshots), 1),
            4,
        ),
        "cumulativeDelta": cum_delta_recent,
    }
    if recent_snapshots:
        rolling_imbalance["message"] = (
            "buy pressure trend"
            if rolling_imbalance["sum"] > 0
            else "sell pressure trend"
            if rolling_imbalance["sum"] < 0
            else "neutral pressure trend"
        )

    provisional_entry["signals"]["volumeSpike"] = volume_spike
    provisional_entry["signals"]["rollingImbalance5m"] = rolling_imbalance
    provisional_entry["snapshots"] = snapshots
    return provisional_entry


def refresh_market_micro(now: datetime) -> None:
    current = load_json(MICRO_PATH, {})
    if not isinstance(current, dict):
        current = {}
    tickers = current.setdefault("tickers", {})

    for ticker_id in MICRO_SOURCES:
        try:
            previous = tickers.get(ticker_id)
            tickers[ticker_id] = build_micro_entry(ticker_id, now, previous)
            log(f"[{ticker_id}] market micro updated")
        except Exception as e:
            log(f"[{ticker_id}] market micro WARN: {e}")
            prev = tickers.get(ticker_id, {})
            if isinstance(prev, dict):
                prev["lastError"] = {"message": str(e), "at": now.isoformat()}
                tickers[ticker_id] = prev

    current["updatedAt"] = now.isoformat()
    save_json(MICRO_PATH, current)


def update_history(ts: dict, slot: str, quote: Quote, now: datetime) -> None:
    today = now.date().isoformat()
    points = ts.setdefault("historyPoints", [])
    key = f"{today}@{slot}"
    point = {
        "key": key,
        "day": today,
        "slot": slot,
        "checkedAt": now.isoformat(),
        "marketDate": quote.date,
        "marketTime": quote.time,
        "close": quote.close,
        "open": quote.open_,
        "high": quote.high,
        "low": quote.low,
    }
    points = [p for p in points if p.get("key") != key]
    points.append(point)
    points.sort(key=lambda p: (p.get("day", ""), p.get("slot", ""), p.get("checkedAt", "")))

    days = []
    for p in reversed(points):
        day = p.get("day")
        if day and day not in days:
            days.append(day)
    keep_days = set(reversed(days[:HISTORY_DAYS]))
    ts["historyPoints"] = [p for p in points if p.get("day") in keep_days]


def build_message(t: dict, q: Quote) -> tuple[str, str, str] | None:
    """(title, body, kind) jeśli alert się należy, inaczej None."""
    name = t.get("name") or t.get("id") or t.get("ticker", "?")
    short = (t.get("id") or t.get("ticker") or "").upper()
    cur = t.get("currency", "")
    lower = float(t.get("lower"))
    upper = float(t.get("upper"))

    if q.close < lower:
        title = f"{short} ↓ {fmt_price(q.close, cur)}"
        body = f"{name}: spadek poniżej {fmt_price(lower, cur)}. Open {fmt_price(q.open_, cur)}, dzień: {fmt_price(q.low, cur)}–{fmt_price(q.high, cur)}."
        return title, body, "below"
    if q.close > upper:
        title = f"{short} ↑ {fmt_price(q.close, cur)}"
        body = f"{name}: wzrost powyżej {fmt_price(upper, cur)}. Open {fmt_price(q.open_, cur)}, dzień: {fmt_price(q.low, cur)}–{fmt_price(q.high, cur)}."
        return title, body, "above"
    return None


def process_ticker(t: dict, now: datetime, backfill: bool, test_push: bool,
                   subscription: dict | None, state: dict,
                   catch_up_missed_slots: bool) -> None:
    tid = t.get("id") or t.get("ticker", "?")
    tickers_state = state.setdefault("tickers", {})
    ts = tickers_state.setdefault(tid, {"lastBySlot": {}})
    slot = slot_for_ticker(now, t)
    if slot is None and backfill:
        slot = latest_past_slot_for_ticker(now, t)
    if slot is None and catch_up_missed_slots:
        slot = latest_unprocessed_past_slot_for_ticker(now, t, ts)
    log(f"[{tid}] slot={slot}")
    if slot is None:
        return

    today = now.date().isoformat()
    last_key = f"{today}@{slot}"
    if ts.get("lastKey") == last_key and not (backfill or test_push):
        log(f"[{tid}] slot {last_key} już obsłużony")
        return

    quote = fetch_quote(t)
    if quote is None:
        log(f"[{tid}] brak kursu, pomijam")
        return

    log(f"[{tid}] {quote.symbol} close={quote.close} ({quote.date} {quote.time})  thresholds: {t.get('lower')}/{t.get('upper')}")

    # Zapisz historię per slot
    ts.setdefault("lastBySlot", {})[slot] = {
        "date": quote.date,
        "time": quote.time,
        "close": quote.close,
        "open": quote.open_,
        "high": quote.high,
        "low": quote.low,
        "checkedAt": now.isoformat(),
    }
    update_history(ts, slot, quote, now)
    ts["lastKey"] = last_key
    ts["lastCheck"] = now.isoformat()
    ts["lastClose"] = quote.close

    msg = build_message(t, quote)
    should_push = msg is not None or (test_push and subscription)
    if not should_push:
        log(f"[{tid}] kurs w widełkach — push pominięty")
        return

    if msg is None:
        # FORCE — wyślij neutralną wiadomość bez progu
        cur = t.get("currency", "")
        short = (t.get("id") or t.get("ticker") or "").upper()
        title = f"{short} {fmt_price(quote.close, cur)}"
        body = f"Test: kurs w widełkach {fmt_price(float(t['lower']), cur)}–{fmt_price(float(t['upper']), cur)}."
        kind = "test"
    else:
        title, body, kind = msg

    if not subscription:
        log(f"[{tid}] brak subskrypcji — push pominięty (alert byłby: {title})")
        return
    if not os.environ.get("VAPID_PRIVATE_KEY", "").strip():
        log(f"[{tid}] brak VAPID_PRIVATE_KEY — push pominięty (alert byłby: {title})")
        return

    payload = {
        "title": title,
        "body": body,
        "tag": f"{tid}-{kind}",
        "data": {"ticker": tid, "symbol": quote.symbol, "close": quote.close, "kind": kind},
    }
    try:
        send_push(subscription, payload)
        log(f"[{tid}] Push wysłany: {title}")
        ts["lastAlert"] = {"title": title, "body": body, "kind": kind, "at": now.isoformat()}
    except WebPushException as e:
        log(f"[{tid}] WebPushException: {e}")
        if hasattr(e, "response") and e.response is not None and e.response.status_code in (404, 410):
            log("Subskrypcja wygasła — wyczyść data/subscription.json i włącz powiadomienia w PWA ponownie.")


def main() -> int:
    now = datetime.now(tz=WARSAW)
    # Backward-compat: FORCE_NOTIFY=true → backfill + test_push
    legacy_force = os.environ.get("FORCE_NOTIFY", "false").lower() == "true"
    backfill = legacy_force or os.environ.get("BACKFILL", "false").lower() == "true"
    test_push = legacy_force or os.environ.get("TEST_PUSH", "false").lower() == "true"
    catch_up_missed_slots = os.environ.get("CATCH_UP_MISSED_SLOTS", "false").lower() == "true"
    dry_run = os.environ.get("DRY_RUN", "false").lower() == "true"
    portfolio_only = os.environ.get("PORTFOLIO_ONLY", "false").lower() == "true"
    log(
        f"Warsaw now: {now.isoformat()}  backfill={backfill}  "
        f"test_push={test_push}  catch_up_missed_slots={catch_up_missed_slots}  "
        f"dry_run={dry_run}  portfolio_only={portfolio_only}"
    )

    cfg = load_json(CFG_PATH, None)
    if not cfg:
        log("Brak data/config.json — kończę.")
        return 0

    sub = load_json(SUB_PATH, None)
    if sub and not sub.get("endpoint"):
        sub = None
    if not sub:
        log("Brak subscription.json — push się nie wyśle, ale historia i ewentualny e-mail będą obsłużone.")

    state = load_json(STATE_PATH, {})
    if not isinstance(state, dict):
        state = {}

    if isinstance(cfg.get("portfolio"), dict):
        try:
            process_portfolio(cfg, now, state, sub, test_push, dry_run)
        except Exception as e:
            log(f"[portfolio] BŁĄD: {e}")

    if not portfolio_only:
        tickers = normalize_config(cfg)
        for t in tickers:
            try:
                process_ticker(t, now, backfill, test_push if not cfg.get("portfolio") else False, sub, state, catch_up_missed_slots)
            except Exception as e:
                log(f"[{t.get('id', '?')}] BŁĄD: {e}")

    save_json(STATE_PATH, state)
    if not portfolio_only:
        refresh_market_micro(now)
    return 0


if __name__ == "__main__":
    sys.exit(main())
