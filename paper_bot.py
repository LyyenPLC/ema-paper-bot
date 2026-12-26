import argparse
import csv
import html
import json
import os
import sys
import time
import urllib.error
import urllib.request
from datetime import datetime, timedelta, timezone

VN_TZ = timezone(timedelta(hours=7))

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(BASE_DIR, "config.json")
STATE_PATH = os.path.join(BASE_DIR, "state.json")
TRADES_CSV = os.path.join(BASE_DIR, "trades.csv")
EVENTS_LOG = os.path.join(BASE_DIR, "events.log")
DASHBOARD_HTML = os.path.join(BASE_DIR, "index.html")
CHARTS_DIR = os.path.join(BASE_DIR, "charts")
CHART_DECIMALS = {"BTCUSDT": 1, "ETHUSDT": 2, "SOLUSDT": 3, "BNBUSDT": 2}
CHART_TFS = [
    ("4h", "4H", "4h", 1000),
    ("1D", "1Dutc", "1d", 730),
    ("1M", "1Mutc", "1M", 120),
]

BINANCE_FAPI = "https://fapi.binance.com"
OKX_API = "https://www.okx.com"
USER_AGENT = "PaperEMABot/1.0 (read-only market monitor)"
BAR_4H_MS = 4 * 3600 * 1000
ACTIVE_EXCHANGE = "binance"  # auto-switches to 'okx' on geo-block (HTTP 451/403)


def okx_inst(symbol):
    base = symbol.replace("USDT", "")
    return f"{base}-USDT-SWAP"


def utc_now_ms():
    return int(time.time() * 1000)


def fmt_utc(ms):
    return datetime.fromtimestamp(ms / 1000.0, tz=timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")


def fmt_local(ms):
    return datetime.fromtimestamp(ms / 1000.0, tz=VN_TZ).strftime("%Y-%m-%d %H:%M:%S")


def period_key(ms, kind):
    dt = datetime.fromtimestamp(ms / 1000.0, tz=VN_TZ)
    if kind == "day":
        return dt.strftime("%Y-%m-%d")
    if kind == "month":
        return dt.strftime("%Y-%m")
    return dt.strftime("%Y")


def ensure_daily_snapshots(state, now_ms, eq):
    """Track chained daily MTM equity open/high/low/close in local time.
    Chaining prev day close -> next day open guarantees sum(daily delta) == monthly == yearly.
    """
    snaps = state.setdefault("daily_snapshots", {})
    today = period_key(now_ms, "day")
    if today not in snaps:
        if snaps:
            last_day = max(snaps.keys())
            open_eq = snaps[last_day]["close_eq"]
        else:
            open_eq = state["start_equity"]
        snaps[today] = {
            "open_eq": round(open_eq, 6),
            "high_eq": round(max(open_eq, eq), 6),
            "low_eq": round(min(open_eq, eq), 6),
            "close_eq": round(eq, 6),
        }
    else:
        rec = snaps[today]
        rec["high_eq"] = round(max(rec["high_eq"], eq), 6)
        rec["low_eq"] = round(min(rec["low_eq"], eq), 6)
        rec["close_eq"] = round(eq, 6)
    return snaps


def aggregate_pnl(state, kind, current_eq=None, now_ms=None):
    """Aggregate MTM equity change and closed-trade metrics by 'day', 'month', or 'year'."""
    if now_ms is None:
        now_ms = state.get("last_poll_ms", utc_now_ms())
    snaps = dict(state.get("daily_snapshots", {}))
    if not snaps and current_eq is not None:
        snaps[period_key(now_ms, "day")] = {
            "open_eq": state["start_equity"],
            "high_eq": max(state["start_equity"], current_eq),
            "low_eq": min(state["start_equity"], current_eq),
            "close_eq": current_eq,
        }

    buckets = {}
    for day_key in sorted(snaps.keys()):
        d = snaps[day_key]
        pk = day_key if kind == "day" else (day_key[:7] if kind == "month" else day_key[:4])
        if pk not in buckets:
            buckets[pk] = {
                "period": pk,
                "open_eq": d["open_eq"],
                "close_eq": d["close_eq"],
                "high_eq": d["high_eq"],
                "low_eq": d["low_eq"],
                "closed_n": 0,
                "wins": 0,
                "realized_pnl": 0.0,
                "fees": 0.0,
                "funding": 0.0,
            }
        else:
            b = buckets[pk]
            b["close_eq"] = d["close_eq"]
            b["high_eq"] = max(b["high_eq"], d["high_eq"])
            b["low_eq"] = min(b["low_eq"], d["low_eq"])

    for t in state.get("closed_trades", []):
        pk = period_key(t["exit_ms"], kind)
        if pk not in buckets:
            eq_a = t.get("equity_after", state["start_equity"])
            open_guess = eq_a - t["net_pnl_usd"]
            buckets[pk] = {
                "period": pk,
                "open_eq": open_guess,
                "close_eq": eq_a,
                "high_eq": max(open_guess, eq_a),
                "low_eq": min(open_guess, eq_a),
                "closed_n": 0,
                "wins": 0,
                "realized_pnl": 0.0,
                "fees": 0.0,
                "funding": 0.0,
            }
        b = buckets[pk]
        b["closed_n"] += 1
        if t["net_pnl_usd"] > 0:
            b["wins"] += 1
        b["realized_pnl"] += t["net_pnl_usd"]
        b["fees"] += t["fees_usd"]
        b["funding"] += t["funding_usd"]

    rows = []
    for pk in sorted(buckets.keys(), reverse=True):
        b = buckets[pk]
        mtm_pnl = b["close_eq"] - b["open_eq"]
        mtm_pct = (mtm_pnl / b["open_eq"] * 100.0) if b["open_eq"] > 0 else 0.0
        wr = (b["wins"] / b["closed_n"] * 100.0) if b["closed_n"] > 0 else None
        rows.append({
            "period": pk,
            "open_eq": b["open_eq"],
            "close_eq": b["close_eq"],
            "high_eq": b["high_eq"],
            "low_eq": b["low_eq"],
            "mtm_pnl": mtm_pnl,
            "mtm_pct": mtm_pct,
            "closed_n": b["closed_n"],
            "wins": b["wins"],
            "wr": wr,
            "realized_pnl": b["realized_pnl"],
            "fees": b["fees"],
            "funding": b["funding"],
        })
    return rows


def current_period_summary(state, eq, now_ms):
    out = {}
    for kind in ("day", "month", "year"):
        pk = period_key(now_ms, kind)
        rows = aggregate_pnl(state, kind, current_eq=eq, now_ms=now_ms)
        match = next((r for r in rows if r["period"] == pk), None)
        if match is None:
            match = {
                "period": pk, "open_eq": eq, "close_eq": eq, "mtm_pnl": 0.0,
                "mtm_pct": 0.0, "closed_n": 0, "wins": 0, "wr": None,
                "realized_pnl": 0.0, "fees": 0.0, "funding": 0.0,
            }
        out[kind] = match
    return out


def load_config():
    with open(CONFIG_PATH, "r", encoding="utf-8") as f:
        return json.load(f)


def log_event(msg):
    line = f"[{fmt_local(utc_now_ms())}] {msg}"
    print(line, flush=True)
    with open(EVENTS_LOG, "a", encoding="utf-8") as f:
        f.write(line + "\n")


def api_get_json(url_or_path, retries=3):
    url = url_or_path if url_or_path.startswith("http") else (BINANCE_FAPI + url_or_path)
    last_err = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=15) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            last_err = e
            if e.code in (451, 403):
                # Do not retry geo-blocks repeatedly
                raise RuntimeError(f"GET {url} failed: HTTP Error {e.code}")
            if attempt < retries - 1:
                time.sleep(1.5 * (attempt + 1))
        except Exception as e:
            last_err = e
            if attempt < retries - 1:
                time.sleep(1.5 * (attempt + 1))
    raise RuntimeError(f"GET {url} failed: {last_err}")


def detect_exchange():
    global ACTIVE_EXCHANGE
    if ACTIVE_EXCHANGE == "okx":
        return "okx"
    try:
        api_get_json("/fapi/v1/ticker/bookTicker?symbol=BTCUSDT", retries=1)
        ACTIVE_EXCHANGE = "binance"
    except Exception as e:
        if "451" in str(e) or "403" in str(e):
            ACTIVE_EXCHANGE = "okx"
            log_event(f"Binance Futures blocked on this runner ({e}); switching to OKX USDT-SWAP public API.")
        else:
            raise
    return ACTIVE_EXCHANGE


def fetch_closed_4h_bars(symbol, limit=300):
    if ACTIVE_EXCHANGE == "okx":
        d = api_get_json(f"{OKX_API}/api/v5/market/candles?instId={okx_inst(symbol)}&bar=4H&limit={limit}")
        closed = []
        for k in d.get("data", []):
            if str(k[8]) != "1":
                continue
            ot = int(k[0])
            closed.append((ot, float(k[1]), float(k[2]), float(k[3]), float(k[4]), float(k[5]), ot + BAR_4H_MS - 1))
        closed.sort(key=lambda x: x[0])
        return closed

    raw = api_get_json(f"/fapi/v1/klines?symbol={symbol}&interval=4h&limit={limit}")
    now_ms = utc_now_ms()
    closed = []
    for k in raw:
        close_time = int(k[6])
        if close_time < now_ms:
            closed.append((
                int(k[0]), float(k[1]), float(k[2]), float(k[3]), float(k[4]), float(k[5]), close_time
            ))
    return closed


def fetch_book_ticker(symbol):
    if ACTIVE_EXCHANGE == "okx":
        d = api_get_json(f"{OKX_API}/api/v5/market/ticker?instId={okx_inst(symbol)}")
        row = d["data"][0]
        bid, ask = float(row["bidPx"]), float(row["askPx"])
        return bid, ask, (bid + ask) / 2.0

    d = api_get_json(f"/fapi/v1/ticker/bookTicker?symbol={symbol}")
    bid = float(d["bidPrice"])
    ask = float(d["askPrice"])
    return bid, ask, (bid + ask) / 2.0


def fetch_premium_index(symbol):
    if ACTIVE_EXCHANGE == "okx":
        mp_d = api_get_json(f"{OKX_API}/api/v5/public/mark-price?instType=SWAP&instId={okx_inst(symbol)}")
        fr_d = api_get_json(f"{OKX_API}/api/v5/public/funding-rate?instId={okx_inst(symbol)}")
        return {
            "mark_price": float(mp_d["data"][0]["markPx"]),
            "last_funding_rate": float(fr_d["data"][0]["fundingRate"]),
            "next_funding_time": int(fr_d["data"][0]["fundingTime"]),
        }

    d = api_get_json(f"/fapi/v1/premiumIndex?symbol={symbol}")
    return {
        "mark_price": float(d["markPrice"]),
        "last_funding_rate": float(d["lastFundingRate"]),
        "next_funding_time": int(d["nextFundingTime"]),
    }


def fetch_funding_since(symbol, start_ms, end_ms):
    if start_ms >= end_ms:
        return []
    if ACTIVE_EXCHANGE == "okx":
        d = api_get_json(f"{OKX_API}/api/v5/public/funding-rate-history?instId={okx_inst(symbol)}&limit=100")
        out = []
        for x in d.get("data", []):
            ft = int(x["fundingTime"])
            if start_ms <= ft <= end_ms:
                rate = float(x.get("realizedRate") or x.get("fundingRate") or 0.0)
                out.append((ft, rate))
        out.sort()
        return out

    raw = api_get_json(
        f"/fapi/v1/fundingRate?symbol={symbol}&startTime={start_ms}&endTime={end_ms}&limit=100"
    )
    out = []
    for x in raw:
        out.append((int(x["fundingTime"]), float(x["fundingRate"])))
    out.sort()
    return out


def fetch_catchup_5m(symbol, start_ms, end_ms):
    if start_ms >= end_ms:
        return []
    if ACTIVE_EXCHANGE == "okx":
        d = api_get_json(f"{OKX_API}/api/v5/market/candles?instId={okx_inst(symbol)}&bar=5m&limit=300")
        out = []
        for k in d.get("data", []):
            ot = int(k[0])
            ct = ot + 5 * 60 * 1000 - 1
            if ct >= start_ms and ot <= end_ms:
                out.append((ot, float(k[1]), float(k[2]), float(k[3]), float(k[4]), ct))
        out.sort(key=lambda x: x[0])
        return out

    raw = api_get_json(
        f"/fapi/v1/klines?symbol={symbol}&interval=5m&startTime={start_ms}&endTime={end_ms}&limit=1500"
    )
    return [(int(k[0]), float(k[1]), float(k[2]), float(k[3]), float(k[4]), int(k[6])) for k in raw]


def compute_ema(values, period):
    n = len(values)
    ema = [None] * n
    if n < period:
        return ema
    k = 2.0 / (period + 1.0)
    val = sum(values[:period]) / period
    ema[period - 1] = val
    for i in range(period, n):
        val = values[i] * k + val * (1.0 - k)
        ema[i] = val
    return ema


def compute_atr(bars, period=14):
    n = len(bars)
    atr = [None] * n
    if n <= period:
        return atr
    tr = [0.0] * n
    for i in range(1, n):
        h, l, pc = bars[i][2], bars[i][3], bars[i - 1][4]
        tr[i] = max(h - l, abs(h - pc), abs(l - pc))
    val = sum(tr[1 : period + 1]) / period
    atr[period] = val
    for i in range(period + 1, n):
        val = (val * (period - 1) + tr[i]) / period
        atr[i] = val
    return atr


def ensure_trades_csv():
    if not os.path.exists(TRADES_CSV):
        with open(TRADES_CSV, "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow([
                "trade_id", "symbol", "side", "entry_time_local", "exit_time_local",
                "entry_price", "exit_price", "sl_price", "tp_price",
                "notional_usd", "qty", "gross_pnl_usd", "fees_usd", "funding_usd",
                "net_pnl_usd", "r_mult", "reason", "equity_after"
            ])


def append_trade_csv(rec):
    ensure_trades_csv()
    with open(TRADES_CSV, "a", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow([
            rec["trade_id"], rec["symbol"], rec["side_label"],
            fmt_local(rec["entry_ms"]), fmt_local(rec["exit_ms"]),
            round(rec["entry_price"], 6), round(rec["exit_price"], 6),
            round(rec["sl_price"], 6), round(rec["tp_price"], 6),
            round(rec["notional_usd"], 2), round(rec["qty"], 6),
            round(rec["gross_pnl_usd"], 4), round(rec["fees_usd"], 4),
            round(rec["funding_usd"], 4), round(rec["net_pnl_usd"], 4),
            round(rec["r_mult"], 3), rec["reason"], round(rec["equity_after"], 2),
        ])


def load_or_init_state(cfg, reset=False):
    if os.path.exists(STATE_PATH) and not reset:
        with open(STATE_PATH, "r", encoding="utf-8") as f:
            return json.load(f)

    now_ms = utc_now_ms()
    start_eq = float(cfg["start_equity"])
    last_bar_ts = {}
    for sym in cfg["symbols"]:
        bars = fetch_closed_4h_bars(sym, limit=60)
        last_bar_ts[sym] = bars[-1][0] if bars else 0

    state = {
        "created_at_ms": now_ms,
        "last_poll_ms": now_ms,
        "start_equity": start_eq,
        "cash": start_eq,
        "peak_equity": start_eq,
        "max_dd_pct": 0.0,
        "next_trade_id": 1,
        "total_fees_usd": 0.0,
        "total_funding_usd": 0.0,
        "realized_pnl_usd": 0.0,
        "open_positions": {},
        "last_signal_bar_ts": last_bar_ts,
        "closed_trades": [],
        "equity_history": [[now_ms, start_eq]],
        "daily_snapshots": {
            period_key(now_ms, "day"): {
                "open_eq": start_eq, "high_eq": start_eq, "low_eq": start_eq, "close_eq": start_eq
            }
        },
        "snapshots": {},
    }
    save_state(state)
    ensure_trades_csv()
    log_event(
        f"Initialized PAPER wallet: ${start_eq:,.2f} | risk={cfg['risk_pct']*100:.2f}%/trade "
        f"| EMA({cfg['ema_fast']}/{cfg['ema_slow']}) ATR {cfg['atr_tp_mult']}x/{cfg['atr_sl_mult']}x "
        f"| symbols={','.join(cfg['symbols'])} (waiting for next fresh 4h close crossover)"
    )
    return state


def save_state(state):
    tmp = STATE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(state, f, indent=2)
    os.replace(tmp, STATE_PATH)


def calc_equity(state, marks):
    eq = state["cash"]
    for sym, pos in state["open_positions"].items():
        mp = marks.get(sym, pos["entry_price"])
        eq += pos["side"] * pos["qty"] * (mp - pos["entry_price"])
    return eq


def close_position(state, cfg, sym, exit_price, exit_ms, reason, marks):
    pos = state["open_positions"].pop(sym)
    gross = pos["side"] * pos["qty"] * (exit_price - pos["entry_price"])
    exit_fee = pos["qty"] * exit_price * cfg["fee_side"]
    state["cash"] += gross - exit_fee
    state["total_fees_usd"] += exit_fee

    total_fees = pos["entry_fee"] + exit_fee
    net = gross - total_fees - pos["funding_paid"]
    state["realized_pnl_usd"] += net
    risk_usd = pos["notional_usd"] * pos["sl_dist_pct"]
    r_mult = net / risk_usd if risk_usd > 0 else 0.0

    marks_copy = dict(marks)
    marks_copy[sym] = exit_price
    eq_after = calc_equity(state, marks_copy)

    rec = {
        "trade_id": pos["trade_id"],
        "symbol": sym,
        "side_label": "LONG" if pos["side"] == 1 else "SHORT",
        "entry_ms": pos["entry_ms"],
        "exit_ms": exit_ms,
        "entry_price": pos["entry_price"],
        "exit_price": exit_price,
        "sl_price": pos["sl_price"],
        "tp_price": pos["tp_price"],
        "notional_usd": pos["notional_usd"],
        "qty": pos["qty"],
        "gross_pnl_usd": gross,
        "fees_usd": total_fees,
        "funding_usd": pos["funding_paid"],
        "net_pnl_usd": net,
        "r_mult": r_mult,
        "reason": reason,
        "equity_after": eq_after,
    }
    state["closed_trades"].append(rec)
    append_trade_csv(rec)
    log_event(
        f"CLOSE #{rec['trade_id']} {sym} {rec['side_label']} ({reason}) @ {exit_price:,.4f} | "
        f"net={net:+.2f}$ ({r_mult:+.2f}R) fee={total_fees:.2f}$ fund={pos['funding_paid']:+.2f}$ | "
        f"eq=${eq_after:,.2f}"
    )


def settle_funding_for_open(state, now_ms):
    for sym, pos in state["open_positions"].items():
        start_ms = pos["last_funding_ms"] + 1
        events = fetch_funding_since(sym, start_ms, now_ms)
        for ft, rate in events:
            if ft <= pos["entry_ms"] or ft <= pos["last_funding_ms"]:
                continue
            cost = pos["side"] * rate * pos["notional_usd"]
            state["cash"] -= cost
            state["total_funding_usd"] += cost
            pos["funding_paid"] += cost
            pos["last_funding_ms"] = ft
            log_event(
                f"FUNDING #{pos['trade_id']} {sym} rate={rate*100:+.4f}% -> cost={cost:+.4f}$ "
                f"(cum fund={pos['funding_paid']:+.4f}$)"
            )


def check_exit_catchup_and_live(state, cfg, marks, bids, asks):
    now_ms = utc_now_ms()
    to_close = []
    for sym, pos in list(state["open_positions"].items()):
        s = pos["side"]
        tp_p = pos["tp_price"]
        sl_p = pos["sl_price"]
        # 1) Catch up missed 5m bars if bot was offline/delayed
        since_ms = pos.get("last_checked_ms", pos["entry_ms"])
        if now_ms - since_ms > 5 * 60 * 1000:
            bars5 = fetch_catchup_5m(sym, since_ms, now_ms)
            hit = None
            for b in bars5:
                bt, bo, bh, bl, bc, bct = b
                if bct <= pos["entry_ms"]:
                    continue
                if s == 1:
                    if bl <= sl_p:
                        hit = (sl_p if bo > sl_p else bo, bt, "SL_catchup")
                        break
                    if bh >= tp_p:
                        hit = (tp_p, bct, "TP_catchup")
                        break
                else:
                    if bh >= sl_p:
                        hit = (sl_p if bo < sl_p else bo, bt, "SL_catchup")
                        break
                    if bl <= tp_p:
                        hit = (tp_p, bct, "TP_catchup")
                        break
            if hit is not None:
                to_close.append((sym, hit[0], hit[1], hit[2]))
                continue

        # 2) Check live executable bid/ask (conservative taker execution)
        pos["last_checked_ms"] = now_ms
        if s == 1:
            exit_px = bids[sym]
            if exit_px <= sl_p:
                to_close.append((sym, exit_px, now_ms, "SL"))
            elif exit_px >= tp_p:
                to_close.append((sym, exit_px, now_ms, "TP"))
        else:
            exit_px = asks[sym]
            if exit_px >= sl_p:
                to_close.append((sym, exit_px, now_ms, "SL"))
            elif exit_px <= tp_p:
                to_close.append((sym, exit_px, now_ms, "TP"))

    for sym, exit_px, exit_ms, reason in to_close:
        close_position(state, cfg, sym, exit_px, exit_ms, reason, marks)


def fetch_recent_chart_bars(symbol, okx_bar, bin_bar, limit=12):
    dec = CHART_DECIMALS.get(symbol, 2)
    if ACTIVE_EXCHANGE == "okx":
        d = api_get_json(f"{OKX_API}/api/v5/market/candles?instId={okx_inst(symbol)}&bar={okx_bar}&limit={limit}")
        out = []
        for k in d.get("data", []):
            out.append([
                int(k[0]) // 1000,
                round(float(k[1]), dec),
                round(float(k[2]), dec),
                round(float(k[3]), dec),
                round(float(k[4]), dec),
                round(float(k[7]), 0),
            ])
        out.sort(key=lambda x: x[0])
        return out
    raw = api_get_json(f"/fapi/v1/klines?symbol={symbol}&interval={bin_bar}&limit={limit}")
    return [
        [
            int(k[0]) // 1000,
            round(float(k[1]), dec),
            round(float(k[2]), dec),
            round(float(k[3]), dec),
            round(float(k[4]), dec),
            round(float(k[7]), 0),
        ]
        for k in raw
    ]


def update_charts(cfg, now_ms):
    """Incrementally merge latest forming + recent closed candles into charts/{SYM}.json."""
    os.makedirs(CHARTS_DIR, exist_ok=True)
    for sym in cfg["symbols"]:
        fp = os.path.join(CHARTS_DIR, f"{sym}.json")
        if os.path.exists(fp):
            try:
                with open(fp, "r", encoding="utf-8") as f:
                    payload = json.load(f)
            except Exception:
                payload = {"symbol": sym, "bars": {}}
        else:
            payload = {"symbol": sym, "bars": {}}

        bars_map = payload.setdefault("bars", {})
        for tf_key, okx_bar, bin_bar, max_keep in CHART_TFS:
            existing = {b[0]: b for b in bars_map.get(tf_key, [])}
            lim = 12 if len(existing) >= 50 else min(max_keep, 100)
            try:
                recent = fetch_recent_chart_bars(sym, okx_bar, bin_bar, limit=lim)
            except Exception as e:
                log_event(f"WARN  chart update {sym} {tf_key}: {e}")
                continue
            for row in recent:
                existing[row[0]] = row
            merged = [existing[t] for t in sorted(existing.keys())[-max_keep:]]
            bars_map[tf_key] = merged

        payload["symbol"] = sym
        payload["source"] = "OKX USDT-SWAP" if ACTIVE_EXCHANGE == "okx" else "Binance Futures"
        payload["updated_ms"] = now_ms
        tmp = fp + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(payload, f, separators=(",", ":"))
        os.replace(tmp, fp)


def run_cycle(state, cfg):
    detect_exchange()
    now_ms = utc_now_ms()
    # Expected open_time of the most recently closed 4h bar
    expected_closed_open_ms = ((now_ms // BAR_4H_MS) - 1) * BAR_4H_MS
    marks = {}
    bids = {}
    asks = {}
    snapshots = {}
    prev_snaps = state.get("snapshots", {})

    for sym in cfg["symbols"]:
        bid, ask, mid = fetch_book_ticker(sym)
        prem = fetch_premium_index(sym)
        bids[sym] = bid
        asks[sym] = ask
        marks[sym] = prem["mark_price"]

        prev_sn = prev_snaps.get(sym)
        need_klines = (
            prev_sn is None
            or prev_sn.get("last_closed_bar_ms", 0) < expected_closed_open_ms
        )
        if need_klines:
            bars = fetch_closed_4h_bars(sym, limit=300)
            closes = [b[4] for b in bars]
            ef = compute_ema(closes, cfg["ema_fast"])
            es = compute_ema(closes, cfg["ema_slow"])
            atr = compute_atr(bars, cfg["atr_period"])
            cur_f, cur_s, prev_f, prev_s, cur_atr = ef[-1], es[-1], ef[-2], es[-2], atr[-1]
            last_closed_bar_ms = bars[-1][0]
            last_closed_close = bars[-1][4]
        else:
            cur_f = prev_sn["ema_fast"]
            cur_s = prev_sn["ema_slow"]
            prev_f = prev_sn["prev_ema_fast"]
            prev_s = prev_sn["prev_ema_slow"]
            cur_atr = prev_sn["atr"]
            last_closed_bar_ms = prev_sn["last_closed_bar_ms"]
            last_closed_close = prev_sn["last_closed_close"]

        gap_pct = (cur_f - cur_s) / cur_s * 100.0 if cur_s else 0.0
        trend = "BULL (EMA20 > EMA50)" if cur_f > cur_s else "BEAR (EMA20 < EMA50)"
        snapshots[sym] = {
            "mark_price": prem["mark_price"],
            "bid": bid,
            "ask": ask,
            "spread_bps": (ask - bid) / mid * 10000.0 if mid > 0 else 0.0,
            "ema_fast": cur_f,
            "ema_slow": cur_s,
            "prev_ema_fast": prev_f,
            "prev_ema_slow": prev_s,
            "gap_pct": gap_pct,
            "trend": trend,
            "atr": cur_atr,
            "atr_pct": cur_atr / prem["mark_price"] * 100.0 if prem["mark_price"] > 0 else 0.0,
            "sl_est_pct": (cfg["atr_sl_mult"] * cur_atr) / prem["mark_price"] * 100.0 if prem["mark_price"] > 0 else 0.0,
            "tp_est_pct": (cfg["atr_tp_mult"] * cur_atr) / prem["mark_price"] * 100.0 if prem["mark_price"] > 0 else 0.0,
            "funding_rate_pct": prem["last_funding_rate"] * 100.0,
            "next_funding_ms": prem["next_funding_time"],
            "last_closed_bar_ms": last_closed_bar_ms,
            "last_closed_close": last_closed_close,
        }

    # Settle funding and check exits on existing positions first
    settle_funding_for_open(state, now_ms)
    check_exit_catchup_and_live(state, cfg, marks, bids, asks)

    # Check for fresh 4h bar close crossovers
    for sym in cfg["symbols"]:
        snap = snapshots[sym]
        last_ts = snap["last_closed_bar_ts"] if False else snap["last_closed_bar_ms"]
        prev_seen = state["last_signal_bar_ts"].get(sym, 0)
        if last_ts <= prev_seen:
            continue

        state["last_signal_bar_ts"][sym] = last_ts
        pf, ps = snap["prev_ema_fast"], snap["prev_ema_slow"]
        cf, cs = snap["ema_fast"], snap["ema_slow"]
        sig = 0
        if pf <= ps and cf > cs:
            sig = 1
        elif pf >= ps and cf < cs:
            sig = -1

        log_event(
            f"4H BAR CLOSED {sym} ({fmt_utc(last_ts)}): close={snap['last_closed_close']:,.4f} "
            f"EMA{cfg['ema_fast']}={cf:,.4f} EMA{cfg['ema_slow']}={cs:,.4f} (gap {snap['gap_pct']:+.2f}%) "
            f"ATR={snap['atr']:,.4f} | sig={'LONG' if sig==1 else 'SHORT' if sig==-1 else 'NONE'}"
        )

        if sig != 0 and sym not in state["open_positions"]:
            cur_eq = calc_equity(state, marks)
            entry_px = asks[sym] if sig == 1 else bids[sym]
            a = snap["atr"]
            sl_p = entry_px - cfg["atr_sl_mult"] * a if sig == 1 else entry_px + cfg["atr_sl_mult"] * a
            tp_p = entry_px + cfg["atr_tp_mult"] * a if sig == 1 else entry_px - cfg["atr_tp_mult"] * a
            sl_dist_pct = abs(entry_px - sl_p) / entry_px
            if sl_dist_pct > 0 and cur_eq > 0:
                notional = min(cur_eq * cfg["risk_pct"] / sl_dist_pct, cur_eq * cfg["max_lev_per_sym"])
                qty = notional / entry_px
                entry_fee = notional * cfg["fee_side"]
                state["cash"] -= entry_fee
                state["total_fees_usd"] += entry_fee
                tid = state["next_trade_id"]
                state["next_trade_id"] += 1
                state["open_positions"][sym] = {
                    "trade_id": tid,
                    "symbol": sym,
                    "side": sig,
                    "entry_ms": now_ms,
                    "last_checked_ms": now_ms,
                    "last_funding_ms": now_ms,
                    "entry_price": entry_px,
                    "sl_price": sl_p,
                    "tp_price": tp_p,
                    "sl_dist_pct": sl_dist_pct,
                    "notional_usd": notional,
                    "qty": qty,
                    "entry_fee": entry_fee,
                    "funding_paid": 0.0,
                }
                side_lbl = "LONG" if sig == 1 else "SHORT"
                log_event(
                    f"OPEN  #{tid} {sym} {side_lbl} @ {entry_px:,.4f} | SL={sl_p:,.4f} (-{sl_dist_pct*100:.2f}%) "
                    f"TP={tp_p:,.4f} (+{abs(tp_p-entry_px)/entry_px*100:.2f}%) | "
                    f"notional=${notional:,.2f} risk=${notional*sl_dist_pct:.2f} fee=${entry_fee:.2f}"
                )
        elif sig != 0 and sym in state["open_positions"]:
            log_event(f"SKIP  {sym} signal {'LONG' if sig==1 else 'SHORT'}: already has open position")

    # Update equity metrics & history (sample every 15 minutes max density)
    eq = calc_equity(state, marks)
    if eq > state["peak_equity"]:
        state["peak_equity"] = eq
    if state["peak_equity"] > 0:
        dd = (state["peak_equity"] - eq) / state["peak_equity"] * 100.0
        if dd > state["max_dd_pct"]:
            state["max_dd_pct"] = dd

    hist = state["equity_history"]
    if not hist or now_ms - hist[-1][0] >= 15 * 60 * 1000:
        hist.append([now_ms, round(eq, 4)])
        if len(hist) > 5000:
            state["equity_history"] = hist[-5000:]

    state["last_poll_ms"] = now_ms
    state["data_source"] = "OKX USDT-SWAP" if ACTIVE_EXCHANGE == "okx" else "Binance Futures"
    state["snapshots"] = snapshots
    ensure_daily_snapshots(state, now_ms, eq)
    save_state(state)
    update_charts(cfg, now_ms)
    render_dashboard(state, cfg, eq, marks)
    return eq


def build_equity_svg(hist, start_eq):
    if len(hist) < 2:
        pts = [(0, start_eq), (1, start_eq)]
    else:
        pts = hist
    w, h, pad = 760, 190, 26
    vals = [p[1] for p in pts]
    vmin = min(min(vals), start_eq * 0.995)
    vmax = max(max(vals), start_eq * 1.005)
    span = vmax - vmin if vmax > vmin else 1.0
    coords = []
    for idx, (_, v) in enumerate(pts):
        x = pad + idx * (w - 2 * pad) / max(len(pts) - 1, 1)
        y = h - pad - (v - vmin) / span * (h - 2 * pad)
        coords.append((x, y))
    poly = " ".join(f"{x:.1f},{y:.1f}" for x, y in coords)
    area = f"{coords[0][0]:.1f},{h-pad:.1f} {poly} {coords[-1][0]:.1f},{h-pad:.1f}"
    y0 = h - pad - (start_eq - vmin) / span * (h - 2 * pad)
    color = "#34d399" if vals[-1] >= start_eq else "#f87171"
    lx, ly = coords[-1]
    return (
        f'<svg viewBox="0 0 {w} {h}" style="width:100%;height:auto;display:block">'
        f'<defs><linearGradient id="eqGrad" x1="0" y1="0" x2="0" y2="1">'
        f'<stop offset="0%" stop-color="{color}" stop-opacity="0.28"/>'
        f'<stop offset="100%" stop-color="{color}" stop-opacity="0.0"/>'
        f'</linearGradient></defs>'
        f'<line x1="{pad}" y1="{y0:.1f}" x2="{w-pad}" y2="{y0:.1f}" stroke="#475569" stroke-dasharray="4,4" stroke-width="1"/>'
        f'<polygon fill="url(#eqGrad)" points="{area}"/>'
        f'<polyline fill="none" stroke="{color}" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round" points="{poly}"/>'
        f'<circle cx="{lx:.1f}" cy="{ly:.1f}" r="4.5" fill="{color}"/>'
        f'<text x="{pad}" y="16" fill="#94a3b8" font-size="11">Cao ${vmax:,.2f}</text>'
        f'<text x="{pad}" y="{h-7}" fill="#94a3b8" font-size="11">Thấp ${vmin:,.2f}</text>'
        f'<text x="{w-pad}" y="{y0-5:.1f}" text-anchor="end" fill="#94a3b8" font-size="10">Gốc ${start_eq:,.0f}</text>'
        f'</svg>'
    )


def build_pnl_rows_html(rows):
    if not rows:
        return "<tr><td colspan='8' class='empty-cell'>Chưa có dữ liệu.</td></tr>"
    out = ""
    for r in rows:
        cls = "pos" if r["mtm_pnl"] >= 0 else "neg"
        rcls = "pos" if r["realized_pnl"] >= 0 else "neg"
        wr_txt = f"{r['closed_n']} ({r['wr']:.1f}%)" if r["wr"] is not None else "0"
        f_val = 0.0 if abs(r["funding"]) < 1e-9 else -r["funding"]
        fee_val = 0.0 if abs(r["fees"]) < 1e-9 else -r["fees"]
        out += (
            f"<tr>"
            f"<td><b>{html.escape(r['period'])}</b></td>"
            f"<td class='r'>${r['open_eq']:,.2f}</td>"
            f"<td class='r'>${r['close_eq']:,.2f}</td>"
            f"<td class='r {cls}'><b>{r['mtm_pnl']:+,.2f}$ ({r['mtm_pct']:+.2f}%)</b></td>"
            f"<td class='r {rcls}'>{r['realized_pnl']:+,.2f}$</td>"
            f"<td class='r'>{wr_txt}</td>"
            f"<td class='r'>{fee_val:+.2f}$</td>"
            f"<td class='r'>{f_val:+.2f}$</td>"
            f"</tr>"
        )
    return out


def build_pnl_cards_html(rows):
    if not rows:
        return "<div class='empty-box'>Chưa có dữ liệu kỳ này.</div>"
    out = ""
    for r in rows:
        cls = "pos" if r["mtm_pnl"] >= 0 else "neg"
        pill = "pill-pos" if r["mtm_pnl"] >= 0 else "pill-neg"
        wr_txt = f"{r['closed_n']} lệnh · WR {r['wr']:.0f}%" if r["wr"] is not None else "0 lệnh đóng"
        f_val = 0.0 if abs(r["funding"]) < 1e-9 else -r["funding"]
        fee_val = 0.0 if abs(r["fees"]) < 1e-9 else -r["fees"]
        out += (
            f"<div class='mini-card'>"
            f"<div class='mc-top'><b>{html.escape(r['period'])}</b>"
            f"<span class='pill {pill}'>{r['mtm_pnl']:+,.2f}$ ({r['mtm_pct']:+.2f}%)</span></div>"
            f"<div class='mc-grid'>"
            f"<div><span>Đầu → Cuối</span><b>${r['open_eq']:,.2f} → ${r['close_eq']:,.2f}</b></div>"
            f"<div><span>Lãi chốt</span><b class='{cls}'>{r['realized_pnl']:+,.2f}$</b></div>"
            f"<div><span>Khối lượng</span><b>{wr_txt}</b></div>"
            f"<div><span>Phí / Funding</span><b>{fee_val:+.2f}$ / {f_val:+.2f}$</b></div>"
            f"</div></div>"
        )
    return out


def render_dashboard(state, cfg, eq, marks):
    start_eq = state["start_equity"]
    pnl = eq - start_eq
    pnl_pct = pnl / start_eq * 100.0
    unreal = eq - state["cash"]
    n_closed = len(state["closed_trades"])
    n_open = len(state["open_positions"])
    wins = sum(1 for t in state["closed_trades"] if t["net_pnl_usd"] > 0)
    wr = (wins / n_closed * 100.0) if n_closed > 0 else 0.0

    now_ms = utc_now_ms()
    next_4h = ((now_ms // BAR_4H_MS) + 1) * BAR_4H_MS
    rem_s = max(0, (next_4h - now_ms) // 1000)
    hh, mm, ss = rem_s // 3600, (rem_s % 3600) // 60, rem_s % 60

    coin_colors = {"BTCUSDT": "#f59e0b", "ETHUSDT": "#818cf8", "SOLUSDT": "#2dd4bf", "BNBUSDT": "#facc15"}
    coin_cards = ""
    quick_rows = ""
    for sym in cfg["symbols"]:
        sn = state["snapshots"].get(sym)
        if not sn:
            continue
        short = sym.replace("USDT", "")
        is_bull = sn["ema_fast"] > sn["ema_slow"]
        pill_cls = "pill-pos" if is_bull else "pill-neg"
        trend_txt = "BULL" if is_bull else "BEAR"
        status_txt = "Đang giữ lệnh" if sym in state["open_positions"] else "Chờ giao cắt"
        status_dot = "dot-live" if sym in state["open_positions"] else "dot-idle"
        cc = coin_colors.get(sym, "#38bdf8")
        # Visual EMA gap bar centered at 50%, full scale ±5%
        gap_clamped = max(-5.0, min(5.0, sn["gap_pct"]))
        bar_w = abs(gap_clamped) / 5.0 * 50.0
        bar_left = 50.0 if gap_clamped >= 0 else (50.0 - bar_w)
        bar_col = "#34d399" if gap_clamped >= 0 else "#f87171"

        quick_rows += (
            f"<button class='qr-row' onclick=\"selectChartCoin('{sym}', false); switchMain('market')\">"
            f"<div class='qr-left'><span class='coin-dot' style='background:{cc}'>{short[0]}</span>"
            f"<div><b>{short}</b><span class='qr-sub'>{trend_txt} · {status_txt}</span></div></div>"
            f"<div class='qr-right'><b data-live-px='{sym}'>${sn['mark_price']:,.2f}</b>"
            f"<span class='pill-xs {pill_cls}'>{sn['gap_pct']:+.2f}%</span></div>"
            f"</button>"
        )

        coin_cards += (
            f"<div class='coin-card' style='cursor:pointer' onclick=\"selectChartCoin('{sym}', true)\">"
            f"<div class='cc-head'>"
            f"<div class='qr-left'><span class='coin-dot lg' style='background:{cc}'>{short[0]}</span>"
            f"<div><div class='cc-sym'>{short}<span>/USDT</span></div>"
            f"<div class='cc-stat'><i class='dot {status_dot}'></i>{status_txt}</div></div></div>"
            f"<div class='cc-px'><b data-live-px='{sym}'>${sn['mark_price']:,.2f}</b>"
            f"<span class='pill {pill_cls}'>{trend_txt} {sn['gap_pct']:+.2f}%</span></div>"
            f"</div>"
            f"<div class='gap-wrap'>"
            f"<div class='gap-track'><span class='gap-mid'></span>"
            f"<span class='gap-fill' style='left:{bar_left:.1f}%;width:{bar_w:.1f}%;background:{bar_col}'></span></div>"
            f"<div class='gap-lbl'><span>EMA20 &lt; EMA50</span><span>Chênh {sn['gap_pct']:+.2f}%</span><span>EMA20 &gt; EMA50</span></div>"
            f"</div>"
            f"<div class='cc-grid'>"
            f"<div><span>EMA 20</span><b>${sn['ema_fast']:,.2f}</b></div>"
            f"<div><span>EMA 50</span><b>${sn['ema_slow']:,.2f}</b></div>"
            f"<div><span>ATR (14)</span><b>{sn['atr_pct']:.2f}%</b></div>"
            f"<div><span>SL / TP dự kiến</span><b>-{sn['sl_est_pct']:.1f}% / +{sn['tp_est_pct']:.1f}%</b></div>"
            f"<div><span>Funding 8h</span><b>{sn['funding_rate_pct']:+.4f}%</b></div>"
            f"<div><span>Spread</span><b>{sn['spread_bps']:.2f} bps</b></div>"
            f"</div></div>"
        )

    pos_cards = ""
    for sym, pos in state["open_positions"].items():
        mp = marks.get(sym, pos["entry_price"])
        upnl = pos["side"] * pos["qty"] * (mp - pos["entry_price"]) - pos["entry_fee"] - pos["funding_paid"]
        lbl = "LONG" if pos["side"] == 1 else "SHORT"
        pill_side = "pill-pos" if pos["side"] == 1 else "pill-neg"
        pnl_c = "pos" if upnl >= 0 else "neg"
        # SL -> TP progress gauge
        span_px = pos["tp_price"] - pos["sl_price"]
        if abs(span_px) > 1e-12:
            pct_now = max(0.0, min(100.0, (mp - pos["sl_price"]) / span_px * 100.0))
            pct_ent = max(0.0, min(100.0, (pos["entry_price"] - pos["sl_price"]) / span_px * 100.0))
        else:
            pct_now, pct_ent = 50.0, 50.0
        pos_cards += (
            f"<div class='mini-card'>"
            f"<div class='mc-top'><div><b>#{pos['trade_id']} {sym.replace('USDT','')}</b> "
            f"<span class='pill {pill_side}'>{lbl}</span></div>"
            f"<b class='{pnl_c}' data-pos-upnl='{sym}'>{upnl:+.2f}$</b></div>"
            f"<div class='gauge-wrap'>"
            f"<div class='gauge-track'>"
            f"<span class='gauge-ent' style='left:{pct_ent:.1f}%'></span>"
            f"<span class='gauge-now' data-pos-gauge='{sym}' style='left:{pct_now:.1f}%'></span>"
            f"</div>"
            f"<div class='gap-lbl'><span class='neg'>SL ${pos['sl_price']:,.2f}</span>"
            f"<span>Vào ${pos['entry_price']:,.2f}</span>"
            f"<span class='pos'>TP ${pos['tp_price']:,.2f}</span></div>"
            f"</div>"
            f"<div class='mc-grid'>"
            f"<div><span>Giá Mark</span><b data-pos-px='{sym}'>${mp:,.2f}</b></div>"
            f"<div><span>Quy mô</span><b>${pos['notional_usd']:,.1f}</b></div>"
            f"<div><span>Phí đã trừ</span><b>-${pos['entry_fee']:.2f}</b></div>"
            f"<div><span>Funding ròng</span><b>{-pos['funding_paid']:+.2f}$</b></div>"
            f"</div></div>"
        )
    if not pos_cards:
        pos_cards = "<div class='empty-box'>Chưa có lệnh nào mở — bot đang chờ giao cắt EMA(20/50) khi đóng nến 4h tiếp theo.</div>"

    hist_rows = ""
    hist_cards = ""
    for rec in reversed(state["closed_trades"][-50:]):
        cls = "pos" if rec["net_pnl_usd"] >= 0 else "neg"
        pill = "pill-pos" if rec["net_pnl_usd"] >= 0 else "pill-neg"
        hist_rows += (
            f"<tr><td>#{rec['trade_id']} {rec['symbol']}</td><td>{rec['side_label']}</td>"
            f"<td>{fmt_local(rec['entry_ms'])}</td><td>{fmt_local(rec['exit_ms'])}</td>"
            f"<td class='r'>${rec['entry_price']:,.2f}</td><td class='r'>${rec['exit_price']:,.2f}</td>"
            f"<td class='r'>${rec['notional_usd']:,.1f}</td><td class='r'>{rec['reason']}</td>"
            f"<td class='r {cls}'>{rec['net_pnl_usd']:+.2f}$ ({rec['r_mult']:+.2f}R)</td></tr>"
        )
        hist_cards += (
            f"<div class='mini-card'>"
            f"<div class='mc-top'><b>#{rec['trade_id']} {rec['symbol'].replace('USDT','')} · {rec['side_label']}</b>"
            f"<span class='pill {pill}'>{rec['net_pnl_usd']:+.2f}$ ({rec['r_mult']:+.2f}R)</span></div>"
            f"<div class='mc-grid'>"
            f"<div><span>Vào → Ra</span><b>${rec['entry_price']:,.2f} → ${rec['exit_price']:,.2f}</b></div>"
            f"<div><span>Lý do</span><b>{rec['reason']}</b></div>"
            f"<div><span>Giờ vào</span><b>{fmt_local(rec['entry_ms'])[5:16]}</b></div>"
            f"<div><span>Giờ ra</span><b>{fmt_local(rec['exit_ms'])[5:16]}</b></div>"
            f"</div></div>"
        )
    if not hist_rows:
        hist_rows = "<tr><td colspan='9' class='empty-cell'>Chưa có lệnh nào đóng.</td></tr>"
        hist_cards = "<div class='empty-box'>Chưa có lệnh nào đóng.</div>"

    svg = build_equity_svg(state["equity_history"], start_eq)
    pnl_pill = "pill-pos" if pnl >= 0 else "pill-neg"
    cur_p = current_period_summary(state, eq, now_ms)
    day_data = aggregate_pnl(state, "day", current_eq=eq, now_ms=now_ms)[:31]
    mon_data = aggregate_pnl(state, "month", current_eq=eq, now_ms=now_ms)
    yr_data = aggregate_pnl(state, "year", current_eq=eq, now_ms=now_ms)
    d_cls = "pos" if cur_p["day"]["mtm_pnl"] >= 0 else "neg"
    m_cls = "pos" if cur_p["month"]["mtm_pnl"] >= 0 else "neg"
    y_cls = "pos" if cur_p["year"]["mtm_pnl"] >= 0 else "neg"
    tot_fund_disp = 0.0 if abs(state["total_funding_usd"]) < 1e-9 else -state["total_funding_usd"]
    net_cost_disp = -state["total_fees_usd"] + tot_fund_disp
    src_label = state.get("data_source", "Binance Futures")
    in_ci = os.environ.get("GITHUB_ACTIONS") == "true"
    refresh_sec = 60 if in_ci else int(cfg["poll_seconds"])
    update_note = (
        "Tự động ~10 phút/lần qua GitHub Actions"
        if in_ci else f"Cập nhật mỗi {int(cfg['poll_seconds'])} giây"
    )
    badge_html = f"<span class='nav-badge'>{n_open}</span>" if n_open > 0 else ""
    open_pos_js = json.dumps({
        s: {
            "side": p["side"],
            "qty": p["qty"],
            "entry": p["entry_price"],
            "entry_fee": p["entry_fee"],
            "funding_paid": p["funding_paid"],
            "sl": p["sl_price"],
            "tp": p["tp_price"],
        }
        for s, p in state["open_positions"].items()
    })
    bot_meta_js = json.dumps({
        "last_poll_ms": state["last_poll_ms"],
        "cash": state["cash"],
        "start_equity": state["start_equity"],
        "symbols": cfg["symbols"],
        "day_open": cur_p["day"]["open_eq"],
        "month_open": cur_p["month"]["open_eq"],
        "year_open": cur_p["year"]["open_eq"],
    })

    doc = f"""<!doctype html>
<html lang="vi">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="apple-mobile-web-app-capable" content="yes">
<meta name="mobile-web-app-capable" content="yes">
<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">
<meta name="apple-mobile-web-app-title" content="EMA Bot">
<meta name="theme-color" content="#0b1120">
<link rel="manifest" href="manifest.json">
<link rel="apple-touch-icon" sizes="180x180" href="icons/icon-180.png">
<link rel="icon" type="image/png" sizes="192x192" href="icons/icon-192.png">
<title>EMA 4h Paper Bot</title>
<style>
  :root {{
    --bg: #0b1120;
    --card: #131c31;
    --card-2: #19243d;
    --line: rgba(148,163,184,0.16);
    --txt: #f1f5f9;
    --muted: #94a3b8;
    --pos: #34d399;
    --neg: #f87171;
    --acc: #38bdf8;
    --nav-h: 64px;
  }}
  * {{ box-sizing: border-box; -webkit-tap-highlight-color: transparent; }}
  html, body {{ margin:0; padding:0; background:var(--bg); color:var(--txt);
    font-family:-apple-system, BlinkMacSystemFont, "SF Pro Text", "Segoe UI", Roboto, sans-serif;
    min-height:100vh; overscroll-behavior-y:contain; }}
  body {{ padding-bottom:calc(var(--nav-h) + max(14px, env(safe-area-inset-bottom)) + 16px); }}

  .topbar {{
    position:sticky; top:0; z-index:40;
    display:flex; align-items:center; justify-content:space-between; gap:10px;
    padding:max(12px, env(safe-area-inset-top)) 16px 12px;
    background:rgba(11,17,32,0.86); backdrop-filter:blur(18px); -webkit-backdrop-filter:blur(18px);
    border-bottom:1px solid var(--line);
  }}
  .brand {{ display:flex; align-items:center; gap:10px; min-width:0; }}
  .brand img {{ width:34px; height:34px; border-radius:9px; flex-shrink:0; }}
  .brand-title {{ font-size:16px; font-weight:700; display:flex; align-items:center; gap:6px; }}
  .brand-sub {{ font-size:11px; color:var(--muted); margin-top:1px; }}
  .paper-tag {{ font-size:10px; font-weight:700; color:var(--acc); background:rgba(56,189,248,0.14);
    border:1px solid rgba(56,189,248,0.3); padding:2px 6px; border-radius:999px; letter-spacing:0.3px; }}
  .refresh-btn {{ background:var(--card-2); color:var(--txt); border:1px solid var(--line);
    border-radius:10px; padding:7px 11px; font-size:12px; font-weight:600; cursor:pointer;
    display:flex; align-items:center; gap:5px; flex-shrink:0; }}
  .refresh-btn:active {{ transform:scale(0.96); }}
  .refresh-btn.loading svg {{ animation:spin .7s linear infinite; }}
  @keyframes spin {{ from {{ transform:rotate(0deg); }} to {{ transform:rotate(360deg); }} }}
  .live-dot {{ display:inline-block; width:6px; height:6px; border-radius:50%; background:var(--pos); margin-right:5px; vertical-align:middle; box-shadow:0 0 6px var(--pos); }}

  .wrap {{ max-width:960px; margin:0 auto; padding:14px 14px 0; }}
  .main-pane {{ display:none; }}
  .main-pane.active {{ display:block; animation:fade .16s ease; }}
  @keyframes fade {{ from {{ opacity:.4; transform:translateY(4px); }} to {{ opacity:1; transform:none; }} }}

  .hero {{
    background:radial-gradient(120% 100% at 95% 0%, rgba(52,211,153,0.16), transparent 55%),
               radial-gradient(120% 100% at 0% 100%, rgba(56,189,248,0.12), transparent 50%),
               var(--card);
    border:1px solid var(--line); border-radius:20px; padding:18px; margin-bottom:12px;
  }}
  .hero-top {{ display:flex; justify-content:space-between; align-items:center; gap:8px; }}
  .hero-lbl {{ font-size:12px; color:var(--muted); }}
  .countdown {{ font-size:11px; font-weight:600; color:var(--acc); background:rgba(56,189,248,0.12);
    padding:4px 9px; border-radius:999px; font-variant-numeric:tabular-nums; }}
  .hero-eq {{ font-size:36px; font-weight:800; letter-spacing:-0.8px; margin:8px 0 10px; font-variant-numeric:tabular-nums; }}
  .hero-sub {{ display:flex; flex-wrap:wrap; align-items:center; gap:8px; font-size:12px; color:var(--muted); }}

  .pill {{ display:inline-block; padding:3px 9px; border-radius:999px; font-size:12px; font-weight:700; font-variant-numeric:tabular-nums; }}
  .pill-xs {{ display:inline-block; padding:2px 7px; border-radius:999px; font-size:11px; font-weight:700; font-variant-numeric:tabular-nums; }}
  .pill-pos {{ background:rgba(52,211,153,0.16); color:var(--pos); }}
  .pill-neg {{ background:rgba(248,113,113,0.16); color:var(--neg); }}
  .pos {{ color:var(--pos); }}
  .neg {{ color:var(--neg); }}

  .period-strip {{ display:grid; grid-template-columns:repeat(3,1fr); gap:8px; margin-bottom:12px; }}
  .p-box {{ background:var(--card); border:1px solid var(--line); border-radius:14px; padding:11px 10px; text-align:center; }}
  .p-box span {{ display:block; font-size:11px; color:var(--muted); margin-bottom:4px; }}
  .p-box b {{ display:block; font-size:14px; font-variant-numeric:tabular-nums; }}
  .p-box small {{ display:block; font-size:11px; margin-top:2px; font-variant-numeric:tabular-nums; }}

  .panel {{ background:var(--card); border:1px solid var(--line); border-radius:16px; padding:14px; margin-bottom:12px; }}
  .panel h2 {{ font-size:13px; font-weight:700; color:var(--muted); text-transform:uppercase;
    letter-spacing:0.5px; margin:0 0 10px; display:flex; justify-content:space-between; align-items:center; }}

  .stats-grid {{ display:grid; grid-template-columns:repeat(2,1fr); gap:8px; margin-bottom:12px; }}
  @media (min-width:680px) {{ .stats-grid {{ grid-template-columns:repeat(4,1fr); }} }}
  .stat {{ background:var(--card); border:1px solid var(--line); border-radius:14px; padding:12px 13px; }}
  .stat span {{ display:block; font-size:11px; color:var(--muted); margin-bottom:4px; }}
  .stat b {{ font-size:16px; font-variant-numeric:tabular-nums; }}

  .qr-row {{ width:100%; background:transparent; border:0; border-bottom:1px solid var(--line); color:var(--txt);
    display:flex; justify-content:space-between; align-items:center; padding:11px 2px; cursor:pointer; text-align:left; }}
  .qr-row:last-child {{ border-bottom:0; padding-bottom:2px; }}
  .qr-left {{ display:flex; align-items:center; gap:10px; }}
  .coin-dot {{ width:32px; height:32px; border-radius:50%; color:#0b1120; font-weight:800; font-size:14px;
    display:flex; align-items:center; justify-content:center; flex-shrink:0; }}
  .coin-dot.lg {{ width:38px; height:38px; font-size:16px; }}
  .qr-sub {{ display:block; font-size:11px; color:var(--muted); margin-top:2px; }}
  .qr-right {{ text-align:right; display:flex; flex-direction:column; align-items:flex-end; gap:3px; font-variant-numeric:tabular-nums; }}

  .coin-list {{ display:grid; grid-template-columns:1fr; gap:10px; }}
  @media (min-width:720px) {{ .coin-list {{ grid-template-columns:repeat(2,1fr); }} }}
  .coin-card {{ background:var(--card); border:1px solid var(--line); border-radius:16px; padding:14px; }}
  .cc-head {{ display:flex; justify-content:space-between; align-items:center; gap:10px; margin-bottom:12px; }}
  .cc-sym {{ font-size:16px; font-weight:800; }}
  .cc-sym span {{ font-size:12px; font-weight:500; color:var(--muted); }}
  .cc-stat {{ font-size:11px; color:var(--muted); display:flex; align-items:center; gap:5px; margin-top:2px; }}
  .dot {{ width:7px; height:7px; border-radius:50%; display:inline-block; }}
  .dot-live {{ background:var(--pos); box-shadow:0 0 8px var(--pos); }}
  .dot-idle {{ background:#64748b; }}
  .cc-px {{ text-align:right; display:flex; flex-direction:column; align-items:flex-end; gap:4px; }}
  .cc-px b {{ font-size:17px; font-variant-numeric:tabular-nums; }}

  .gap-wrap {{ margin-bottom:12px; }}
  .gap-track, .gauge-track {{ position:relative; height:6px; background:#0f172a; border-radius:999px; overflow:hidden; }}
  .gap-mid {{ position:absolute; left:50%; top:0; bottom:0; width:1.5px; background:#475569; z-index:2; }}
  .gap-fill {{ position:absolute; top:0; bottom:0; border-radius:999px; }}
  .gauge-ent {{ position:absolute; top:0; bottom:0; width:2px; background:#94a3b8; }}
  .gauge-now {{ position:absolute; top:-2px; width:10px; height:10px; border-radius:50%; background:var(--acc); transform:translateX(-50%); box-shadow:0 0 6px var(--acc); }}
  .gap-lbl {{ display:flex; justify-content:space-between; font-size:10px; color:var(--muted); margin-top:5px; font-variant-numeric:tabular-nums; }}

  .cc-grid, .mc-grid {{ display:grid; grid-template-columns:repeat(2,1fr); gap:8px; }}
  .cc-grid div, .mc-grid div {{ background:var(--card-2); border-radius:10px; padding:8px 10px; }}
  .cc-grid span, .mc-grid span {{ display:block; font-size:10px; color:var(--muted); margin-bottom:2px; }}
  .cc-grid b, .mc-grid b {{ font-size:12.5px; font-variant-numeric:tabular-nums; }}

  .seg {{ display:grid; grid-template-columns:repeat(3,1fr); background:#0f172a; padding:4px; border-radius:12px; border:1px solid var(--line); margin-bottom:12px; gap:4px; }}
  .seg button {{ border:0; background:transparent; color:var(--muted); font-size:13px; font-weight:700; padding:8px; border-radius:8px; cursor:pointer; }}
  .seg button.active {{ background:var(--card-2); color:var(--txt); box-shadow:0 1px 4px rgba(0,0,0,0.3); }}
  .pnl-pane {{ display:none; }}
  .pnl-pane.active {{ display:block; }}

  .mini-card {{ background:var(--card-2); border:1px solid var(--line); border-radius:14px; padding:12px; margin-bottom:10px; }}
  .mini-card:last-child {{ margin-bottom:0; }}
  .mc-top {{ display:flex; justify-content:space-between; align-items:center; gap:8px; margin-bottom:10px; font-size:14px; }}
  .gauge-wrap {{ margin-bottom:10px; }}

  .tbl-wrap {{ overflow-x:auto; }}
  table {{ width:100%; border-collapse:collapse; font-size:13px; }}
  th, td {{ padding:9px 10px; border-bottom:1px solid var(--line); text-align:left; white-space:nowrap; font-variant-numeric:tabular-nums; }}
  th {{ color:var(--muted); font-size:11px; font-weight:600; }}
  .r {{ text-align:right; }}
  .empty-cell {{ text-align:center; color:var(--muted); padding:18px; }}
  .empty-box {{ text-align:center; color:var(--muted); padding:20px 12px; font-size:13px; line-height:1.5; }}

  .desktop-only {{ display:none; }}
  .mobile-only {{ display:block; }}
  @media (min-width:720px) {{
    .desktop-only {{ display:block; }}
    .mobile-only {{ display:none; }}
  }}

  .chart-panel {{ background:var(--card); border:1px solid var(--line); border-radius:16px; padding:12px; margin-bottom:12px; }}
  .chip-row {{ display:flex; gap:6px; overflow-x:auto; padding-bottom:2px; margin-bottom:8px; scrollbar-width:none; }}
  .chip-row::-webkit-scrollbar {{ display:none; }}
  .c-chip {{ flex-shrink:0; border:1px solid var(--line); background:#0f172a; color:var(--muted); border-radius:999px;
    padding:6px 12px; font-size:12px; font-weight:700; cursor:pointer; }}
  .c-chip.active {{ background:rgba(56,189,248,0.18); border-color:var(--acc); color:#e0f2fe; }}
  .ind-chip {{ flex-shrink:0; border:1px solid var(--line); background:transparent; color:var(--muted); border-radius:8px;
    padding:4px 9px; font-size:11px; font-weight:600; cursor:pointer; }}
  .ind-chip.on-ema {{ background:rgba(52,211,153,0.14); border-color:rgba(52,211,153,0.45); color:#6ee7b7; }}
  .ind-chip.on-vol {{ background:rgba(148,163,184,0.16); border-color:rgba(148,163,184,0.4); color:#e2e8f0; }}
  .ind-chip.on-rsi {{ background:rgba(167,139,250,0.16); border-color:rgba(167,139,250,0.45); color:#c4b5fd; }}
  .ind-chip.on-sig {{ background:rgba(251,191,36,0.15); border-color:rgba(251,191,36,0.45); color:#fde68a; }}
  .chart-legend {{ display:flex; flex-wrap:wrap; gap:6px 10px; font-size:11px; color:var(--muted);
    margin-bottom:6px; min-height:30px; align-items:center; font-variant-numeric:tabular-nums; }}
  .chart-legend b {{ color:var(--txt); font-weight:600; }}
  .chart-box {{ width:100%; height:300px; position:relative; border-radius:10px; overflow:hidden; background:#0f172a; }}
  .rsi-box {{ width:100%; height:105px; margin-top:8px; border-radius:10px; overflow:hidden; background:#0f172a; }}
  @media (min-width:720px) {{ .chart-box {{ height:380px; }} .rsi-box {{ height:120px; }} }}
  .chart-foot {{ display:flex; justify-content:space-between; align-items:center; font-size:10.5px; color:#64748b; margin-top:6px; }}
  .reset-btn {{ background:#0f172a; color:var(--muted); border:1px solid var(--line); border-radius:7px; padding:3px 8px; font-size:10.5px; cursor:pointer; }}

  .install-tip {{ display:none; background:rgba(56,189,248,0.1); border:1px solid rgba(56,189,248,0.28);
    border-radius:14px; padding:11px 13px; margin-bottom:12px; font-size:12px; line-height:1.45; color:#e0f2fe;
    align-items:center; justify-content:space-between; gap:10px; }}
  .install-tip button {{ background:transparent; border:0; color:#7dd3fc; font-size:18px; cursor:pointer; padding:2px 6px; }}

  .meta-foot {{ text-align:center; font-size:11px; color:#64748b; padding:6px 10px 14px; line-height:1.5; }}

  .bottom-nav {{
    position:fixed; left:0; right:0; bottom:0; z-index:50;
    display:grid; grid-template-columns:repeat(4,1fr);
    background:rgba(15,23,42,0.88); backdrop-filter:blur(22px); -webkit-backdrop-filter:blur(22px);
    border-top:1px solid var(--line);
    padding:6px 6px max(8px, env(safe-area-inset-bottom));
  }}
  .nav-btn {{ position:relative; background:transparent; border:0; color:#64748b; font-size:10.5px; font-weight:600;
    display:flex; flex-direction:column; align-items:center; gap:3px; padding:5px 2px; cursor:pointer; }}
  .nav-btn svg {{ width:22px; height:22px; stroke:currentColor; fill:none; stroke-width:1.9; stroke-linecap:round; stroke-linejoin:round; }}
  .nav-btn.active {{ color:var(--acc); }}
  .nav-badge {{ position:absolute; top:2px; right:26%; background:var(--pos); color:#0b1120;
    font-size:9px; font-weight:800; padding:1px 5px; border-radius:999px; }}
</style>
</head>
<body>

<header class="topbar">
  <div class="brand">
    <img src="icons/icon-180.png" alt="EMA Bot">
    <div>
      <div class="brand-title">EMA 4h Bot <span class="paper-tag">PAPER</span></div>
      <div class="brand-sub" id="topSub">{fmt_local(state['last_poll_ms'])[5:16]} · {html.escape(src_label)}</div>
    </div>
  </div>
  <button class="refresh-btn" id="refreshBtn" onclick="manualRefresh()" aria-label="Làm mới giá live">
    <svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M21 12a9 9 0 1 1-2.64-6.36"/><polyline points="21 3 21 9 15 9"/></svg>
    <span id="refreshLbl">Giá live</span>
  </button>
</header>

<main class="wrap">
  <div id="installTip" class="install-tip">
    <span>📱 Cài như app iPhone: bấm <b>Chia sẻ</b> → <b>Thêm vào Màn hình chính</b> để mở toàn màn hình.</span>
    <button onclick="dismissTip()" aria-label="Đóng">×</button>
  </div>

  <!-- TAB 1: TỔNG QUAN -->
  <section id="main-overview" class="main-pane active">
    <div class="hero">
      <div class="hero-top">
        <span class="hero-lbl">Tổng tài sản giả lập (Ví chung)</span>
        <span class="countdown" id="cd4h">4h: {hh:02d}:{mm:02d}:{ss:02d}</span>
      </div>
      <div class="hero-eq" id="heroEq">${eq:,.2f}</div>
      <div class="hero-sub">
        <span class="pill {pnl_pill}" id="heroPnlPill">{pnl:+,.2f}$ ({pnl_pct:+.2f}%)</span>
        <span>Gốc ${start_eq:,.0f} · Rủi ro {cfg['risk_pct']*100:.1f}%/lệnh</span>
      </div>
    </div>

    <div class="period-strip">
      <div class="p-box"><span>Hôm nay</span><b class="{d_cls}" id="pDayUsd">{cur_p['day']['mtm_pnl']:+,.2f}$</b><small class="{d_cls}" id="pDayPct">{cur_p['day']['mtm_pct']:+.2f}%</small></div>
      <div class="p-box"><span>Tháng này</span><b class="{m_cls}" id="pMonUsd">{cur_p['month']['mtm_pnl']:+,.2f}$</b><small class="{m_cls}" id="pMonPct">{cur_p['month']['mtm_pct']:+.2f}%</small></div>
      <div class="p-box"><span>Năm nay</span><b class="{y_cls}" id="pYrUsd">{cur_p['year']['mtm_pnl']:+,.2f}$</b><small class="{y_cls}" id="pYrPct">{cur_p['year']['mtm_pct']:+.2f}%</small></div>
    </div>

    <div class="panel">
      <h2><span>Đường cong vốn</span><span style="font-weight:500;text-transform:none">Max DD {state['max_dd_pct']:.2f}%</span></h2>
      {svg}
    </div>

    <div class="stats-grid">
      <div class="stat"><span>Tiền mặt</span><b>${state['cash']:,.2f}</b></div>
      <div class="stat"><span>PnL tạm mở</span><b id="statUnreal">{unreal:+,.2f}$</b></div>
      <div class="stat"><span>Lệnh đóng / WR</span><b>{n_closed} ({wr:.0f}%)</b></div>
      <div class="stat"><span>Phí + Funding</span><b>{net_cost_disp:+.2f}$</b></div>
    </div>

    <div class="panel">
      <h2><span>4 đồng coin theo dõi</span><span style="font-weight:500;text-transform:none">Bấm xem chi tiết ›</span></h2>
      {quick_rows}
    </div>

    <div class="meta-foot">
      100% giả lập — không API key, không đặt lệnh tiền thật.<br>
      EMA({cfg['ema_fast']}/{cfg['ema_slow']}) · ATR({cfg['atr_period']}) {cfg['atr_tp_mult']}×TP / {cfg['atr_sl_mult']}×SL · Phí Taker {cfg['fee_side']*200:.2f}%/vòng · {update_note}.
    </div>
  </section>

  <!-- TAB 2: THỊ TRƯỜNG -->
  <section id="main-market" class="main-pane">
    <div class="chart-panel">
      <div class="chip-row" id="coinChips">
        <button class="c-chip active" data-sym="BTCUSDT" onclick="selectChartCoin('BTCUSDT', false)">BTC</button>
        <button class="c-chip" data-sym="ETHUSDT" onclick="selectChartCoin('ETHUSDT', false)">ETH</button>
        <button class="c-chip" data-sym="SOLUSDT" onclick="selectChartCoin('SOLUSDT', false)">SOL</button>
        <button class="c-chip" data-sym="BNBUSDT" onclick="selectChartCoin('BNBUSDT', false)">BNB</button>
      </div>
      <div class="seg" style="margin-bottom:8px">
        <button class="tf-btn active" data-tf="4h" onclick="selectChartTf('4h')">4h (5,5 tháng)</button>
        <button class="tf-btn" data-tf="1D" onclick="selectChartTf('1D')">1 Ngày (2 năm)</button>
        <button class="tf-btn" data-tf="1M" onclick="selectChartTf('1M')">1 Tháng (Tối đa)</button>
      </div>
      <div class="chip-row" style="margin-bottom:6px">
        <button class="ind-chip on-ema" id="tog-ema" onclick="toggleInd('ema')">EMA 20/50</button>
        <button class="ind-chip on-vol" id="tog-vol" onclick="toggleInd('vol')">Volume</button>
        <button class="ind-chip on-rsi" id="tog-rsi" onclick="toggleInd('rsi')">RSI(14)</button>
        <button class="ind-chip on-sig" id="tog-sig" onclick="toggleInd('sig')">Dấu giao cắt</button>
      </div>
      <div class="chart-legend" id="chartLegend">Đang tải biểu đồ nến...</div>
      <div class="chart-box" id="mainChart"></div>
      <div class="rsi-box" id="rsiChart"></div>
      <div class="chart-foot">
        <span id="chartMeta">Vuốt ngang xem lịch sử · Chụm 2 ngón phóng to · Giữ xem giá</span>
        <button class="reset-btn" onclick="resetChartZoom()">⟲ Mặc định</button>
      </div>
    </div>

    <div class="coin-list">{coin_cards}</div>
    <div class="meta-foot">Bấm vào từng thẻ coin ở trên để đổi biểu đồ · Nến 4h UTC đóng lúc 03:00, 07:00, 11:00, 15:00, 19:00, 23:00 (giờ VN GMT+7).</div>
  </section>

  <!-- TAB 3: LÃI / LỖ -->
  <section id="main-pnl" class="main-pane">
    <div class="panel">
      <h2>Lãi / Lỗ theo kỳ (GMT+7)</h2>
      <div class="seg">
        <button class="active" onclick="showPnl('day', this)">Ngày</button>
        <button onclick="showPnl('month', this)">Tháng</button>
        <button onclick="showPnl('year', this)">Năm</button>
      </div>
      <div id="pnl-day" class="pnl-pane active">
        <div class="mobile-only">{build_pnl_cards_html(day_data)}</div>
        <div class="desktop-only tbl-wrap"><table>
          <thead><tr><th>Ngày</th><th class='r'>Đầu kỳ</th><th class='r'>Cuối kỳ</th><th class='r'>MTM ($ / %)</th><th class='r'>Lãi chốt</th><th class='r'>Lệnh / WR</th><th class='r'>Phí chốt</th><th class='r'>Funding</th></tr></thead>
          <tbody>{build_pnl_rows_html(day_data)}</tbody>
        </table></div>
      </div>
      <div id="pnl-month" class="pnl-pane">
        <div class="mobile-only">{build_pnl_cards_html(mon_data)}</div>
        <div class="desktop-only tbl-wrap"><table>
          <thead><tr><th>Tháng</th><th class='r'>Đầu kỳ</th><th class='r'>Cuối kỳ</th><th class='r'>MTM ($ / %)</th><th class='r'>Lãi chốt</th><th class='r'>Lệnh / WR</th><th class='r'>Phí chốt</th><th class='r'>Funding</th></tr></thead>
          <tbody>{build_pnl_rows_html(mon_data)}</tbody>
        </table></div>
      </div>
      <div id="pnl-year" class="pnl-pane">
        <div class="mobile-only">{build_pnl_cards_html(yr_data)}</div>
        <div class="desktop-only tbl-wrap"><table>
          <thead><tr><th>Năm</th><th class='r'>Đầu kỳ</th><th class='r'>Cuối kỳ</th><th class='r'>MTM ($ / %)</th><th class='r'>Lãi chốt</th><th class='r'>Lệnh / WR</th><th class='r'>Phí chốt</th><th class='r'>Funding</th></tr></thead>
          <tbody>{build_pnl_rows_html(yr_data)}</tbody>
        </table></div>
      </div>
    </div>
  </section>

  <!-- TAB 4: LỆNH -->
  <section id="main-trades" class="main-pane">
    <div class="panel">
      <h2>Lệnh đang mở ({n_open})</h2>
      {pos_cards}
    </div>
    <div class="panel">
      <h2>Lịch sử đã đóng ({n_closed})</h2>
      <div class="mobile-only">{hist_cards}</div>
      <div class="desktop-only tbl-wrap"><table>
        <thead><tr><th>ID / Coin</th><th>Chiều</th><th>Giờ vào</th><th>Giờ ra</th><th class='r'>Giá vào</th><th class='r'>Giá ra</th><th class='r'>Quy mô</th><th class='r'>Lý do</th><th class='r'>PnL ròng</th></tr></thead>
        <tbody>{hist_rows}</tbody>
      </table></div>
    </div>
  </section>
</main>

<nav class="bottom-nav" aria-label="Điều hướng">
  <button class="nav-btn active" data-tab="overview" onclick="switchMain('overview')">
    <svg viewBox="0 0 24 24"><path d="M3 10.5 12 3l9 7.5"/><path d="M5 9.5V20h14V9.5"/></svg>
    <span>Tổng quan</span>
  </button>
  <button class="nav-btn" data-tab="market" onclick="switchMain('market')">
    <svg viewBox="0 0 24 24"><polyline points="3 17 9 11 13 15 21 7"/><polyline points="15 7 21 7 21 13"/></svg>
    <span>Thị trường</span>
  </button>
  <button class="nav-btn" data-tab="pnl" onclick="switchMain('pnl')">
    <svg viewBox="0 0 24 24"><rect x="3" y="12" width="4" height="8" rx="1"/><rect x="10" y="7" width="4" height="13" rx="1"/><rect x="17" y="4" width="4" height="16" rx="1"/></svg>
    <span>Lãi / Lỗ</span>
  </button>
  <button class="nav-btn" data-tab="trades" onclick="switchMain('trades')">
    {badge_html}
    <svg viewBox="0 0 24 24"><path d="M9 5H7a2 2 0 0 0-2 2v12a2 2 0 0 0 2 2h10a2 2 0 0 0 2-2V7a2 2 0 0 0-2-2h-2"/><rect x="9" y="3" width="6" height="4" rx="1"/><path d="M9 12h6M9 16h4"/></svg>
    <span>Lệnh</span>
  </button>
</nav>

<script src="assets/lightweight-charts.standalone.production.js"></script>
<script>
const PAGE_LOADED_AT = Date.now();
const REFRESH_MS = {refresh_sec * 1000};
const OPEN_POS = {open_pos_js};
const BOT_META = {bot_meta_js};
const livePrices = {{}};
let liveBusy = false;

let chartState = {{
  sym: 'BTCUSDT',
  tf: '4h',
  ema: true,
  vol: true,
  rsi: true,
  sig: true,
}};
const chartCache = {{}};
let mainChart = null, rsiChart = null;
let candleSeries = null, volSeries = null, ema20Series = null, ema50Series = null, rsiSeries = null;
let activePriceLines = [];
let lastBarLookup = {{}};
let syncingRange = false;

function switchMain(name) {{
  document.querySelectorAll('.main-pane').forEach(p => p.classList.remove('active'));
  document.querySelectorAll('.nav-btn').forEach(b => b.classList.toggle('active', b.dataset.tab === name));
  const target = document.getElementById('main-' + name);
  if (target) target.classList.add('active');
  try {{ localStorage.setItem('ema_main_tab', name); }} catch (e) {{}}
  window.scrollTo({{ top: 0, behavior: 'auto' }});
  if (name === 'market') {{
    setTimeout(() => {{ ensureChartsLoaded(); }}, 40);
  }}
}}

function calcEMA(bars, period) {{
  const out = [];
  if (bars.length < period) return out;
  const k = 2 / (period + 1);
  let sum = 0;
  for (let i = 0; i < period; i++) sum += bars[i][4];
  let val = sum / period;
  out.push({{ t: bars[period - 1][0], v: val }});
  for (let i = period; i < bars.length; i++) {{
    val = bars[i][4] * k + val * (1 - k);
    out.push({{ t: bars[i][0], v: val }});
  }}
  return out;
}}

function calcRSI(bars, period) {{
  const out = [];
  if (bars.length <= period) return out;
  let ag = 0, al = 0;
  for (let i = 1; i <= period; i++) {{
    const d = bars[i][4] - bars[i - 1][4];
    if (d > 0) ag += d; else al -= d;
  }}
  ag /= period; al /= period;
  const pushRsi = (idx) => {{
    const rsi = al === 0 ? 100 : 100 - 100 / (1 + ag / al);
    out.push({{ t: bars[idx][0], v: rsi }});
  }};
  pushRsi(period);
  for (let i = period + 1; i < bars.length; i++) {{
    const d = bars[i][4] - bars[i - 1][4];
    ag = (ag * (period - 1) + (d > 0 ? d : 0)) / period;
    al = (al * (period - 1) + (d < 0 ? -d : 0)) / period;
    pushRsi(i);
  }}
  return out;
}}

function fmtTimeKey(tsSec, tf) {{
  if (tf === '4h') return tsSec;
  const d = new Date(tsSec * 1000);
  const y = d.getUTCFullYear();
  const m = String(d.getUTCMonth() + 1).padStart(2, '0');
  const day = String(d.getUTCDate()).padStart(2, '0');
  return y + '-' + m + '-' + day;
}}

function fmtVNLabel(tsSec, tf) {{
  const d = new Date((tsSec + 7 * 3600) * 1000);
  const dd = String(d.getUTCDate()).padStart(2, '0');
  const mm = String(d.getUTCMonth() + 1).padStart(2, '0');
  const yy = d.getUTCFullYear();
  if (tf === '1M') return mm + '/' + yy;
  if (tf === '1D') return dd + '/' + mm + '/' + String(yy).slice(2);
  const hh = String(d.getUTCHours()).padStart(2, '0');
  return dd + '/' + mm + ' ' + hh + ':00';
}}

function fmtPx(p, sym) {{
  const dec = sym === 'BTCUSDT' ? 1 : (sym === 'SOLUSDT' ? 3 : 2);
  return Number(p).toLocaleString('en-US', {{ minimumFractionDigits: dec, maximumFractionDigits: dec }});
}}

function updateLegend(info) {{
  const el = document.getElementById('chartLegend');
  if (!el || !info) return;
  const chg = info.o ? ((info.c - info.o) / info.o * 100) : 0;
  const cls = chg >= 0 ? 'pos' : 'neg';
  const parts = [
    '<span>' + info.label + '</span>',
    '<span>O <b>' + fmtPx(info.o, chartState.sym) + '</b></span>',
    '<span>H <b>' + fmtPx(info.h, chartState.sym) + '</b></span>',
    '<span>L <b>' + fmtPx(info.l, chartState.sym) + '</b></span>',
    '<span>C <b class="' + cls + '">' + fmtPx(info.c, chartState.sym) + ' (' + (chg >= 0 ? '+' : '') + chg.toFixed(2) + '%)</b></span>',
  ];
  if (chartState.ema && info.e20 != null) parts.push('<span style="color:#34d399">EMA20 <b>' + fmtPx(info.e20, chartState.sym) + '</b></span>');
  if (chartState.ema && info.e50 != null) parts.push('<span style="color:#38bdf8">EMA50 <b>' + fmtPx(info.e50, chartState.sym) + '</b></span>');
  if (chartState.rsi && info.rsi != null) parts.push('<span style="color:#c4b5fd">RSI <b>' + info.rsi.toFixed(1) + '</b></span>');
  el.innerHTML = parts.join('');
}}

function initChartObjects() {{
  if (mainChart || !window.LightweightCharts) return;
  const mainEl = document.getElementById('mainChart');
  const rsiEl = document.getElementById('rsiChart');
  const baseOpts = {{
    layout: {{ background: {{ color: '#0f172a' }}, textColor: '#94a3b8', fontSize: 11 }},
    grid: {{
      vertLines: {{ color: 'rgba(148,163,184,0.08)' }},
      horzLines: {{ color: 'rgba(148,163,184,0.08)' }},
    }},
    crosshair: {{ mode: 0 }},
    rightPriceScale: {{ borderColor: 'rgba(148,163,184,0.16)' }},
    timeScale: {{ borderColor: 'rgba(148,163,184,0.16)', rightOffset: 4 }},
    handleScroll: {{ mouseWheel: true, pressedMouseMove: true, horzTouchDrag: true, vertTouchDrag: false }},
    handleScale: {{ axisPressedMouseMove: true, mouseWheel: true, pinch: true }},
  }};

  mainChart = LightweightCharts.createChart(mainEl, {{
    ...baseOpts,
    width: mainEl.clientWidth || 340,
    height: mainEl.clientHeight || 300,
    localization: {{
      timeFormatter: (t) => typeof t === 'number' ? fmtVNLabel(t, '4h') : (t.year ? (String(t.day).padStart(2,'0')+'/'+String(t.month).padStart(2,'0')+'/'+t.year) : String(t)),
    }},
    timeScale: {{
      ...baseOpts.timeScale,
      timeVisible: true,
      secondsVisible: false,
      tickMarkFormatter: (t) => typeof t === 'number' ? fmtVNLabel(t, chartState.tf) : (t.year ? (chartState.tf === '1M' ? (String(t.month).padStart(2,'0')+'/'+String(t.year).slice(2)) : (String(t.day).padStart(2,'0')+'/'+String(t.month).padStart(2,'0'))) : ''),
    }},
  }});

  candleSeries = mainChart.addCandlestickSeries({{
    upColor: '#34d399', downColor: '#f87171', borderVisible: false,
    wickUpColor: '#34d399', wickDownColor: '#f87171',
  }});
  volSeries = mainChart.addHistogramSeries({{
    priceFormat: {{ type: 'volume' }},
    priceScaleId: '',
  }});
  volSeries.priceScale().applyOptions({{ scaleMargins: {{ top: 0.80, bottom: 0 }} }});
  ema20Series = mainChart.addLineSeries({{ color: '#34d399', lineWidth: 1.8, priceLineVisible: false, lastValueVisible: false }});
  ema50Series = mainChart.addLineSeries({{ color: '#38bdf8', lineWidth: 1.8, priceLineVisible: false, lastValueVisible: false }});

  rsiChart = LightweightCharts.createChart(rsiEl, {{
    ...baseOpts,
    width: rsiEl.clientWidth || 340,
    height: rsiEl.clientHeight || 105,
    timeScale: {{ ...baseOpts.timeScale, visible: true, timeVisible: true, secondsVisible: false,
      tickMarkFormatter: (t) => typeof t === 'number' ? fmtVNLabel(t, chartState.tf) : (t.year ? (String(t.day).padStart(2,'0')+'/'+String(t.month).padStart(2,'0')) : ''),
    }},
    rightPriceScale: {{ borderColor: 'rgba(148,163,184,0.16)', scaleMargins: {{ top: 0.1, bottom: 0.1 }} }},
  }});
  rsiSeries = rsiChart.addLineSeries({{ color: '#a78bfa', lineWidth: 1.6, priceLineVisible: false, lastValueVisible: true }});
  rsiSeries.createPriceLine({{ price: 70, color: 'rgba(248,113,113,0.45)', lineWidth: 1, lineStyle: 2, axisLabelVisible: true, title: '' }});
  rsiSeries.createPriceLine({{ price: 30, color: 'rgba(52,211,153,0.45)', lineWidth: 1, lineStyle: 2, axisLabelVisible: true, title: '' }});

  mainChart.timeScale().subscribeVisibleLogicalRangeChange((range) => {{
    if (syncingRange || !range || !rsiChart) return;
    syncingRange = true;
    rsiChart.timeScale().setVisibleLogicalRange(range);
    syncingRange = false;
  }});
  rsiChart.timeScale().subscribeVisibleLogicalRangeChange((range) => {{
    if (syncingRange || !range || !mainChart) return;
    syncingRange = true;
    mainChart.timeScale().setVisibleLogicalRange(range);
    syncingRange = false;
  }});

  mainChart.subscribeCrosshairMove((param) => {{
    if (!param || !param.time) {{
      updateLegend(lastBarLookup.__latest);
      return;
    }}
    const k = typeof param.time === 'object'
      ? (param.time.year + '-' + String(param.time.month).padStart(2,'0') + '-' + String(param.time.day).padStart(2,'0'))
      : String(param.time);
    if (lastBarLookup[k]) updateLegend(lastBarLookup[k]);
  }});

  const onResize = () => {{
    if (!mainChart) return;
    if (mainEl.clientWidth > 0) mainChart.applyOptions({{ width: mainEl.clientWidth }});
    if (rsiEl.clientWidth > 0) rsiChart.applyOptions({{ width: rsiEl.clientWidth }});
  }};
  window.addEventListener('resize', onResize);
}}

async function ensureChartsLoaded() {{
  initChartObjects();
  if (!mainChart) {{
    document.getElementById('chartLegend').textContent = 'Không tải được thư viện biểu đồ.';
    return;
  }}
  const mainEl = document.getElementById('mainChart');
  const rsiEl = document.getElementById('rsiChart');
  if (mainEl.clientWidth > 0) mainChart.applyOptions({{ width: mainEl.clientWidth }});
  if (rsiEl.clientWidth > 0) rsiChart.applyOptions({{ width: rsiEl.clientWidth }});

  const sym = chartState.sym;
  if (!chartCache[sym]) {{
    document.getElementById('chartLegend').textContent = 'Đang tải dữ liệu nến ' + sym.replace('USDT','') + '...';
    try {{
      const resp = await fetch('charts/' + sym + '.json?t=' + Math.floor(Date.now() / 60000));
      if (!resp.ok) throw new Error('HTTP ' + resp.status);
      chartCache[sym] = await resp.json();
    }} catch (e) {{
      document.getElementById('chartLegend').textContent = 'Chưa có dữ liệu nến (' + e.message + ')';
      return;
    }}
  }}
  drawActiveChart();
}}

function drawActiveChart() {{
  const dataObj = chartCache[chartState.sym];
  if (!dataObj || !mainChart) return;
  const tf = chartState.tf;
  const rawBars = (dataObj.bars && dataObj.bars[tf]) || [];
  if (!rawBars.length) {{
    document.getElementById('chartLegend').textContent = 'Chưa có nến ' + tf;
    return;
  }}

  const prec = chartState.sym === 'BTCUSDT' ? 1 : (chartState.sym === 'SOLUSDT' ? 3 : 2);
  candleSeries.applyOptions({{ priceFormat: {{ type: 'price', precision: prec, minMove: Math.pow(10, -prec) }} }});

  const candles = rawBars.map(b => ({{ time: fmtTimeKey(b[0], tf), open: b[1], high: b[2], low: b[3], close: b[4] }}));
  const vols = rawBars.map(b => ({{
    time: fmtTimeKey(b[0], tf),
    value: b[5],
    color: b[4] >= b[1] ? 'rgba(52,211,153,0.28)' : 'rgba(248,113,113,0.28)',
  }}));
  const e20 = calcEMA(rawBars, 20);
  const e50 = calcEMA(rawBars, 50);
  const rsi = calcRSI(rawBars, 14);

  const e20Map = {{}}, e50Map = {{}}, rsiMap = {{}};
  e20.forEach(x => e20Map[x.t] = x.v);
  e50.forEach(x => e50Map[x.t] = x.v);
  rsi.forEach(x => rsiMap[x.t] = x.v);

  lastBarLookup = {{}};
  rawBars.forEach(b => {{
    const tk = String(fmtTimeKey(b[0], tf));
    const rec = {{ label: fmtVNLabel(b[0], tf), o: b[1], h: b[2], l: b[3], c: b[4], e20: e20Map[b[0]] ?? null, e50: e50Map[b[0]] ?? null, rsi: rsiMap[b[0]] ?? null }};
    lastBarLookup[tk] = rec;
    lastBarLookup.__latest = rec;
  }});

  candleSeries.setData(candles);
  volSeries.setData(chartState.vol ? vols : []);
  ema20Series.setData(chartState.ema ? e20.map(x => ({{ time: fmtTimeKey(x.t, tf), value: x.v }})) : []);
  ema50Series.setData(chartState.ema ? e50.map(x => ({{ time: fmtTimeKey(x.t, tf), value: x.v }})) : []);

  const markers = [];
  if (chartState.sig) {{
    for (let i = 1; i < rawBars.length; i++) {{
      const tPrev = rawBars[i - 1][0], tCur = rawBars[i][0];
      if (e20Map[tPrev] == null || e50Map[tPrev] == null || e20Map[tCur] == null || e50Map[tCur] == null) continue;
      if (e20Map[tPrev] <= e50Map[tPrev] && e20Map[tCur] > e50Map[tCur]) {{
        markers.push({{ time: fmtTimeKey(tCur, tf), position: 'belowBar', color: '#34d399', shape: 'arrowUp', text: 'L' }});
      }} else if (e20Map[tPrev] >= e50Map[tPrev] && e20Map[tCur] < e50Map[tCur]) {{
        markers.push({{ time: fmtTimeKey(tCur, tf), position: 'aboveBar', color: '#f87171', shape: 'arrowDown', text: 'S' }});
      }}
    }}
  }}
  candleSeries.setMarkers(markers);

  activePriceLines.forEach(pl => candleSeries.removePriceLine(pl));
  activePriceLines = [];
  const pos = OPEN_POS[chartState.sym];
  if (pos && tf === '4h') {{
    activePriceLines.push(candleSeries.createPriceLine({{ price: pos.entry, color: '#94a3b8', lineWidth: 1, lineStyle: 2, axisLabelVisible: true, title: pos.side === 1 ? 'LONG' : 'SHORT' }}));
    activePriceLines.push(candleSeries.createPriceLine({{ price: pos.sl, color: '#f87171', lineWidth: 1.5, lineStyle: 2, axisLabelVisible: true, title: 'SL' }}));
    activePriceLines.push(candleSeries.createPriceLine({{ price: pos.tp, color: '#34d399', lineWidth: 1.5, lineStyle: 2, axisLabelVisible: true, title: 'TP' }}));
  }}

  const rsiEl = document.getElementById('rsiChart');
  rsiEl.style.display = chartState.rsi ? 'block' : 'none';
  if (chartState.rsi && rsiEl.clientWidth > 0) rsiChart.applyOptions({{ width: rsiEl.clientWidth }});
  rsiSeries.setData(chartState.rsi ? rsi.map(x => ({{ time: fmtTimeKey(x.t, tf), value: x.v }})) : []);

  const showCount = tf === '4h' ? 80 : (tf === '1D' ? 90 : rawBars.length);
  const from = Math.max(0, rawBars.length - showCount);
  mainChart.timeScale().setVisibleLogicalRange({{ from, to: rawBars.length + 2 }});
  if (chartState.rsi) rsiChart.timeScale().setVisibleLogicalRange({{ from, to: rawBars.length + 2 }});

  updateLegend(lastBarLookup.__latest);
  document.getElementById('chartMeta').textContent = rawBars.length + ' nến ' + tf + ' · ' + (dataObj.source || 'OKX') + ' · Vuốt lùi xem lịch sử';
}}

function selectChartCoin(sym, scrollTop) {{
  chartState.sym = sym;
  document.querySelectorAll('#coinChips .c-chip').forEach(b => b.classList.toggle('active', b.dataset.sym === sym));
  try {{ localStorage.setItem('ema_chart_sym', sym); }} catch (e) {{}}
  if (document.getElementById('main-market').classList.contains('active')) ensureChartsLoaded();
  if (scrollTop) window.scrollTo({{ top: 0, behavior: 'smooth' }});
}}

function selectChartTf(tf) {{
  chartState.tf = tf;
  document.querySelectorAll('.tf-btn').forEach(b => b.classList.toggle('active', b.dataset.tf === tf));
  try {{ localStorage.setItem('ema_chart_tf', tf); }} catch (e) {{}}
  drawActiveChart();
}}

function toggleInd(key) {{
  chartState[key] = !chartState[key];
  const btn = document.getElementById('tog-' + key);
  if (btn) btn.className = 'ind-chip' + (chartState[key] ? (' on-' + key) : '');
  try {{ localStorage.setItem('ema_chart_' + key, chartState[key] ? '1' : '0'); }} catch (e) {{}}
  drawActiveChart();
}}

function resetChartZoom() {{
  drawActiveChart();
}}

function showPnl(kind, btn) {{
  document.querySelectorAll('.pnl-pane').forEach(p => p.classList.remove('active'));
  document.querySelectorAll('.seg button').forEach(b => b.classList.remove('active'));
  document.getElementById('pnl-' + kind).classList.add('active');
  if (btn) btn.classList.add('active');
  try {{ localStorage.setItem('ema_pnl_tab', kind); }} catch (e) {{}}
}}

function fmtSignedUsd(v) {{
  return (v >= 0 ? '+' : '-') + Math.abs(v).toLocaleString('en-US', {{ minimumFractionDigits: 2, maximumFractionDigits: 2 }}) + '$';
}}

function fmtSignedPct(v) {{
  return (v >= 0 ? '+' : '') + v.toFixed(2) + '%';
}}

function applyLivePricesToUI(tsMs) {{
  const syms = BOT_META.symbols || [];
  syms.forEach(sym => {{
    const px = livePrices[sym];
    if (px == null) return;
    document.querySelectorAll('[data-live-px="' + sym + '"]').forEach(el => {{
      el.textContent = '$' + fmtPx(px, sym);
    }});
  }});

  let unreal = 0;
  Object.keys(OPEN_POS).forEach(sym => {{
    const p = OPEN_POS[sym];
    const px = livePrices[sym] != null ? livePrices[sym] : p.entry;
    const g = p.side * p.qty * (px - p.entry);
    unreal += g;
    const upnlNet = g - p.entry_fee - p.funding_paid;
    document.querySelectorAll('[data-pos-px="' + sym + '"]').forEach(el => {{ el.textContent = '$' + fmtPx(px, sym); }});
    document.querySelectorAll('[data-pos-upnl="' + sym + '"]').forEach(el => {{
      el.textContent = fmtSignedUsd(upnlNet);
      el.className = upnlNet >= 0 ? 'pos' : 'neg';
    }});
    const sp = p.tp - p.sl;
    if (Math.abs(sp) > 1e-12) {{
      const pct = Math.max(0, Math.min(100, (px - p.sl) / sp * 100));
      document.querySelectorAll('[data-pos-gauge="' + sym + '"]').forEach(el => {{ el.style.left = pct.toFixed(1) + '%'; }});
    }}
  }});

  const eq = BOT_META.cash + unreal;
  const pnl = eq - BOT_META.start_equity;
  const pnlPct = BOT_META.start_equity > 0 ? pnl / BOT_META.start_equity * 100 : 0;
  const eqEl = document.getElementById('heroEq');
  if (eqEl) eqEl.textContent = '$' + eq.toLocaleString('en-US', {{ minimumFractionDigits: 2, maximumFractionDigits: 2 }});
  const pill = document.getElementById('heroPnlPill');
  if (pill) {{
    pill.textContent = fmtSignedUsd(pnl) + ' (' + fmtSignedPct(pnlPct) + ')';
    pill.className = 'pill ' + (pnl >= 0 ? 'pill-pos' : 'pill-neg');
  }}
  const uEl = document.getElementById('statUnreal');
  if (uEl) uEl.textContent = fmtSignedUsd(unreal);

  const updPeriod = (uId, pId, openEq) => {{
    const d = eq - openEq;
    const dp = openEq > 0 ? d / openEq * 100 : 0;
    const ue = document.getElementById(uId);
    const pe = document.getElementById(pId);
    if (ue) {{ ue.textContent = fmtSignedUsd(d); ue.className = d >= 0 ? 'pos' : 'neg'; }}
    if (pe) {{ pe.textContent = fmtSignedPct(dp); pe.className = d >= 0 ? 'pos' : 'neg'; }}
  }};
  updPeriod('pDayUsd', 'pDayPct', BOT_META.day_open);
  updPeriod('pMonUsd', 'pMonPct', BOT_META.month_open);
  updPeriod('pYrUsd', 'pYrPct', BOT_META.year_open);

  const vn = new Date(tsMs + 7 * 3600 * 1000);
  const tStr = String(vn.getUTCHours()).padStart(2,'0') + ':' + String(vn.getUTCMinutes()).padStart(2,'0') + ':' + String(vn.getUTCSeconds()).padStart(2,'0');
  const sub = document.getElementById('topSub');
  if (sub) sub.innerHTML = '<i class="live-dot"></i>LIVE ' + tStr + ' · OKX';
}}

async function refreshLivePrices(manual) {{
  if (liveBusy) return;
  liveBusy = true;
  const btn = document.getElementById('refreshBtn');
  const lbl = document.getElementById('refreshLbl');
  if (btn) btn.classList.add('loading');
  if (manual && lbl) lbl.textContent = 'Đang lấy...';
  try {{
    const syms = BOT_META.symbols || [];
    const okxCalls = syms.map(async sym => {{
      const inst = sym.replace('USDT', '') + '-USDT-SWAP';
      const r = await fetch('https://www.okx.com/api/v5/market/ticker?instId=' + inst, {{ cache: 'no-store' }});
      if (!r.ok) throw new Error('OKX ' + r.status);
      const j = await r.json();
      const row = j && j.data && j.data[0];
      if (row) livePrices[sym] = parseFloat(row.last);
    }});

    // Check if GitHub Actions pushed newer official state.json
    const stateCheck = fetch('state.json?t=' + Date.now(), {{ cache: 'no-store' }})
      .then(r => r.ok ? r.json() : null)
      .catch(() => null);

    // Also pull latest 3 candles for the active chart if market tab is loaded
    let candleCall = Promise.resolve();
    if (chartCache[chartState.sym]) {{
      const tfMap = {{ '4h': '4H', '1D': '1Dutc', '1M': '1Mutc' }};
      const inst = chartState.sym.replace('USDT', '') + '-USDT-SWAP';
      const bar = tfMap[chartState.tf] || '4H';
      const dec = chartState.sym === 'BTCUSDT' ? 1 : (chartState.sym === 'SOLUSDT' ? 3 : 2);
      candleCall = fetch('https://www.okx.com/api/v5/market/candles?instId=' + inst + '&bar=' + bar + '&limit=3', {{ cache: 'no-store' }})
        .then(r => r.ok ? r.json() : null)
        .then(j => {{
          if (!j || !j.data || !chartCache[chartState.sym]) return;
          const map = {{}};
          (chartCache[chartState.sym].bars[chartState.tf] || []).forEach(b => map[b[0]] = b);
          j.data.forEach(k => {{
            const ts = Math.floor(parseInt(k[0], 10) / 1000);
            map[ts] = [ts, +parseFloat(k[1]).toFixed(dec), +parseFloat(k[2]).toFixed(dec), +parseFloat(k[3]).toFixed(dec), +parseFloat(k[4]).toFixed(dec), Math.round(parseFloat(k[7]))];
          }});
          chartCache[chartState.sym].bars[chartState.tf] = Object.keys(map).map(Number).sort((a,b) => a-b).map(t => map[t]);
          if (document.getElementById('main-market').classList.contains('active')) drawActiveChart();
        }})
        .catch(() => {{}});
    }}

    const results = await Promise.all([...okxCalls, candleCall, stateCheck]);
    const latestState = results[results.length - 1];
    if (latestState && latestState.last_poll_ms && latestState.last_poll_ms > BOT_META.last_poll_ms) {{
      const u = new URL(window.location.href);
      u.searchParams.set('t', String(Date.now()));
      window.location.replace(u.toString());
      return;
    }}
    applyLivePricesToUI(Date.now());
    if (manual && lbl) lbl.textContent = 'Đã cập nhật';
    setTimeout(() => {{ if (lbl) lbl.textContent = 'Giá live'; }}, 1200);
  }} catch (e) {{
    const sub = document.getElementById('topSub');
    if (sub && manual) sub.textContent = 'Lỗi kết nối live — thử lại sau';
    if (lbl) lbl.textContent = 'Giá live';
  }} finally {{
    if (btn) btn.classList.remove('loading');
    liveBusy = false;
  }}
}}

function manualRefresh() {{
  refreshLivePrices(true);
}}

function dismissTip() {{
  const el = document.getElementById('installTip');
  if (el) el.style.display = 'none';
  try {{ localStorage.setItem('ema_hide_tip', '1'); }} catch (e) {{}}
}}

function updateCountdown() {{
  const barMs = 4 * 3600 * 1000;
  const now = Date.now();
  const next = (Math.floor(now / barMs) + 1) * barMs;
  const rem = Math.max(0, Math.floor((next - now) / 1000));
  const h = String(Math.floor(rem / 3600)).padStart(2, '0');
  const m = String(Math.floor((rem % 3600) / 60)).padStart(2, '0');
  const s = String(rem % 60).padStart(2, '0');
  const el = document.getElementById('cd4h');
  if (el) el.textContent = '4h: ' + h + ':' + m + ':' + s;
}}

(function init() {{
  try {{
    const cs = localStorage.getItem('ema_chart_sym');
    if (cs && document.querySelector('#coinChips .c-chip[data-sym="' + cs + '"]')) {{
      chartState.sym = cs;
      document.querySelectorAll('#coinChips .c-chip').forEach(b => b.classList.toggle('active', b.dataset.sym === cs));
    }}
    const ct = localStorage.getItem('ema_chart_tf');
    if (ct && document.querySelector('.tf-btn[data-tf="' + ct + '"]')) {{
      chartState.tf = ct;
      document.querySelectorAll('.tf-btn').forEach(b => b.classList.toggle('active', b.dataset.tf === ct));
    }}
    ['ema','vol','rsi','sig'].forEach(k => {{
      const saved = localStorage.getItem('ema_chart_' + k);
      if (saved === '0') {{
        chartState[k] = false;
        const btn = document.getElementById('tog-' + k);
        if (btn) btn.className = 'ind-chip';
      }}
    }});
    const mt = localStorage.getItem('ema_main_tab');
    if (mt && document.getElementById('main-' + mt)) switchMain(mt);
    const pt = localStorage.getItem('ema_pnl_tab');
    if (pt && document.getElementById('pnl-' + pt)) {{
      const idx = {{day:0, month:1, year:2}}[pt];
      showPnl(pt, document.querySelectorAll('.seg button')[idx]);
    }}
    const standalone = window.navigator.standalone === true || window.matchMedia('(display-mode: standalone)').matches;
    if (!standalone && localStorage.getItem('ema_hide_tip') !== '1') {{
      const tip = document.getElementById('installTip');
      if (tip) tip.style.display = 'flex';
    }}
  }} catch (e) {{}}

  updateCountdown();
  setInterval(updateCountdown, 1000);
  refreshLivePrices(false);
  setInterval(() => {{ if (document.visibilityState === 'visible') refreshLivePrices(false); }}, REFRESH_MS);
  document.addEventListener('visibilitychange', () => {{
    if (document.visibilityState === 'visible') refreshLivePrices(false);
  }});

  if ('serviceWorker' in navigator && (location.protocol === 'https:' || location.hostname === 'localhost')) {{
    navigator.serviceWorker.register('./sw.js').catch(() => {{}});
  }}
}})();
</script>
</body>
</html>"""
    tmp = DASHBOARD_HTML + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(doc)
    os.replace(tmp, DASHBOARD_HTML)


def print_pnl_table(title, rows):
    print(f"\n=== {title} ===")
    if not rows:
        print("  (Chưa có dữ liệu)")
        return
    print(f"{'Kỳ':<10} | {'Đầu kỳ':>10} | {'Cuối kỳ':>10} | {'MTM ($ / %)':>19} | {'Lãi chốt':>10} | {'Lệnh/WR':>11} | {'Phí chốt':>8} | {'Funding':>8}")
    print("-" * 106)
    for r in rows:
        wr_txt = f"{r['closed_n']} ({r['wr']:.0f}%)" if r["wr"] is not None else "0"
        mtm_txt = f"{r['mtm_pnl']:+,.2f}$ ({r['mtm_pct']:+.2f}%)"
        f_val = 0.0 if abs(r["funding"]) < 1e-9 else -r["funding"]
        fee_val = 0.0 if abs(r["fees"]) < 1e-9 else -r["fees"]
        print(
            f"{r['period']:<10} | {r['open_eq']:>10,.2f} | {r['close_eq']:>10,.2f} | {mtm_txt:>19} | "
            f"{r['realized_pnl']:>+9,.2f}$ | {wr_txt:>11} | {fee_val:>+7.2f}$ | {f_val:>+7.2f}$"
        )


def print_pnl_report(state, scope="all"):
    marks = {s: sn["mark_price"] for s, sn in state.get("snapshots", {}).items()}
    eq = calc_equity(state, marks)
    now_ms = state.get("last_poll_ms", utc_now_ms())
    print(f"PAPER WALLET PnL REPORT (Updated: {fmt_local(now_ms)} | Equity: ${eq:,.2f} / Start: ${state['start_equity']:,.2f})")
    if scope in ("all", "day"):
        print_pnl_table("LÃI / LỖ THEO NGÀY (31 ngày gần nhất)", aggregate_pnl(state, "day", current_eq=eq, now_ms=now_ms)[:31])
    if scope in ("all", "month"):
        print_pnl_table("LÃI / LỖ THEO THÁNG", aggregate_pnl(state, "month", current_eq=eq, now_ms=now_ms))
    if scope in ("all", "year"):
        print_pnl_table("LÃI / LỖ THEO NĂM", aggregate_pnl(state, "year", current_eq=eq, now_ms=now_ms))


def print_status(state, cfg):
    marks = {s: sn["mark_price"] for s, sn in state.get("snapshots", {}).items()}
    eq = calc_equity(state, marks)
    pnl = eq - state["start_equity"]
    now_ms = utc_now_ms()
    cur_p = current_period_summary(state, eq, state.get("last_poll_ms", now_ms))
    next_4h = ((now_ms // BAR_4H_MS) + 1) * BAR_4H_MS
    rem_s = max(0, (next_4h - now_ms) // 1000)
    print(f"=== PAPER BOT STATUS (Updated: {fmt_local(state['last_poll_ms'])}) ===")
    print(f"Equity: ${eq:,.2f} (Start ${state['start_equity']:,.2f}, PnL {pnl:+,.2f}$ / {pnl/state['start_equity']*100:+.2f}%) | Cash: ${state['cash']:,.2f} | MaxDD: {state['max_dd_pct']:.2f}%")
    print(
        f"Hôm nay ({cur_p['day']['period']}): {cur_p['day']['mtm_pnl']:+.2f}$ ({cur_p['day']['mtm_pct']:+.2f}%) | "
        f"Tháng ({cur_p['month']['period']}): {cur_p['month']['mtm_pnl']:+.2f}$ ({cur_p['month']['mtm_pct']:+.2f}%) | "
        f"Năm ({cur_p['year']['period']}): {cur_p['year']['mtm_pnl']:+.2f}$ ({cur_p['year']['mtm_pct']:+.2f}%)"
    )
    print(f"Risk/trade: {cfg['risk_pct']*100:.2f}% (${eq*cfg['risk_pct']:.2f}) | Fees paid: ${state['total_fees_usd']:.2f} | Funding paid: ${state['total_funding_usd']:+.2f}")
    print(f"Closed trades: {len(state['closed_trades'])} | Open positions: {len(state['open_positions'])} | Next 4h close in: {rem_s//3600:02d}:{(rem_s%3600)//60:02d}:{rem_s%60:02d}")
    print(f"\n{'Coin':<8} | {'Mark':>10} | {'EMA20':>10} | {'EMA50':>10} | {'Gap%':>7} | {'ATR%':>5} | {'SL/TP dự kiến':>15} | {'Fund8h':>8}")
    print("-" * 92)
    for sym in cfg["symbols"]:
        sn = state.get("snapshots", {}).get(sym)
        if not sn:
            continue
        print(
            f"{sym:<8} | {sn['mark_price']:>10,.2f} | {sn['ema_fast']:>10,.2f} | {sn['ema_slow']:>10,.2f} | "
            f"{sn['gap_pct']:>+6.2f}% | {sn['atr_pct']:>4.2f}% | -{sn['sl_est_pct']:.2f}%/+{sn['tp_est_pct']:.2f}% | {sn['funding_rate_pct']:>+7.4f}%"
        )
    if state["open_positions"]:
        print("\nOpen Positions:")
        for sym, pos in state["open_positions"].items():
            mp = marks.get(sym, pos["entry_price"])
            upnl = pos["side"] * pos["qty"] * (mp - pos["entry_price"]) - pos["entry_fee"] - pos["funding_paid"]
            print(f"  #{pos['trade_id']} {sym} {'LONG' if pos['side']==1 else 'SHORT'} @ {pos['entry_price']:,.2f} | mark {mp:,.2f} | SL {pos['sl_price']:,.2f} | TP {pos['tp_price']:,.2f} | size ${pos['notional_usd']:,.1f} | uPnL {upnl:+.2f}$")


def main():
    ap = argparse.ArgumentParser(description="Read-only Binance Futures 4h EMA(20/50) paper trading bot")
    ap.add_argument("--once", action="store_true", help="Run a single update cycle and exit")
    ap.add_argument("--status", action="store_true", help="Print saved status without fetching")
    ap.add_argument("--pnl", nargs="?", const="all", choices=["day", "month", "year", "all"],
                    help="Show daily/monthly/yearly PnL breakdown (optional: day|month|year|all)")
    ap.add_argument("--reset", action="store_true", help="Reset paper wallet back to config start_equity")
    ap.add_argument("--risk", type=float, default=None, help="Override risk_pct (e.g. 0.01 or 0.02)")
    ap.add_argument("--source", choices=["auto", "binance", "okx"], default="auto", help="Market data source")
    args = ap.parse_args()

    global ACTIVE_EXCHANGE
    if args.source == "okx":
        ACTIVE_EXCHANGE = "okx"
    else:
        ACTIVE_EXCHANGE = "binance"

    cfg = load_config()
    if args.risk is not None:
        if not (0.001 <= args.risk <= 0.05):
            raise SystemExit("risk_pct must be between 0.001 and 0.05")
        cfg["risk_pct"] = args.risk

    if args.pnl is not None:
        if not os.path.exists(STATE_PATH):
            print("No state.json yet. Run with --once first.")
            return
        with open(STATE_PATH, "r", encoding="utf-8") as f:
            state = json.load(f)
        print_pnl_report(state, scope=args.pnl)
        return

    if args.status:
        if not os.path.exists(STATE_PATH):
            print("No state.json yet. Run with --once first.")
            return
        with open(STATE_PATH, "r", encoding="utf-8") as f:
            state = json.load(f)
        print_status(state, cfg)
        return

    state = load_or_init_state(cfg, reset=args.reset)

    if args.once:
        run_cycle(state, cfg)
        print_status(state, cfg)
        return

    log_event(f"Starting continuous monitor loop (every {cfg['poll_seconds']}s). Ctrl+C to stop.")
    while True:
        try:
            eq = run_cycle(state, cfg)
            # Compact heartbeat only every ~30 minutes unless something opened/closed
            if (utc_now_ms() // 1000) % 1800 < cfg["poll_seconds"]:
                log_event(f"HEARTBEAT equity=${eq:,.2f} open={len(state['open_positions'])} closed={len(state['closed_trades'])}")
        except Exception as e:
            log_event(f"ERROR in cycle: {e}")
        time.sleep(cfg["poll_seconds"])


if __name__ == "__main__":
    main()
