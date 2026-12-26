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
    render_dashboard(state, cfg, eq, marks)
    return eq


def build_equity_svg(hist, start_eq):
    if len(hist) < 2:
        pts = [(0, start_eq), (1, start_eq)]
    else:
        pts = hist
    w, h, pad = 760, 170, 26
    vals = [p[1] for p in pts]
    vmin = min(min(vals), start_eq * 0.995)
    vmax = max(max(vals), start_eq * 1.005)
    span = vmax - vmin if vmax > vmin else 1.0
    coords = []
    for idx, (_, v) in enumerate(pts):
        x = pad + idx * (w - 2 * pad) / max(len(pts) - 1, 1)
        y = h - pad - (v - vmin) / span * (h - 2 * pad)
        coords.append(f"{x:.1f},{y:.1f}")
    y0 = h - pad - (start_eq - vmin) / span * (h - 2 * pad)
    color = "#22c55e" if vals[-1] >= start_eq else "#ef4444"
    return (
        f'<svg viewBox="0 0 {w} {h}" style="width:100%;height:auto;display:block">'
        f'<line x1="{pad}" y1="{y0:.1f}" x2="{w-pad}" y2="{y0:.1f}" stroke="#475569" stroke-dasharray="4,4" stroke-width="1"/>'
        f'<polyline fill="none" stroke="{color}" stroke-width="2.2" points="{" ".join(coords)}"/>'
        f'<text x="{pad}" y="16" fill="#94a3b8" font-size="11">Max ${vmax:,.2f}</text>'
        f'<text x="{pad}" y="{h-8}" fill="#94a3b8" font-size="11">Min ${vmin:,.2f}</text>'
        f'<text x="{w-pad}" y="{y0-4:.1f}" text-anchor="end" fill="#94a3b8" font-size="10">Gốc ${start_eq:,.0f}</text>'
        f'</svg>'
    )


def build_pnl_rows_html(rows):
    if not rows:
        return "<tr><td colspan='8' style='text-align:center;color:#94a3b8;padding:16px'>Chưa có dữ liệu.</td></tr>"
    out = ""
    for r in rows:
        cls = "bull-txt" if r["mtm_pnl"] >= 0 else "bear-txt"
        rcls = "bull-txt" if r["realized_pnl"] >= 0 else "bear-txt"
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


def render_dashboard(state, cfg, eq, marks):
    start_eq = state["start_equity"]
    pnl = eq - start_eq
    pnl_pct = pnl / start_eq * 100.0
    unreal = eq - state["cash"]
    n_closed = len(state["closed_trades"])
    wins = sum(1 for t in state["closed_trades"] if t["net_pnl_usd"] > 0)
    wr = (wins / n_closed * 100.0) if n_closed > 0 else 0.0

    now_ms = utc_now_ms()
    next_4h = ((now_ms // BAR_4H_MS) + 1) * BAR_4H_MS
    rem_s = max(0, (next_4h - now_ms) // 1000)
    hh, mm, ss = rem_s // 3600, (rem_s % 3600) // 60, rem_s % 60

    snap_rows = ""
    for sym in cfg["symbols"]:
        sn = state["snapshots"].get(sym)
        if not sn:
            continue
        is_bull = sn["ema_fast"] > sn["ema_slow"]
        badge_cls = "bull" if is_bull else "bear"
        status = "Đang giữ lệnh" if sym in state["open_positions"] else "Đang chờ giao cắt"
        snap_rows += (
            f"<tr>"
            f"<td><b>{html.escape(sym)}</b></td>"
            f"<td class='r'>${sn['mark_price']:,.2f}</td>"
            f"<td class='r'>${sn['ema_fast']:,.2f}</td>"
            f"<td class='r'>${sn['ema_slow']:,.2f}</td>"
            f"<td class='r'><span class='badge {badge_cls}'>{sn['gap_pct']:+.2f}%</span></td>"
            f"<td class='r'>{sn['atr_pct']:.2f}%</td>"
            f"<td class='r'>-{sn['sl_est_pct']:.2f}% / +{sn['tp_est_pct']:.2f}%</td>"
            f"<td class='r'>{sn['funding_rate_pct']:+.4f}%</td>"
            f"<td>{status}</td>"
            f"</tr>"
        )

    pos_rows = ""
    for sym, pos in state["open_positions"].items():
        mp = marks.get(sym, pos["entry_price"])
        upnl = pos["side"] * pos["qty"] * (mp - pos["entry_price"]) - pos["entry_fee"] - pos["funding_paid"]
        lbl = "LONG" if pos["side"] == 1 else "SHORT"
        cls = "bull" if upnl >= 0 else "bear"
        pos_rows += (
            f"<tr><td>#{pos['trade_id']} {sym}</td><td><span class='badge {'bull' if pos['side']==1 else 'bear'}'>{lbl}</span></td>"
            f"<td class='r'>${pos['entry_price']:,.2f}</td><td class='r'>${mp:,.2f}</td>"
            f"<td class='r'>${pos['sl_price']:,.2f}</td><td class='r'>${pos['tp_price']:,.2f}</td>"
            f"<td class='r'>${pos['notional_usd']:,.1f}</td>"
            f"<td class='r'><span class='{cls}'>{upnl:+.2f}$</span></td></tr>"
        )
    if not pos_rows:
        pos_rows = "<tr><td colspan='8' style='text-align:center;color:#94a3b8;padding:18px'>Chưa có lệnh nào mở — đang chờ tín hiệu giao cắt EMA(20/50) khi đóng nến 4h tiếp theo.</td></tr>"

    hist_rows = ""
    for rec in reversed(state["closed_trades"][-50:]):
        cls = "bull" if rec["net_pnl_usd"] >= 0 else "bear"
        hist_rows += (
            f"<tr><td>#{rec['trade_id']} {rec['symbol']}</td><td>{rec['side_label']}</td>"
            f"<td>{fmt_local(rec['entry_ms'])}</td><td>{fmt_local(rec['exit_ms'])}</td>"
            f"<td class='r'>${rec['entry_price']:,.2f}</td><td class='r'>${rec['exit_price']:,.2f}</td>"
            f"<td class='r'>${rec['notional_usd']:,.1f}</td><td class='r'>{rec['reason']}</td>"
            f"<td class='r {cls}'>{rec['net_pnl_usd']:+.2f}$ ({rec['r_mult']:+.2f}R)</td></tr>"
        )
    if not hist_rows:
        hist_rows = "<tr><td colspan='9' style='text-align:center;color:#94a3b8;padding:16px'>Chưa có lệnh nào đóng.</td></tr>"

    svg = build_equity_svg(state["equity_history"], start_eq)
    pnl_cls = "bull-txt" if pnl >= 0 else "bear-txt"
    cur_p = current_period_summary(state, eq, now_ms)
    day_rows = build_pnl_rows_html(aggregate_pnl(state, "day", current_eq=eq, now_ms=now_ms)[:31])
    mon_rows = build_pnl_rows_html(aggregate_pnl(state, "month", current_eq=eq, now_ms=now_ms))
    yr_rows = build_pnl_rows_html(aggregate_pnl(state, "year", current_eq=eq, now_ms=now_ms))
    d_cls = "bull-txt" if cur_p["day"]["mtm_pnl"] >= 0 else "bear-txt"
    m_cls = "bull-txt" if cur_p["month"]["mtm_pnl"] >= 0 else "bear-txt"
    y_cls = "bull-txt" if cur_p["year"]["mtm_pnl"] >= 0 else "bear-txt"
    tot_fund_disp = 0.0 if abs(state["total_funding_usd"]) < 1e-9 else -state["total_funding_usd"]
    src_label = state.get("data_source", "Binance Futures")
    in_ci = os.environ.get("GITHUB_ACTIONS") == "true"
    refresh_sec = 60 if in_ci else int(cfg["poll_seconds"])
    update_note = (
        "Cập nhật tự động ~10 phút/lần qua GitHub Actions · Trang tự tải lại mỗi 60 giây"
        if in_ci else f"Tự tải lại mỗi {int(cfg['poll_seconds'])} giây"
    )
    doc = f"""<!doctype html>
<html lang="vi">
<head>
<meta charset="utf-8">
<meta http-equiv="refresh" content="{refresh_sec}">
<title>Paper Bot 4h EMA(20/50) — Ví $4,000</title>
<style>
  body {{ font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif; background:#0f172a; color:#e2e8f0; margin:0; padding:24px; }}
  .wrap {{ max-width:1100px; margin:0 auto; }}
  h1 {{ font-size:22px; margin:0 0 6px; }}
  .sub {{ color:#94a3b8; font-size:13px; margin-bottom:20px; }}
  .tag {{ background:#1e293b; border:1px solid #334155; color:#38bdf8; padding:3px 9px; border-radius:999px; font-size:12px; margin-left:8px; }}
  .grid {{ display:grid; grid-template-columns:repeat(auto-fit,minmax(190px,1fr)); gap:12px; margin-bottom:18px; }}
  .card {{ background:#1e293b; border:1px solid #334155; border-radius:12px; padding:14px 16px; }}
  .k {{ color:#94a3b8; font-size:12px; margin-bottom:6px; }}
  .v {{ font-size:22px; font-weight:700; }}
  .panel {{ background:#1e293b; border:1px solid #334155; border-radius:12px; padding:16px; margin-bottom:16px; overflow-x:auto; }}
  .panel h2 {{ font-size:15px; margin:0 0 12px; color:#cbd5e1; }}
  table {{ width:100%; border-collapse:collapse; font-size:13px; }}
  th, td {{ padding:8px 10px; border-bottom:1px solid #334155; text-align:left; white-space:nowrap; }}
  th {{ color:#94a3b8; font-weight:600; }}
  .r {{ text-align:right; }}
  .badge {{ padding:2px 8px; border-radius:6px; font-size:12px; font-weight:600; }}
  .bull {{ background:#14532d; color:#86efac; }}
  .bear {{ background:#7f1d1d; color:#fca5a5; }}
  .bull-txt {{ color:#4ade80; }}
  .bear-txt {{ color:#f87171; }}
  .tabs {{ display:flex; gap:8px; margin-bottom:12px; }}
  .tab-btn {{ background:#0f172a; color:#94a3b8; border:1px solid #334155; border-radius:8px; padding:6px 14px; font-size:13px; cursor:pointer; font-weight:600; }}
  .tab-btn.active {{ background:#0284c7; color:#f8fafc; border-color:#38bdf8; }}
  .tab-pane {{ display:none; }}
  .tab-pane.active {{ display:block; }}
</style>
</head>
<body>
<div class="wrap">
  <h1>Bot Giả Lập 4h EMA(20/50) ATR 4×/2× <span class="tag">PAPER ONLY — KHÔNG TIỀN THẬT</span></h1>
  <div class="sub">
    Cập nhật: {fmt_local(state['last_poll_ms'])} · Đóng nến 4h tiếp theo sau: <b>{hh:02d}:{mm:02d}:{ss:02d}</b>
    · Rủi ro: <b>{cfg['risk_pct']*100:.1f}%/lệnh</b> (tối đa {cfg['max_lev_per_sym']:.1f}×/coin)
    · Nguồn giá: <b>{html.escape(src_label)}</b> · Phí Taker giả định: {cfg['fee_side']*200:.2f}%/vòng · {update_note}
  </div>

  <div class="grid">
    <div class="card"><div class="k">Tổng tài sản (Equity)</div><div class="v">${eq:,.2f}</div></div>
    <div class="card"><div class="k">Lãi / Lỗ tổng</div><div class="v {pnl_cls}">{pnl:+,.2f}$ ({pnl_pct:+.2f}%)</div></div>
    <div class="card"><div class="k">Tiền mặt (Cash)</div><div class="v">${state['cash']:,.2f}</div></div>
    <div class="card"><div class="k">PnL lệnh đang mở</div><div class="v">{unreal:+,.2f}$</div></div>
    <div class="card"><div class="k">Max Drawdown</div><div class="v">{state['max_dd_pct']:.2f}%</div></div>
    <div class="card"><div class="k">Lệnh đã đóng / WR</div><div class="v">{n_closed} ({wr:.1f}%)</div></div>
    <div class="card"><div class="k">Tổng phí Taker đã trừ</div><div class="v">-${state['total_fees_usd']:.2f}</div></div>
    <div class="card"><div class="k">Tổng Funding ròng</div><div class="v">{tot_fund_disp:+.2f}$</div></div>
    <div class="card"><div class="k">Hôm nay ({cur_p['day']['period']})</div><div class="v {d_cls}">{cur_p['day']['mtm_pnl']:+,.2f}$ ({cur_p['day']['mtm_pct']:+.2f}%)</div></div>
    <div class="card"><div class="k">Tháng này ({cur_p['month']['period']})</div><div class="v {m_cls}">{cur_p['month']['mtm_pnl']:+,.2f}$ ({cur_p['month']['mtm_pct']:+.2f}%)</div></div>
    <div class="card"><div class="k">Năm nay ({cur_p['year']['period']})</div><div class="v {y_cls}">{cur_p['year']['mtm_pnl']:+,.2f}$ ({cur_p['year']['mtm_pct']:+.2f}%)</div></div>
  </div>

  <div class="panel"><h2>Đường cong vốn (Equity Curve)</h2>{svg}</div>

  <div class="panel">
    <h2>Thống kê lãi / lỗ theo Ngày · Tháng · Năm</h2>
    <div class="tabs">
      <button class="tab-btn active" onclick="showTab('day', this)">Theo Ngày</button>
      <button class="tab-btn" onclick="showTab('month', this)">Theo Tháng</button>
      <button class="tab-btn" onclick="showTab('year', this)">Theo Năm</button>
    </div>
    <div id="pane-day" class="tab-pane active">
      <table>
        <thead><tr><th>Ngày</th><th class='r'>Vốn đầu kỳ</th><th class='r'>Vốn cuối kỳ</th><th class='r'>Biến động ví (MTM)</th><th class='r'>Lãi chốt</th><th class='r'>Lệnh / WR</th><th class='r'>Phí chốt</th><th class='r'>Funding ròng</th></tr></thead>
        <tbody>{day_rows}</tbody>
      </table>
    </div>
    <div id="pane-month" class="tab-pane">
      <table>
        <thead><tr><th>Tháng</th><th class='r'>Vốn đầu kỳ</th><th class='r'>Vốn cuối kỳ</th><th class='r'>Biến động ví (MTM)</th><th class='r'>Lãi chốt</th><th class='r'>Lệnh / WR</th><th class='r'>Phí chốt</th><th class='r'>Funding ròng</th></tr></thead>
        <tbody>{mon_rows}</tbody>
      </table>
    </div>
    <div id="pane-year" class="tab-pane">
      <table>
        <thead><tr><th>Năm</th><th class='r'>Vốn đầu kỳ</th><th class='r'>Vốn cuối kỳ</th><th class='r'>Biến động ví (MTM)</th><th class='r'>Lãi chốt</th><th class='r'>Lệnh / WR</th><th class='r'>Phí chốt</th><th class='r'>Funding ròng</th></tr></thead>
        <tbody>{yr_rows}</tbody>
      </table>
    </div>
  </div>

  <div class="panel">
    <h2>Trạng thái 4 đồng coin (Nến 4h đã đóng)</h2>
    <table>
      <thead><tr><th>Coin</th><th class='r'>Giá Mark</th><th class='r'>EMA 20</th><th class='r'>EMA 50</th><th class='r'>Chênh EMA</th><th class='r'>ATR(14)</th><th class='r'>SL / TP dự kiến</th><th class='r'>Funding 8h</th><th>Trạng thái</th></tr></thead>
      <tbody>{snap_rows}</tbody>
    </table>
  </div>

  <div class="panel">
    <h2>Lệnh giả lập đang mở</h2>
    <table>
      <thead><tr><th>ID / Coin</th><th>Chiều</th><th class='r'>Giá vào</th><th class='r'>Giá Mark</th><th class='r'>SL</th><th class='r'>TP</th><th class='r'>Quy mô</th><th class='r'>PnL tạm</th></tr></thead>
      <tbody>{pos_rows}</tbody>
    </table>
  </div>

  <div class="panel">
    <h2>Lịch sử lệnh đã đóng (50 lệnh gần nhất)</h2>
    <table>
      <thead><tr><th>ID / Coin</th><th>Chiều</th><th>Giờ vào</th><th>Giờ ra</th><th class='r'>Giá vào</th><th class='r'>Giá ra</th><th class='r'>Quy mô</th><th class='r'>Lý do</th><th class='r'>PnL ròng</th></tr></thead>
      <tbody>{hist_rows}</tbody>
    </table>
  </div>
</div>
<script>
function showTab(name, btn) {{
  document.querySelectorAll('.tab-pane').forEach(p => p.classList.remove('active'));
  document.querySelectorAll('.tab-btn').forEach(b => b.classList.remove('active'));
  document.getElementById('pane-' + name).classList.add('active');
  if (btn) btn.classList.add('active');
  try {{ localStorage.setItem('paper_pnl_tab', name); }} catch (e) {{}}
}}
try {{
  const saved = localStorage.getItem('paper_pnl_tab');
  if (saved && document.getElementById('pane-' + saved)) {{
    const idx = {{day:0, month:1, year:2}}[saved];
    showTab(saved, document.querySelectorAll('.tab-btn')[idx]);
  }}
}} catch (e) {{}}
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
