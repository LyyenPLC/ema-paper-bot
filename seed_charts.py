import json
import os
import time
import urllib.request
from datetime import datetime, timezone

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CHARTS_DIR = os.path.join(BASE_DIR, "charts")
SYMBOLS = ["BTCUSDT", "ETHUSDT", "SOLUSDT", "BNBUSDT"]
DECIMALS = {"BTCUSDT": 1, "ETHUSDT": 2, "SOLUSDT": 3, "BNBUSDT": 2}
TFS = [
    ("4h", "4H", 1000),     # ~5.5 months
    ("1D", "1Dutc", 730),   # 2 years
    ("1M", "1Mutc", 120),   # up to 10 years (OKX has since 2020-01)
]


def okx_inst(sym):
    return sym.replace("USDT", "") + "-USDT-SWAP"


def fetch_okx_history(sym, bar, target):
    inst = okx_inst(sym)
    out = {}
    # Step 1: latest page (includes currently forming bar)
    url = f"https://www.okx.com/api/v5/market/candles?instId={inst}&bar={bar}&limit=100"
    with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"}), timeout=15) as r:
        data = json.loads(r.read().decode()).get("data", [])
    if not data:
        return []
    for k in data:
        ts_s = int(k[0]) // 1000
        out[ts_s] = k
    oldest_ms = int(data[-1][0])

    # Step 2: paginate backward using history-candles
    while len(out) < target:
        url = f"https://www.okx.com/api/v5/market/history-candles?instId={inst}&bar={bar}&after={oldest_ms}&limit=100"
        with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"}), timeout=15) as r:
            batch = json.loads(r.read().decode()).get("data", [])
        if not batch:
            break
        added = 0
        for k in batch:
            ts_s = int(k[0]) // 1000
            if ts_s not in out:
                out[ts_s] = k
                added += 1
        new_oldest = int(batch[-1][0])
        if added == 0 or new_oldest >= oldest_ms:
            break
        oldest_ms = new_oldest
        time.sleep(0.12)

    dec = DECIMALS.get(sym, 2)
    rows = []
    for ts_s in sorted(out.keys())[-target:]:
        k = out[ts_s]
        rows.append([
            ts_s,
            round(float(k[1]), dec),
            round(float(k[2]), dec),
            round(float(k[3]), dec),
            round(float(k[4]), dec),
            round(float(k[7]), 0),  # quote USDT volume (cleanly comparable across bars)
        ])
    return rows


def main():
    os.makedirs(CHARTS_DIR, exist_ok=True)
    for sym in SYMBOLS:
        payload = {"symbol": sym, "source": "OKX USDT-SWAP", "updated_ms": int(time.time() * 1000), "bars": {}}
        for key, okx_bar, target in TFS:
            rows = fetch_okx_history(sym, okx_bar, target)
            payload["bars"][key] = rows
            t0 = datetime.fromtimestamp(rows[0][0], tz=timezone.utc).strftime("%Y-%m-%d") if rows else "-"
            t1 = datetime.fromtimestamp(rows[-1][0], tz=timezone.utc).strftime("%Y-%m-%d") if rows else "-"
            print(f"  {sym} {key}: {len(rows)} bars ({t0} -> {t1})")
        fp = os.path.join(CHARTS_DIR, f"{sym}.json")
        with open(fp, "w", encoding="utf-8") as f:
            json.dump(payload, f, separators=(",", ":"))
        print(f"Saved {fp} ({os.path.getsize(fp)/1024:.1f} KB)")


if __name__ == "__main__":
    main()
