# Paper Bot 4h EMA(20/50) — Ví giả lập $4.000

Bot theo dõi **100% giả lập (PAPER ONLY, không API key, không đặt lệnh tiền thật)** cho 4 hợp đồng vĩnh cửu thanh khoản lớn nhất (`BTCUSDT`, `ETHUSDT`, `SOLUSDT`, `BNBUSDT`).

- **Chiến lược:** `4h EMA(20/50) | ATR(14) 4× TP / 2× SL` (R:R `2:1`)
- **Quản trị vốn:** 1 ví chung **$4.000**, rủi ro **1,0%/lệnh** (tối đa `2×`/coin)
- **Chi phí mô phỏng:** phí Taker `0,05%/chiều` (`0,10%/vòng`) + funding rate thực mỗi 8h
- **Chạy tự động 24/7:** GitHub Actions cập nhật định kỳ ~10 phút/lần (giờ hiển thị GMT+7)
- **Dashboard trực tuyến:** https://lyyenplc.github.io/ema-paper-bot/
