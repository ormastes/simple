# Simple Lab: which pages may open the event stream

Source: `test/01_unit/app/simple_lab/lab_origin_spec.spl`.
Status: authored manual. Rust seed run 2026-12-22: 4/4 (diagnostic). A
self-hosted run is **not_run**.

| `Origin` header | Default | With `SIMPLE_LAB_ALLOWED_ORIGINS` set |
|---|---|---|
| none (native client) | allowed | refused |
| `http(s)://127.0.0.1` or `http(s)://localhost`, with or without a port | allowed | only if listed |
| `http://127.0.0.1.evil.example`, `http://localhost.evil.example` | refused | only if listed |
| `http://localhost@evil.example`, or a port that is not 1 to 65535 | refused | only if listed |
| an entry of the list, exactly | | allowed |
