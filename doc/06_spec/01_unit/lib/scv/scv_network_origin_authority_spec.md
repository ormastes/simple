# SCV remote URL: which host counts

Source: `test/01_unit/lib/scv/scv_network_origin_authority_spec.spl`.
Status: authored manual. Rust seed run 2026-12-22: 9/9 (diagnostic). A
self-hosted run is **not_run**. No scenario touches a network.

The SCV network remote decides three things from the host a URL names: whether
a pack comes from the same origin, whether plain http is allowed, and whether
TLS verification may be switched off. The nine scenarios check that this is the
host a client would connect to.

| URL form | Expected answer |
|---|---|
| `https://good.example:443@10.0.0.1/p` offered to `https://good.example` | refused, `ERROR ssrf` |
| Backslash in the authority, no host, or text after `]` | refused |
| `https://good.example:8443/p` offered to `https://good.example` | refused, `ERROR ssrf port` |
| `https://good.example:443/p`, or the host in another letter case | accepted as same origin |
| `http://127.0.0.1:80@evil.example` | refused, https required |
| `http://127.0.0.1:8080`, `http://localhost`, `http://[::1]:8080` | plain http allowed |
| `set-tls-no-verify` for `https://10.evil.example` or `https://fd-evil.example` | refused |
| `set-tls-no-verify` for a loopback or private address literal | allowed |
