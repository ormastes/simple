# QUIC/HTTP-3 Pure-Simple TLS 1.3 Transport Evidence (2026-12-21)

- Bug ID: `quic_h3_transport_tls_blocker_2026-08-20`
- Branch: `work/rel100-quic-h3-tls13-transport-20261221`
- Synced base commit: `41fc3a0211fa10cee2444ed9a2a0e27fd9288dda` (`origin/release/1.0.0`, merged cleanly)
- Runtime lane: `linux_aarch64`, `--mode=interpreter`, Rust bootstrap seed `/home/yoon/dev/simple/bin/local/simple` (`sha256=8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`)
- Stage-4 GH RC availability: none (`gh release list --repo ormastes/simple` returned `no releases found`)
- Status transition: `open -> verification_pending` (`stage=seed` pass; `stage=stage4` not_run — no Stage-4 authority claimed)

## Scope Delivered (Zero C FFI / Zero New `extern fn` / Zero `src/os/tls13/*` Imports)

- New `src/lib/nogc_async_mut/io/quic/quic_cert_verify.spl` (786 lines) — PKCS#8 v1 Ed25519 seed extraction, strict bounds-checked DER X.509 parser (mandatory `[0]` v3 version tag, `UTCTime`/`GeneralizedTime`, `basicConstraints` `CA:TRUE`, rejects unrecognized critical extensions, SAN `dNSName` restricted to DNS chars with strict interior-dot wildcard rules and no CN fallback), RFC 6125 chain verification, and deterministic Ed25519 fixture builder.
- New `src/lib/nogc_async_mut/io/quic/quic_tls13.spl` (761 lines) — pure-Simple RFC 8446 / RFC 9001 TLS 1.3 state machine (X25519 ECDHE, Ed25519 `CertificateVerify`, RFC 8446 §4.1.3 `DOWNGRD\x01`/`\x00` downgrade sentinel rejection, fail-closed `require_client_cert: true`, non-empty `certificate_request_context` & cert-extension overshoot rejection, ALPN + `0x0039` QUIC transport params + CID check, constant-time `Finished` HMAC, secret zeroization on finish/fail, strict encryption-level isolation, staged `Handshake` and `1-RTT` key installation).
- Updated `src/lib/nogc_async_mut/io/quic/quic_crypto.spl` (778 lines), `quic_packet.spl` (719 lines), `quic_connection.spl` (703 lines), `quic_transport.spl` (373 lines), `quic_udp_transport.spl` (158 lines) — 62-bit sliding-window PN replay detector (`quic_pn_replay_check`), 8-byte nonce XOR, `hp_key`/`sample` length guards, RFC 9001 §4.9.1/§4.9.2 Initial & Handshake key discard (and Initial-only key re-derivation guard), bounded `outgoing_packets` draining, binary AEAD seal/open, checked CSPRNG bytes, contiguous CRYPTO buffer checks, raw handshake extraction, RFC 9001 §5.3–§5.4 long/short packet protect & unprotect (coalesced packets, 1200B Client Initial padding), value-semantics write-backs, idle timeout tracking, and `HANDSHAKE_DONE`.
- Updated `src/lib/nogc_async_mut/quic/quic_provider.spl` (157 lines), `quic_connection.spl` (738 lines), `__init__.spl` (43 lines), `h3_server.spl` (264 lines) — `quic_provider_check()` returns `QuicProvider.Available`, new `quic_native_provider_check()` returns `QuicProvider.Unavailable`, handle-checked session facade (PN replay protection, Initial/Handshake key discard, `idle_deadline_ms` wiring, `DEFAULT_MAX_STREAMS` + `soff` bounds, `HANDSHAKE_DONE` restricted to `Application` level, decoupled from `io/quic/quic_connection.spl`), and UDP-backed `H3Server` (keeps listener alive on empty-DCID Initial packets, delivers final `FIN` data alongside `Finished` event, uses `QuicUdpSocket`, `H3Stream`, and `h3_settings_decode_strict`).
- Updated `src/lib/source_inventory.lock` (both new files registered in sorted order).
- Updated `scripts/audit/quic-provider-authority.shs` and `test/03_system/plan_acceptance/sffi_universal_admission_next_spec.spl` to check `quic_native_provider_check()`.
- Updated `config/build/carbon_lib_packs.sdn` preserving all upstream versions (`simple_common=2.19.0`, `simple_nogc_sync_mut=1.52.0`, `simple_gc_sync_mut=1.9.0`, `simple_gc_async_mut=3.3.0`, `compiler_driver=1.35.0`) and bumping `simple_nogc_async_mut` `1.31.0 -> 1.32.0` (`abi_minor: 31 -> 32`), resealed (`xxh3_baae9446461752eb`).

## Neon Review Fixes Landed (PR #19208, round 2)
- P1-1: 62-bit sliding-window PN replay protection at all encryption levels before frame processing or idle-timer refresh.
- P1-2: RFC 9001 §4.9.1 / §4.9.2 Initial & Handshake key discard + `Initial`-only key derivation guard + full wipe in `cancel()`/`_qfac_cancel()`.
- P1-3: Fail-closed `require_client_cert: true` rejection in `quic_tls13_server_new`.
- P2-1..7: Mandatory X.509 `[0]` v3 tag, reject unrecognized critical extensions, strict DNS wildcard suffix & character allowlist (no literal `*` exact match), `certificate_request_context == 0` & extension overshoot guard, `conn.take_outgoing_packets()` draining, facade `idle_deadline_ms` + `DEFAULT_MAX_STREAMS` + `soff` bounds, `h3_server_accept` empty-DCID keeps listener alive & `h3_server_process` delivers data alongside `FIN`.
- P3s: Secret zeroization on finish/fail, 8-byte nonce XOR, `hp_key`/`sample` length guards, facade `HANDSHAKE_DONE` restricted to `Application` level.

## Verification Receipts

### `test/01_unit/lib/nogc_async_mut/io/quic --mode=interpreter`
- `Files: 6 discovered, 6 executed`
- `Results: 23 total, 23 passed, 0 failed`
  - `h3_stream_negative_offset_guard_spec.spl`: 1 passed (10ms)
  - `quic_crypto_negative_offset_guard_spec.spl`: 1 passed (11ms)
  - `quic_header_admission_spec.spl`: 9 passed (1016ms)
  - `quic_packet_negative_offset_guard_spec.spl`: 1 passed (10ms)
  - `quic_tls13_handshake_wire_spec.spl`: 8 passed (302477ms; timeout header bumped to 480s)
  - `quic_transport_csprng_spec.spl`: 3 passed (506ms)

### `test/01_unit/lib/nogc_async_mut/quic --mode=interpreter`
- `Files: 7 discovered, 7 executed`
- `Results: 72 total, 72 passed, 0 failed`
  - `h3_server_loopback_spec.spl`: 3 passed (66598ms)
  - `quic_aead_spec.spl`: 3 passed (1639ms)
  - `quic_connection_provider_gate_spec.spl`: 15 passed (53835ms)
  - `quic_connection_spec.spl`: 12 passed (16ms)
  - `quic_header_protection_spec.spl`: 6 passed (640ms)
  - `quic_provider_spec.spl`: 24 passed (23ms)
  - `quic_udp_initial_spec.spl`: 9 passed (17ms)

### Red/Green Sabotage Proof (`quic_tls13.spl`, round 1)
- Mutated `if not constant_time_compare_bytes(expected, body):` -> `if false:` (with `trap EXIT` restore).
- **RED**: `outcome=ERROR declared>=6 executed=6 passed=5 failed=1` (`expected  to contain Finished verify_data mismatch`, `expected true to equal false`).
- **GREEN (restored)**: `outcome=OK declared>=6 executed=6 passed=6 failed=0`.
