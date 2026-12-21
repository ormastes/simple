# QUIC/HTTP-3 Pure-Simple TLS 1.3 Transport Evidence (2026-12-21)

- Bug ID: `quic_h3_transport_tls_blocker_2026-08-20`
- Branch: `work/rel100-quic-h3-tls13-transport-20261221`
- Base commit: `7bf91b58f28c0db48d56e0d9598718690489e36b` (`origin/release/1.0.0`)
- Runtime lane: `linux_aarch64`, `--mode=interpreter`, Rust bootstrap seed `/home/yoon/dev/simple/bin/local/simple` (`sha256=8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`)
- Stage-4 GH RC availability: none (`gh release list --repo ormastes/simple` returned `no releases found`)
- Status transition: `open -> verification_pending` (`stage=seed` pass; `stage=stage4` not_run — no Stage-4 authority claimed)

## Scope Delivered (Zero C FFI / Zero New `extern fn` / Zero `src/os/tls13/*` Imports)

- New `src/lib/nogc_async_mut/io/quic/quic_cert_verify.spl` (779 lines) — PKCS#8 v1 Ed25519 seed extraction, strict bounds-checked DER X.509 parser (`UTCTime`/`GeneralizedTime`, `basicConstraints` `CA:TRUE`, `subjectAltName` `dNSName` with no CN fallback), RFC 6125 chain verification, and deterministic Ed25519 fixture builder.
- New `src/lib/nogc_async_mut/io/quic/quic_tls13.spl` (748 lines) — pure-Simple RFC 8446 / RFC 9001 TLS 1.3 state machine (X25519 ECDHE, Ed25519 `CertificateVerify`, RFC 8446 §4.1.3 `DOWNGRD\x01`/`\x00` sentinel rejection, ALPN + `0x0039` QUIC transport params + CID check, constant-time `Finished` HMAC, strict encryption-level isolation, staged `Handshake` and `1-RTT` key installation).
- Updated `src/lib/nogc_async_mut/io/quic/quic_crypto.spl` (787 lines), `quic_packet.spl` (719 lines), `quic_connection.spl` (664 lines), `quic_transport.spl` (371 lines), `quic_udp_transport.spl` (151 lines) — binary AEAD seal/open, checked CSPRNG bytes, contiguous checked CRYPTO buffer append, raw handshake message extraction, RFC 9001 §5.3–§5.4 long/short packet protect & unprotect (including coalesced packets and 1200B Client Initial padding), value-semantics write-backs, idle timeout tracking, and `HANDSHAKE_DONE`.
- Updated `src/lib/nogc_async_mut/quic/quic_provider.spl` (157 lines), `quic_connection.spl` (693 lines), `__init__.spl` (43 lines), `h3_server.spl` (264 lines) — `quic_provider_check()` returns `QuicProvider.Available`, new `quic_native_provider_check()` returns `QuicProvider.Unavailable`, monotonic positive-handle session facade (decoupled from `io/quic/quic_connection.spl` to avoid the seed interpreter's cross-module `QuicConnection` rename collision), and UDP-backed `H3Server` using `QuicUdpSocket`, `H3Stream`, and `h3_settings_decode_strict`.
- Updated `src/lib/source_inventory.lock` (both new files registered in sorted order).
- Updated `scripts/audit/quic-provider-authority.shs` and `test/03_system/plan_acceptance/sffi_universal_admission_next_spec.spl` to check `quic_native_provider_check()`.
- Updated `config/build/carbon_lib_packs.sdn` (`simple_nogc_async_mut` `1.29.0 -> 1.30.0`, `abi_minor: 29 -> 30`; `simple_common` unchanged at `2.17.0`), resealed (`xxh3_b1676b787add6442`).
- Specs:
  - Fixed `test/01_unit/lib/nogc_async_mut/io/quic/quic_crypto_negative_offset_guard_spec.spl` (`mut buf: [u8]`).
  - Updated `quic_provider_spec.spl`, `quic_connection_provider_gate_spec.spl`, `quic_connection_spec.spl` (removed dead `extern fn rt_quic_*`).
  - Added reproducer `test/01_unit/lib/nogc_async_mut/io/quic/quic_tls13_handshake_wire_spec.spl` (`# @timeout_secs 300`).
  - Added prevention `test/01_unit/lib/nogc_async_mut/quic/h3_server_loopback_spec.spl` (`# @timeout_secs 300`).

## Verification Receipts

### `test/01_unit/lib/nogc_async_mut/io/quic --mode=interpreter`
- `Files: 6 discovered, 6 executed`
- `Results: 21 total, 21 passed, 0 failed`
  - `h3_stream_negative_offset_guard_spec.spl`: 1 passed (10ms)
  - `quic_crypto_negative_offset_guard_spec.spl`: 1 passed (10ms)
  - `quic_header_admission_spec.spl`: 9 passed (1006ms)
  - `quic_packet_negative_offset_guard_spec.spl`: 1 passed (9ms)
  - `quic_tls13_handshake_wire_spec.spl`: 6 passed (restored GREEN run verified after sabotage check; initial dir run 162735ms)
  - `quic_transport_csprng_spec.spl`: 3 passed (534ms)

### `test/01_unit/lib/nogc_async_mut/quic --mode=interpreter`
- `Files: 7 discovered, 7 executed`
- `Results: 71 total, 71 passed, 0 failed`
  - `h3_server_loopback_spec.spl`: 2 passed (57833ms)
  - `quic_aead_spec.spl`: 3 passed (1636ms)
  - `quic_connection_provider_gate_spec.spl`: 15 passed (51748ms)
  - `quic_connection_spec.spl`: 12 passed (17ms)
  - `quic_header_protection_spec.spl`: 6 passed (702ms)
  - `quic_provider_spec.spl`: 24 passed (23ms)
  - `quic_udp_initial_spec.spl`: 9 passed (31ms)

### Red/Green Sabotage Proof (`quic_tls13.spl`)
- Mutated `if not constant_time_compare_bytes(expected, body):` -> `if false:` (with `trap EXIT` restore).
- **RED**: `SPEC FILE VERDICT: test/01_unit/lib/nogc_async_mut/io/quic/quic_tls13_handshake_wire_spec.spl outcome=ERROR declared>=6 executed=6 passed=5 failed=1`
  - `expected  to contain Finished verify_data mismatch`
  - `expected true to equal false`
- Restored exact line and re-ran:
- **GREEN**: `SPEC FILE VERDICT: test/01_unit/lib/nogc_async_mut/io/quic/quic_tls13_handshake_wire_spec.spl outcome=OK declared>=6 executed=6 passed=6 failed=0`

### Audits
- `scripts/audit/quic-provider-authority.shs`: PASS
- `scripts/audit/direct-env-runtime-guard.shs`: PASS (`--working` and `--staged` checked on commit)
- `scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: `PASS — 16 pack(s) verified (rebuild=8 relink_only=0, 0 cycles, versions valid)`, `version_bump_required: 0`
- `find doc/06_spec -name '*_spec.spl' | wc -l`: `0`
- Zero new `extern fn`, zero `src/os/tls13` imports in touched QUIC modules.
- Pre-existing baseline failures outside QUIC scope:
  - `scripts/audit/compiler-sync-io-audit.shs --check`: pre-existing `src/app/cli` (`sync_lib_imports 196 > 195`)
  - `scripts/check/check-library-unit-drift.shs`: pre-existing drift in unrelated modules; zero drift for `quic_cert_verify.spl` / `quic_tls13.spl`
