# Delivery Ledger: Executable and Self-Installing SPK (`release/1.0.0`)

Date: 2026-12-07 · Proposal:
[Complete executable and self-installing SPK in Simple](../release/1.0.0/complete_executable_and_self_installing_spk_2026-12-07.md)

## Delivery Slices

| Slice | Scope | Gate | Status |
|---|---|---|---|
| 1 | WP0 inventory, SPK1 spec, v1 crypto/field audit | Commit-pinned inventory & compatibility matrix | Pass |
| 2 | WP1 pure-Simple SPK1 reader/writer, RLE fix, Rust parity, `ssmf_wire.spl` | Cross-reader Rust <-> Simple fixtures & bounded failure specs | Pass (33 Rust tests + `spk_verify`) |
| 3 | Native `spk-executable/1` launch on `aarch64-unknown-linux-gnu` | Relocated clean-host app consumes compressed resource, preserves argv/exit code, zero receipt | Pass (`demo_app.spk` on `aarch64-unknown-linux-gnu`) |
| 4 | v2 SHA-512/ML-DSA-87 trust (`purpose.spl`, `registry_trust_v2.spl`), WP2/3/4/6 offline installer, rollback/uninstall | Installer & CLI parity, refusal of tampered/downgraded inputs, recovery/rollback/uninstall pass | Pass (`simple_setup` & `simple_pkg` on `aarch64-unknown-linux-gnu`) |
| 5 | Multi-host ports (`release/support.sdn` + macOS ARM64, Linux x86-64, Windows GNU/MSVC, FreeBSD, SimpleOS) | Native clean-host evidence per promoted row | Linux ARM64 native Pass; off-host targets cross-pack tested, native execution pending |
| 6 | WP6/7 documentation, policy lint, benchmarks, PR merge to `release/1.0.0` | All audits pass, benchmarks recorded, PR merged | Pass (local verification & benchmarks complete) |

## Per-Host Qualification Matrix

| Host Triple | Role / Target | Workflow Evidence |
|---|---|---|
| `aarch64-unknown-linux-gnu` | Local build & execution host | Local clean-host launch, offline installer, and benchmarks executed in this lane |
| `x86_64-unknown-linux-gnu` | Required stable / optional rc | Pending hosted x86-64 runner native qualification |
| `x86_64-pc-windows-msvc` | Required rc | Pending native Windows MSVC qualification & Authenticode trailer check |
| `x86_64-pc-windows-gnu` | Windows GNU ABI | Pending native Windows GNU qualification |
| `aarch64-apple-darwin` | macOS ARM64 | Pending native macOS codesign + Mach-O container qualification |
| `x86_64-unknown-freebsd` | FreeBSD role | Pending FreeBSD QEMU/host qualification |
| `simpleos` | SimpleOS role | Pending SimpleOS filesystem image qualification |

## Sidecar Cooperative Review Plan
- Sidecar fan-out: `N/A` for implementation edits (single cohesive owner lane after parallel read-only research inventories by 3 specialized subagents).

## Native Verification & Benchmark Evidence (`aarch64-unknown-linux-gnu`, 2026-12-07)

- Host kernel: `Linux thor 6.8.12-1021-tegra #1 SMP PREEMPT Thu Aug  6 21:56:04 PDT 2026 aarch64 aarch64 aarch64 GNU/Linux`
- Bidirectional Rust↔Simple parity:
  - `cargo test ... -p simple-runtime --lib loader::package` with `SPK_GOLDEN_DIR`: `33 passed; 0 failed` (`test_rle_254_non_repeating_prefix_roundtrip`, `test_bidirectional_golden_if_dir_set`)
  - Native `spk_verify --inspect-rust-fixture` on Rust-emitted `from_rust.spk`: `PASS rust->simple golden fixture`
- Native binary artifacts:
  - `/tmp/spk-build/demo_app` (128,240 bytes, SHA-512 `1138ed607c33ebbbd65a69939dd2820f749e8df0f66e24c843ca6038cce39f3d47b4c2a43704a708c0d93b51ad96f1f2b7f5ad962bf8370e5e2c03240a4358cf`)
  - `/tmp/spk-build/spk_stub` (631,952 bytes, SHA-512 `36de8de850f3c85efa7734c401285e0c126cc18e6540d5da6cb6af22e9e68b59e9ac56f75842081b2d6a01506a35c7ffc3d80318c24490db67381364a8529932`)
  - `/tmp/spk-build/simple_pkg` (1,591,272 bytes, SHA-512 `3f35136c19bb38f5ab41401933e80d67fb1f0d849f68604bf75bb75d364274fdfa5e633fbfbe898292076f55d29273ec4f8e8575d081e8633ebc948538ad767b`)
  - `demo-1.0.0.spk` (575 bytes, SHA-512 `25c38a6a0d3a6292a5161b4ee6fe74ed3accefa08a5fce5deac270d42e8d110d2d7c2994e5414c433067867227a68638094e03330913933a1056dd1a28c39a25`)
  - `demo_app.spk` (`spk-executable/1`, 741,938 bytes, SHA-512 `55df8c71788e14b23ee3322578c66f7e1cb0cb75173071478885be452eab68d8d14f9e29a8147a1e17a895f0482c50be3a3032ee6db6301ab94fa6ec78a5a6c8`)
  - `simple_setup` (`spk-installer/1`, 633,027 bytes, SHA-512 `00265550b2cfb2ae80c60a6be32afbbf5ce9e41f9ce41c0b3a8950cd1de845b1293ce4d95855e7287f061723d170ef4a085ef47c685aa8dcfb3bb0ee38eafae7`)
- Clean-host benchmarks (`os.wait4` under `/tmp/spk clean host 테스트`, `env -i PATH=/usr/bin:/bin` for `demo_app.spk`):
  - `demo_app.spk` cold launch (`hello world`): `rc=7`, `18.35 ms`, max RSS `10752 KiB`, zero install receipts, zero leftover temp dirs
  - `demo_app.spk` warm launch (`hello world`): `rc=7`, `18.17 ms`, max RSS `10880 KiB`
  - `demo_app.spk` resource read (`SPK_PRINT_RESOURCE=assets/greeting.txt`): `rc=0`, `9.84 ms`, max RSS `11008 KiB`
  - `simple_setup` clean install (ML-DSA-87 v2 verified): `rc=0`, `494.35 ms`, max RSS `69688 KiB`, `HELLO_FROM_INSTALLED_PKG` (`rc=0`)
  - `simple_setup` warm repeat (`already_active`): `rc=0`, `476.62 ms`, max RSS `69692 KiB`
  - Direct CLI `simple_pkg install --archive=demo-1.0.0.spk` parity (`gen-1.0.0-25c38a6a0d3a6292`, `HELLO_FROM_INSTALLED_PKG`), loose archive refusal (`unauthenticated_loose_archive`, `rc=1`), tampered payload refusal (`SPK resources section CRC-32 mismatch`, `rc=126`), `--uninstall` cleanup (`rc=0`).
- Honest cross-host boundary: `aarch64-unknown-linux-gnu` is natively qualified; `x86_64-unknown-linux-gnu`, `x86_64-pc-windows-msvc`, `x86_64-pc-windows-gnu`, `aarch64-apple-darwin`, `x86_64-unknown-freebsd`, and SimpleOS guest image retain `pending` native host execution.
