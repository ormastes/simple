# Wave 5F-4c — Mixed-Link `#[inline(never)]` Audit, Guard & CI Lane Wiring (2026-12-29)

- **Bug ID:** `mixed_link_byte_array_readers_left_2026-12-24`
- **Prior Landed Work:** PR `#21572` (`a1373e438d`, evidence `doc/08_tracking/evidence/w2_seed_free_bytes_p2_2026-12-27.md`) closed items 1, 2, and 5.
- **This Wave (Items 3 and 4):** Closes the two remaining items (`CI lane wiring` and `--release` `#[inline(never)]` audit of C-owned accessors under `src/compiler_rust/runtime/src/value/`).
- **Host:** `linux_x86_64`

---

## 1. Item 4 — Release `#[inline(never)]` Audit & Guard Script

- Audited every `#[no_mangle]` / `#[export_name = "rt_*"]` `pub [unsafe] extern "C" fn` under `src/compiler_rust/runtime/src/value/` against non-static C definitions in `src/runtime/*.c` and `src/runtime/*.h`, intersected with non-test internal Rust call sites across `src/compiler_rust/runtime/src/`.
- Total C-owned internally-called `value/` functions: **167** (17 previously marked in `collections.rs` + **150 newly marked** across 26 files under `src/compiler_rust/runtime/src/value/`, covering arrays, strings, tuples, dicts, objects/closures/enums/options, RC graph, equality, value ops, heap counters, file/dir/io/print/process/env/log/bdd/channels/net/random/simd/vulkan SFFI).
- Added deterministic POSIX guard `scripts/check/check-mixed-link-inline-never.shs` (~1.2s runtime) verifying zero missing and zero duplicate `#[inline(never)]` attributes across all C-owned internally-called `value/` symbols.

## 2. Item 3 — CI Lane Wiring

- Updated `.github/workflows/runtime-link-completeness-platforms.yml`:
  - Added `test/01_unit/runtime/mixed_link_packed_bytes_test.shs`, `src/runtime/test/mixed_link_packed_bytes_selfcheck.c`, and `scripts/check/check-mixed-link-inline-never.shs` to both `pull_request.paths` and `push.paths`.
  - Added Linux step `Mixed-link C-owned Rust accessors carry #[inline(never)]` running `sh scripts/check/check-mixed-link-inline-never.shs`.
  - Added Linux step `Mixed-link packed bytes selfcheck (--release archive)` building `cargo build --manifest-path src/compiler_rust/Cargo.toml --release -p simple-runtime --lib` (`CARGO_PROFILE_RELEASE_DEBUG=0`) and running `sh test/01_unit/runtime/mixed_link_packed_bytes_test.shs src/compiler_rust/target/release/libsimple_runtime.a` (`CC=clang`).

## 3. Local Verification (`linux_x86_64`)

- `cargo build --manifest-path src/compiler_rust/Cargo.toml --release -p simple-runtime --lib` (`MemoryMax=8G`, `CARGO_BUILD_JOBS=2`): **PASS** (45.89s, 0 new warnings).
- `CC=clang sh test/01_unit/runtime/mixed_link_packed_bytes_test.shs src/compiler_rust/target/release/libsimple_runtime.a`:
  - `-- stub C owner`: `http request: ok`, `aes-128-gcm: ok (76 bytes)`, `aes-256-gcm: ok (76 bytes)`, `ed25519 text message: ok (64 bytes)`
  - `-- src/runtime C owner`: `http request: ok`, `aes-128-gcm: ok (76 bytes)`, `aes-256-gcm: ok (76 bytes)`, `aes-128-ecb u64-packed key: ok (16 bytes)`
  - Verdict: `PASS - 8 mixed-link checks: Rust reads a [u8] owned by the C runtime`
- `sh scripts/check/check-mixed-link-inline-never.shs`: `PASS - check-mixed-link-inline-never: 167 C-owned value/ rt_* functions called internally by Rust all carry #[inline(never)]`
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib -- --test-threads=1`: **1796 passed, 13 ignored** (1 pre-existing host-environment failure in `value::sffi::env_process::linux_owned_pin_tests::owned_pin_admits_dynamic_elf_through_crate_abi` because `/usr/bin/true -> gnutrue` is a symlink on this host).
- `sh scripts/check/check-smf-host-symbol-table.shs`: **PASS** (`1571 name(s) checked`).
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: **PASS** (`version_bump_required: 0`).
- Reproducer and prevention specs:
  - `test/01_unit/runtime/mixed_link_packed_bytes_repro_spec.spl`
  - `test/01_unit/runtime/mixed_link_inline_never_prevention_spec.spl`
