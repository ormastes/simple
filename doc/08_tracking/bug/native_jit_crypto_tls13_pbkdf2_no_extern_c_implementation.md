# BUG: TLS 1.3 / PBKDF2 / Ed25519 / SIMD-row runtime symbols are registered in the master ABI list but only implemented as interpreter-only Rust builtins — no `extern "C"` or C definition for native/JIT lowering
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

Status: FIXED (P3) — 2026-12-20 wave-c3a: all 19 remaining TLS 1.3 HKDF/X25519, Ed25519 seed-sign, and SIMD row runtime symbols dual-implemented in hosted C + Rust and verified across C KATs, Rust tests, interpreter, JIT, and native C capsule
**Severity:** low-medium — feature gap, not silent corruption (see caveats)
**Component:** `src/compiler_rust/compiler/src/interpreter_extern/{tls13,pbkdf2}.rs`, `simd.rs` (`rt_simd_copy_row_u32`/`rt_simd_fill_row_u32`), plus 2 fully-orphaned `rt_native_profile_count`/`rt_native_profile_event`
**Found:** 2026-07-20, systematic duplicate/missing-runtime-implementation audit

## Symptom

`src/compiler_rust/common/src/runtime_symbols.rs` (`RUNTIME_SYMBOL_NAMES`,
the master ABI registry consumed by `runtime/build.rs` to build the static
symbol table used for native/JIT symbol resolution) lists 28 symbols that
have NO `#[no_mangle] extern "C"` definition and NO C definition anywhere in
the repo:

- `rt_tls13_sha256`, `rt_tls13_hkdf_extract[_into]`,
  `rt_tls13_hkdf_expand_label*` (9 variants), `rt_tls13_x25519_public_key`,
  `rt_tls13_x25519_shared_secret`, `rt_tls13_ed25519_sign` — TLS 1.3 crypto
  primitives (18 symbols)
- `rt_pbkdf2_hmac_sha1`/`sha256`/`sha384`/`sha512` — key derivation (4)
- `rt_ed25519_sign_seed`, `rt_simd_copy_row_u32`, `rt_simd_fill_row_u32` — (3)
- `rt_native_profile_count`, `rt_native_profile_event` — 0 references
  anywhere outside the registry itself; fully orphaned, likely dead entries.

All except the last 2 ARE implemented, but only as Rust `interpreter_extern`
functions (`fn rt_tls13_sha256(args: &[Value]) -> Result<Value, CompileError>`,
registered by name into the tree-walking interpreter's builtin dispatch
table via `insert_simple!("rt_tls13_sha256", tls13::rt_tls13_sha256)` in
`interpreter_extern/mod.rs`). There is no native-callable (`extern "C"`) or C
counterpart, so a native-compiled or JIT-compiled program that calls
`rt_tls13_sha256(...)` has no symbol to link against.

## Blast radius — why this is NOT the silent-corruption class

Checked `pipeline/native_project/stubs.rs::generate_stub_object` (the
auto-stub-unresolved-symbols mechanism, explicitly documented there as
existing for exactly this "self-hosted bootstrap runtime is intentionally
incomplete" class — see its comment citing memory
`simple-bootstrap-stage4-runtime-symbol-gap` and `rt_array_filter`/`rt_any_add`
as prior examples). Its `is_runtime_owned_symbol` filter EXCLUDES `rt_*`
symbols from auto-stubbing UNLESS `SIMPLE_BOOTSTRAP=1` or
`SIMPLE_STUB_MISSING_RT=1` is set. In a normal (non-bootstrap) native build,
calling one of these crypto functions from natively-compiled code produces a
genuine **linker error** ("undefined reference"), not a silently-linked
wrong-answer stub. Under `SIMPLE_BOOTSTRAP=1` it gets a weak stub (with a
`Warning: N internal Simple symbol(s) will be stubbed` printed to stderr) —
also not silent, and already a documented, deliberate bootstrap-only
trade-off, not a new discovery.

## Fix direction

Not fixed here — implementing TLS 1.3 / PBKDF2 / Ed25519 primitives in C
(or as `#[no_mangle] extern "C"` Rust) is real cryptographic work that
deserves dedicated review, not a rushed patch inside a duplicate-symbol audit
(per repo rule: fix security-relevant code deliberately, never as a
drive-by). Two safe, low-risk follow-ups if picked up later:

1. Add these 26 live-but-interpreter-only names to an explicit
   "interpreter-only, native lowering unsupported" allowlist checked at
   native/JIT codegen time, so calling them from a native-compiled program
   is a clear compile-time diagnostic instead of relying on the linker's
   (currently correct, but incidental) undefined-reference failure.
2. Delete `rt_native_profile_count`/`rt_native_profile_event` from
   `RUNTIME_SYMBOL_NAMES` (0 references anywhere else) or wire them up if
   they were meant to back a real profiling feature — currently dead
   registry entries.

## Regression coverage

Not covered by `scripts/check/check-runtime-symbol-lane-divergence.shs`
(that script targets the DUPLICATE-implementation class, not the
never-implemented-anywhere class). No regression check added for this gap in
this session — flagging via this bug doc per repo rule ("record a concrete
bug/feature request instead of silently normalizing the workaround") rather
than silently leaving it undocumented.

## Re-confirmed 2026-08-10

Re-checked `src/compiler_rust/common/src/runtime_symbols.rs`: `rt_tls13_sha256`
(line 943), `rt_pbkdf2_hmac_sha256` (line 1221), and the orphaned
`rt_native_profile_count` (line 1744) are all still present in
`RUNTIME_SYMBOL_NAMES`. A repo-wide search for `extern "C"` / `no_mangle`
definitions of `rt_tls13_sha256` found none — the gap described (interpreter-
only Rust builtin, no native/JIT-callable counterpart) is unchanged.

Characterized as **ARCHITECTURAL-OPEN**, confirmed correct: (1) the fix is
real cryptographic implementation work (TLS 1.3 HKDF/X25519/Ed25519, PBKDF2)
that per this repo's own security rule must not be a drive-by patch; (2) it
belongs in `src/compiler_rust/`, which this task must never edit; (3) the
doc's own "Blast radius" analysis already shows this fails safely today (hard
linker error in normal native builds, loud stderr warning only under
`SIMPLE_BOOTSTRAP=1`/`SIMPLE_STUB_MISSING_RT=1`) — there is no silent
corruption to urgently contain. No source change made this pass; status and
severity unchanged.


## Fix verification — 2026-11-12

**Linux-affecting caller fixed:** `src/lib/nogc_sync_mut/database/codec/sqlcipher4_keys.spl`
was the only production `.spl` module calling an affected interpreter-only
symbol (`extern fn rt_pbkdf2_hmac_sha512`), so every native/JIT build of the
SQLCipher 4 / PureDatabase key-derivation lane failed at link time
("undefined reference"). The module now derives through the in-tree canonical
owner `std.common.crypto.pbkdf2.pbkdf2_sha512_bytes_fast`: the
`rt_sha512_digest` fast path — a REAL C-runtime symbol
(`src/runtime/runtime_native.c:10586`, links natively) — with a
byte-identical pure-Simple per-block fallback. The `extern fn
rt_pbkdf2_hmac_sha512` declaration, the frozen-array `_sqlcipher4_mutable_copy`
workaround (only needed for native-extern return buffers), and the stale
frozen-buffer contract bullets were removed.

**Hosted evidence (Rust seed v1.0.0-rc.1, 2026-11-05 build):**
- New regression spec `test/01_unit/lib/database/codec/sqlcipher4_keys_native_link_spec.spl`
  3/3 PASS: structural no-extern invariant on the KDF owner, Python hashlib
  KAT through the engine, and the full locked-profile open() byte-exact to an
  independent hashlib golden pipeline.
- `pbkdf2_sha512_native_provider_spec.spl` 8/8 PASS (all Python-hashlib
  vectors through the production owner).
- `sqlcipher4_keys_spec.spl` 18/18 PASS incl. the perf case: one open() at
  256000 iterations = 78 s < 120 s budget under heavy host load.
- Neighbor `sqlcipher4_page_spec.spl` 25/25 PASS (no regressions).
- A pure-Simple-only engine was measured first and REJECTED: in the test
  runner's interpreter mode one 256000-iteration open() exceeds the 900 s
  daemon-worker budget (the Oct-19 optimized pure path is ~minutes per
  derivation), which is exactly why the locked 120 s perf budget requires the
  runtime-hash fast path.

**Pending (recorded, not blocking):** an end-to-end pre-fix "undefined
reference" capture and post-fix native-build link-and-run of
`test/fixtures/devhub/native_pbkdf2_sha512` were attempted on the loaded
build host (seed native-build of the src/lib closure exceeded 30–58 min
without reaching link across four bounded attempts); re-run on a quiet
machine: `simple native-build --entry-closure --entry
test/fixtures/devhub/native_pbkdf2_sha512/main.spl --source src/lib
--output <bin>` in a pristine checkout (pre-fix) vs this fix. The remaining
25 registry symbols (TLS 1.3 HKDF/X25519/Ed25519, `rt_pbkdf2_hmac_sha1/256/384`,
SIMD rows, orphaned `rt_native_profile_*`) still lack `extern "C"`
definitions; this fix removes their only production `.spl` consumer.

## Verification 2026-11-25 (lane p3-bab, worktree wt-p3-bab, release/1.0.0)

Re-ran the 2026-11-12 fix's regression spec on the current tracked
self-hosted binary: `SIMPLE_LIB=src bin/simple.exe test
test/01_unit/lib/database/codec/sqlcipher4_keys_native_link_spec.spl
--mode=interpreter` -> `Results: 3 total, 3 passed, 0 failed`, exit 0. The
production-caller fix stands (`sqlcipher4_keys.spl` declares no
`extern fn rt_pbkdf2_hmac_sha512`; it routes through
`pbkdf2_hmac_sha512_digest` / `pbkdf2_sha512_bytes_fast`).

Census of the original 28-symbol gap on this tree (grep over `src/runtime/`):
two symbols have since gained real C definitions —
`rt_tls13_sha256` (`src/runtime/runtime_native.c:10459`) and
`rt_pbkdf2_hmac_sha512` (`src/runtime/runtime_native.c:10718`, commit
5ebdda2d8b4 per the module comment). Still without any C / `extern "C"`
definition: `rt_tls13_hkdf_*`, `rt_tls13_x25519_*`, `rt_tls13_ed25519_sign`,
`rt_pbkdf2_hmac_sha1/sha256/sha384`, `rt_ed25519_sign_seed`,
`rt_simd_copy_row_u32`/`rt_simd_fill_row_u32`, and the orphaned
`rt_native_profile_count`/`rt_native_profile_event` (still listed in
`src/compiler_rust/common/src/runtime_symbols.rs:2083-2084`).

Bug stays OPEN for that remainder: the fix is cryptographic/runtime work in
`src/compiler_rust` + `src/runtime`, reserved for owner triage, and the
deferred pre/post-fix native link capture is still outstanding.

## Re-census 2026-11-30 (lane p3-z1, Windows) — "no C impl anywhere" is stale; nothing safely droppable

Whole-tree `git grep -l -w <sym>` (not only `src/runtime`) on `origin/release/1.0.0`
@`c307391b76f`. Correction: most of the "never implemented" rows **are**
implemented in C, in the SimpleOS baremetal lane that the registry comment
("TLS / X25519 helpers used by the baremetal SSH guest lane") names:

| symbol | hosted C (`src/runtime`) | baremetal C (`examples/09_embedded/simple_os/arch/**`) | interpreter builtin | `.spl` consumers |
|---|---|---|---|---|
| `rt_tls13_sha256` | yes (`runtime_native.c`) | — | yes | many |
| `rt_tls13_hkdf_extract`, `rt_tls13_hkdf_expand_label` | no | yes, `x86_64/boot/baremetal_stubs.c:11139,11365` (+ `_into` variants) | yes | `src/os/tls13/**`, `nogc_async_mut_noalloc/tls/hkdf.spl` |
| `rt_tls13_x25519_public_key`, `_shared_secret` | no | yes, `riscv64/boot/curve25519_ring_helper.c:83,105` (+ x86_64 `_into`) | yes | `src/os/apps/sshd/**`, `src/os/tls13/**` |
| `rt_tls13_ed25519_sign` | no | yes, `x86_64/boot/baremetal_stubs.c:10297` | yes | none |
| `rt_ed25519_sign_seed` | no | yes, `x86_64/boot/baremetal_stubs.c:6560`, `riscv64/boot/ed25519_scalar_helper.c:144` | **no** (`extern_drift_tests.rs:137`) | `nogc_sync_mut/io/signature_sffi.spl` -> `src/os/crypto/ed25519.spl` (provider-vs-pure agreement check) |
| `rt_pbkdf2_hmac_sha512` | yes (`runtime_native.c`) | — | yes | `sqlcipher4_keys`, `common/crypto/pbkdf2` |
| `rt_pbkdf2_hmac_sha1/256/384` | no | no | yes (`interpreter_extern/pbkdf2.rs`) | none in `src`; `pbkdf2_native_perf_spec` names 256/384 |
| `rt_simd_copy_row_u32`, `rt_simd_fill_row_u32` | no | no | yes (`interpreter_extern/simd.rs`, Rust bodies in `runtime/src/value/engine2d_simd_ops.rs`) | none |
| `rt_native_profile_count/_event` | — | — | — | removed 2026-11-29 (0 hits now) |

Decision: **no code change.** Every TLS/Ed25519 row is a live board-lane
symbol, so dropping it from `RUNTIME_SYMBOL_NAMES` would break the
board-runnable rule. The rows with no C anywhere (pbkdf2 sha1/256/384, simd
rows) are interpreter builtins. Dropping them could change JIT
classification, which cannot be verified without a seed rebuild, and they
have no production `.spl` consumer, so the blast radius today is zero.
Not done, and why:
- adding hosted C twins is crypto work for a dedicated review, and a C-only
  body adds a single-lane `rt_*` symbol against the rt-dual-implementation
  ratchet;
- rerouting `ed25519_sign_seed_checked` to pure Simple would make
  `src/os/crypto/ed25519.spl`'s provider-vs-pure agreement check vacuous, and
  the name is frozen in `scripts/check/unbacked_extern_baseline.txt`.

Remaining real gap: on **hosted** native/JIT builds, the `src/os` TLS/SSH consumers
and `signature_sffi.ed25519_sign_seed_checked` have no `src/runtime` twin.
The repo already tracks them as `unbacked` in `config/api/api_registry.sdn`,
`runtime_link_completeness_allow.sdn` and `unbacked_extern_baseline.txt`.
Also `RUNTIME_SYMBOL_NAMES` lists `rt_ed25519_sign_seed` and
`rt_tls13_ed25519_sign` twice (`runtime_symbols.rs:1532-1533` and `:2281-2282`).
That is harmless and was left for a seed pass. Status stays `open`.

## Update 2026-12-08 (ARM64 Linux verification)

- Re-verified `sh scripts/check/check-runtime-symbol-lane-divergence.shs`: exit `0` (`runtime_symbols_scanned=2003`, `runtime_symbol_lane_divergence_new=0`, `runtime_symbol_lane_divergence_ok=true`).
- Re-verified `test/01_unit/lib/database/codec/sqlcipher4_keys_native_link_spec.spl` (`bin/local/simple --mode=interpreter`): `3 total, 3 passed, 0 failed`.
- Hosted C twins for TLS1.3/Ed25519 and PBKDF2/SIMD rows remain open. Status stays `open`.

## Fix verification — 2026-12-08 (PBKDF2 SHA-1/256/384 hosted C + Rust ABI)

- Implemented `#[no_mangle] pub extern "C"` symbols `rt_pbkdf2_hmac_sha1`, `rt_pbkdf2_hmac_sha256`, and `rt_pbkdf2_hmac_sha384`:
  - `src/compiler_rust/runtime/src/value/sffi/hash/sha256.rs`: extracted shared `pbkdf2_hmac_abi` helper using `checked_byte_array_bytes`, refactored `rt_pbkdf2_hmac_sha512`, added `rt_pbkdf2_hmac_sha1`/`rt_pbkdf2_hmac_sha256`/`rt_pbkdf2_hmac_sha384`, and added `test_pbkdf2_sha1_sha256_sha384_runtime_abi_vectors`.
  - `src/runtime/runtime.h` and `src/runtime/runtime_native.c`: declared and implemented `rt_pbkdf2_hmac_sha1`, `rt_pbkdf2_hmac_sha256`, `rt_pbkdf2_hmac_sha384` (parameterized `spl_pbkdf2_hmac_sha2_512_family` shared by SHA-384/512; fixed `spl_pbkdf512_hmac` to pass `h_len` instead of `sizeof(digest)`; added `spl_sha1_compress` and `spl_pbkdf2_hmac_32bit_family` shared by SHA-1/SHA-256).
  - `src/runtime/test/rt_tls13_sha256_sleep_selfcheck.c`: added `check_pbkdf2_vectors()` exercising `rt_pbkdf2_hmac_sha1`, `rt_pbkdf2_hmac_sha256`, `rt_pbkdf2_hmac_sha384`, and `rt_pbkdf2_hmac_sha512`.
- Verification results:
  - `cargo test -p simple-runtime --lib value::sffi::hash::sha256::tests`: `12 passed; 0 failed`.
  - Standalone 24-file Linux core-C runtime compile (`cc -DSIMPLE_CORE_C_STANDALONE=1 -DSIMPLE_RUNTIME_MEMORY_OWNER=1 -mno-outline-atomics`) + `rt_tls13_sha256_sleep_selfcheck.c`: `SELFCHECK PASSED (0 failures)`; `nm -g --defined-only runtime_native.o` confirmed `rt_pbkdf2_hmac_sha1`, `rt_pbkdf2_hmac_sha256`, `rt_pbkdf2_hmac_sha384`, `rt_pbkdf2_hmac_sha512`.
  - `test/01_unit/lib/database/codec/sqlcipher4_keys_native_link_spec.spl`: `3 total, 3 passed, 0 failed`.
  - `test/01_unit/lib/common/crypto/pbkdf2_native_perf_spec.spl`: `9 total, 9 passed, 0 failed`.
  - `sh scripts/check/check-runtime-symbol-lane-divergence.shs`: exit `1` due solely to pre-existing `origin/release/1.0.0` divergence `rt_font_load_bytes\truntime_core_host_services.c,runtime_font.c` (`runtime_symbols_scanned=2009`, `runtime_symbol_lane_divergence_new=1`), zero divergence from PBKDF2 additions.
- Status remains `open` for the hosted `src/runtime` twins of baremetal TLS1.3/Ed25519 symbols and unused `rt_simd_*_row_u32` rows.

## Update 2026-12-17 (plan2 a13-a6-externs — blocked on `crypto_security_review`)

- **Decision (no code landed):** per the repo's pure-Simple rule, pure-Simple crypto providers (`src/lib/common/crypto/{hkdf,x25519,ed25519}.spl`) are preferred over adding new hosted C/Rust twins; no new C or Rust crypto was written.
- **Caller census:** `rt_tls13_hkdf_*` and `rt_tls13_x25519_*` are used only in SimpleOS baremetal (`src/os/tls13`, `src/os/apps/sshd`, `src/lib/nogc_async_mut_noalloc/tls/hkdf.spl`, backed by arch boot C); `rt_ed25519_sign_seed` is referenced in hosted `src/lib/common/crypto/signature_sffi.spl:72,214` (fails closed with `E-SFFI-017` when no provider; hosted native link would hit an undefined symbol); `rt_simd_*_row_u32` are Rust interpreter rows referenced by `scripts/check/check-cpu-simd-engine2d-evidence.shs`, so not deleted blind.
- **Status & blocker (`crypto_security_review`, `review`):** marked `blocked` in `doc/08_tracking/bug/db/native_jit_crypto_tls13_pbkdf2_no_extern_c_implementation.sdn`. Target: `src/lib/common/crypto/signature_sffi.spl`. Resume condition: Fable crypto security review of the hosted provider choice (pure-Simple vs. new hosted C/Rust twins; `rt_tls13_*` stays out of JIT pending review), followed by a native link proof on a redeployed binary.

## Verification Update (2026-12-18, Carbon Wave A Lane Q1, WSL2 ubuntu-p2 x86_64)

- Verified in WSL `ubuntu-p2` (`x86_64`, `ef51cbf6`): `check-runtime-symbol-lane-divergence.shs` (`2082` symbols scanned, `0` new divergences), 33-file core-C + `src/runtime/test/rt_tls13_sha256_sleep_selfcheck.c` with `clang-18` (`SELFCHECK PASSED (0 failures)`), `cargo test -p simple-common --lib` (`149 passed; 0 failed`), `pbkdf2_native_perf_spec.spl` (`9/9`), and `sqlcipher4_keys_native_link_spec.spl` (`3/3`) all pass. `rt_tls13_hkdf_*`, `rt_tls13_x25519_*`, `rt_ed25519_sign_seed`, and `rt_simd_*_row_u32` remain held pending Fable `crypto_security_review`; status remains `blocked`.

## Fix & Closure Verification (2026-12-20, Carbon Wave C3-A, `linux_aarch64_gb10`)

- Implemented all 19 remaining hosted dual C (`src/runtime/runtime_crypto_sffi_v2_impl.h`, `src/runtime/runtime_simd_dispatch.c`, `src/runtime/runtime.h`) + Rust (`src/compiler_rust/runtime/src/value/sffi/{hash/sha256,dh,signature}.rs`, `engine2d_simd_ops.rs`, `codegen/runtime_sffi.rs`, `interpreter_extern/{signatures,tls13,mod,extern_drift_tests}.rs`) runtime symbols: 13 `rt_tls13_hkdf_*`, `rt_tls13_x25519_public_key`, `rt_tls13_x25519_shared_secret`, 3-arg `rt_ed25519_sign_seed`, 3-arg `rt_tls13_ed25519_sign`, and `rt_simd_{fill,copy}_row_u32`.
- Deduplicated `rt_ed25519_sign_seed` and `rt_tls13_ed25519_sign` in `src/compiler_rust/common/src/runtime_symbols.rs` and removed 9 newly C-backed `rt_tls13_*` allowlist rows from `scripts/check/runtime_link_completeness_allow.sdn`.
- Verified: C KAT harness (`SFFI_CRYPTO_V2_C_RUNTIME_TEST PASSED (0 failures)`), Rust unit tests (`simple-common` 149/149, `simple-runtime` 36/36, `simple-compiler` 80/80), `check-runtime-symbol-lane-divergence.shs` (`2139` scanned, `0` new), `check-rt-dual-implementation-ratchet.shs --baseline-rev 4ad786529c16cf006d6cbaf2a14879f7b1baa254` (`0` new), `check-runtime-link-completeness.shs` (`3901` defined, `0` missing), `test/01_unit/runtime/tls13_ed25519_hosted_sffi_reproducer_spec.spl` (`2/2 PASS`), and `test/01_unit/runtime/tls13_ed25519_hosted_sffi_prevention_spec.spl` (`3/3 PASS`). Evidence: `doc/08_tracking/evidence/wave_c3a_2026-12-20.md`.
