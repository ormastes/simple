# Seed native numeric conversion suffix rebinds a private reader

- Priority: P0 (ARM64 Linux bootstrap admission blocker)
- Status: fixing; resolver regression tests landed (PR #6823, 2026-11-05); native fixture and Phase 2 rebuild admission still pending
- Owner: `src/compiler_rust/compiler/src/pipeline/native_project/mangle.rs`; suffix lookup in adjacent `imports.rs`
- Observed: 2026-11-03, ARM64 Linux attempt 8 Phase 2 sanity `p2_add` native build
- Repair owner: bootstrap_arm64_lead; database owner: bug_db_lead

## Progress

- 2026-11-04: `ce18f9e2026` fixed `suffix_of` to keep the leading underscore of
  private helpers (`mod___u64` indexes as `_u64`, not `u64`), plus the
  pre-existing index-level unit test `suffix_index_keeps_leading_underscore_of_private_helper`.
- 2026-11-05 (PR #6823): acceptance #1/#2 resolver regressions in
  `mangle.rs` `mod tests`, built through the real `build_suffix_index` with
  the conflicting `elf_artifact_gate___u64` reader present:
  - bare numeric conversions (`to_u64`/`to_i64`/...) through
    `resolve_call_target` stay bare instead of binding the private reader;
  - primitive-qualified statics (`u64.to_u64`, ...) through
    `resolve_method_call_static` stay bare;
  - positive arms: a real conversion owner still binds on both routes;
  - negative controls: a custom owner (`Px.to_u64`) and exact authored
    imports still resolve on both routes.
  Acceptance #3 (executing native fixture) and #4 (rebuilt Phase 2 real
  Hello/sanity admission) remain open and require the repaired producer
  plus an ARM64 Linux host or QEMU lane.

## Failure and evidence

Phase 2 linked, but its sanity compiler segfaulted while encoding the frontend SPAB cache through XXH3. Disassembly at `0x1379870` moves array length into `x0`; `0x1379880` calls `compiler__backend__introspection__elf_artifact_gate___u64` instead of performing the numeric conversion in `src/lib/common/crypto/xxh3.spl`, `_len129to240_64`. The ELF reader expects an array plus an offset; the failure presents integer 176 as its array pointer. This is wrong call-target resolution, not a demonstrated XXH3 algorithm defect.

`native_project/imports.rs` suffix extraction indexes a mangled private `___u64` as `u64`; underscore splitting of `to_u64` can select it. `resolve_call_target` has no numeric-conversion guard, and primitive-qualified static method calls bypass the existing unqualified guard. Both routes require protection while retaining legitimate custom-owner conversions and authored exact imports. The emitted callee is proven; the original failing MIR variant has not been identified.

Evidence retained at `/tmp/aspect-fix-rr-attempt8-core-20261103/backtrace.txt` and `xxh3-disassembly.txt`; independent analysis: `/tmp/parallel-three-tracks-20261103/bootstrap/crash-evidence.md`. These are session-local artifacts, not portable CI admission. GDB warns the core may not match the specified executable because its original mapped pathname is unavailable; artifact identity must be verified before formal core admission. The incorrect direct-call disassembly is independent evidence.

## Acceptance

1. Resolver regressions cover bare and primitive-qualified numeric conversions for CallTarget and MethodCallStatic with a conflicting real private byte reader.
2. Negative controls retain custom-owner conversion and exact authored import resolution.
3. Native compiler fixture executes typed, inferred, chained and signed-roundtrip conversions plus the private reader's own correctness checks.
4. The repaired producer rebuilds Phase 2 and passes real compiled Hello/sanity execution before dependent phases. Record exact source, producer, runtime, target and cache lineage.

Repair and acceptance are in progress. A source patch, passing resolver unit test, or linked Phase 2 alone does not close this record. macOS is not asserted reproduced; the resolver is shared.

## Resolver regression re-verification — 2026-11-05

cargo test -p simple-compiler --lib at current release/1.0.0:
- filters `numeric_conversion`, `private_reader`: 6 distinct resolver tests
  PASS (bare call-target never-binds/still-binds-real-owner,
  primitive-qualified static never-binds, custom owner, exact authored
  imports);
- filter `suffix`: 17/17 PASS (incl.
  suffix_index_keeps_leading_underscore_of_private_helper).
Acceptance #3 (executing native fixture) and #4 (rebuilt Phase 2 real
Hello/sanity admission) remain open per the owner lane.

## 2026-11-05 compiler-defects sweep re-verification (winboot-rel100 lane, Windows host)
cargo test -p simple-compiler --lib at tip 816655ee5cb: filters `numeric_conversion` (3/3) and `private_reader` (3/3) PASS — all six acceptance #1/#2 resolver regressions green (bare never-binds/still-binds-real-owner, primitive-qualified static never-binds, custom owner, exact authored imports). Filter `suffix`: 19 tests, 18 PASS with 1 environmental failure (`test_freestanding_weak_boot_alias_uses_strong_simple_suffix_match`, an unrelated weak/strong alias test that shells out to `cc`; MSYS2 gcc 15's cc1 dies silently because Git-for-Windows `mingw64\bin` precedes MSYS2 on PATH and shadows libwinpthread-1.dll). With Git's mingw64\bin removed from PATH the test passes, so the suffix set is 19/19 on a correctly configured host. Acceptance #3/#4 (native fixture + Phase 2 Hello/sanity admission) remain pending per the owner lane.


## Verification & Closure Update (2026-12-17, `carb3-L1`, `linux_aarch64`, `closed`)

- **Status:** `closed` (`disposition=fixed`; `HEAD=b45c6ba7d06`, fix `ce18f9e2026` + PR #6823).
- **Rust unit/resolver regressions (`cargo test -p simple-compiler --lib`):**
  - `numeric_conversion`: `3/3 PASS`
  - `private_reader`: `3/3 PASS`
  - `suffix`: `29/29 PASS`
- **`SEED` (`7822808ad2d75b96`):**
  - `test/01_unit/lib/common/crypto/xxh3_kat_spec.spl`: `15/15 PASS`
  - `test/01_unit/compiler/interpreter/to_u64_unsigned_semantics_spec.spl`: `6/6 PASS`
  - `test/01_unit/compiler/backend/introspection/elf_artifact_gate_spec.spl`: `7/7 PASS`
  - `test/01_unit/compiler/backend/introspection/elf_artifact_gate_negative_controls_spec.spl`: `4/4 PASS`
  - `SEED compile test/fixtures/compiler/primitive_byte_conversion/main.spl --native`: `PASS` (`rc=0`)
- **Rebuilt Phase 2 `STAGE2` (`phase1_1797455912` `2e081ac6473d` -> `phase1_1797455912_phase2_1797456975` `519d0a7279b1`, pin `805680411c35`, `aarch64-unknown-linux-gnu`, cold `/tmp/carb3-L1/s2_cache`):**
  - `scripts/check/cert/redeploy_gate/fixtures/hello_world.spl`: `hello` (`rc=0`)
  - `scripts/check/cert/redeploy_gate/fixtures/p2_add.spl`: `5` (`rc=0`)
  - `scripts/check/cert/redeploy_gate/fixtures/stage2_mir_retention.spl`: `3` (`rc=0`)
  - `scripts/check/cert/redeploy_gate/fixtures/stage2_module_path_naming.spl`: `rc=0`
  - `test/fixtures/compiler/primitive_byte_conversion/main.spl`: `PASS` (`rc=0`)
  - 176-byte `xxh3_64` + typed/inferred/chained/signed-roundtrip conversions native probe: `XXH3_NUMCONV_PASS conv=186 xxh3_176=131059699119042675` (`rc=0`)
- **Close evidence:** `reproducer=test/01_unit/lib/common/crypto/xxh3_kat_spec.spl`, `prevention=test/01_unit/compiler/backend/introspection/elf_artifact_gate_spec.spl`.
