# Tracking v2 §9 Verification Audit — `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28` (2026-12-30)

- **Branch:** `work/rel100-close-seed-byte-len-20261230`
- **Base commit:** `7a19782fff90522e81cb650e645d1f0ca3699264` (`origin/release/1.0.0`, post-`#22417`)
- **Verified source commit (`stage2-d657b9ee`):** `d657b9eea7f810e38ac658181edee1a37572a6c0` (descendant of `a7dfacd88e67e015e2b527d3d99c229bab90e60f`)
- **Disposition:** **HELD `verification_pending`** (do NOT force closure; fresh honest `stage2_scv_bootstrap` receipt recorded below)

## Artifacts & SHAs Verified

| Role | Path | SHA-256 | Notes |
|------|------|---------|-------|
| Stage-1 Rust seed | `/home/yoon/.cache/vp-close-20261230/stage2-d657b9ee/cargo-target/bootstrap/simple` | `2daffdd5c9c81cf34ce497957223206ea9b9f5611dd1d029e4022737f51728c9` | Built from `d657b9eea7f810e38ac658181edee1a37572a6c0` (`stage1-cargo.log`); contains all 3 seed fixes (`is_text_builtin_method_call`, `is_bare_text_only_builtin_method`, `flatten_free_fn_out_of_scope`). Logged in `stage2-native-build.log:6`. |
| Stage-2 aarch64 LLVM | `/home/yoon/.cache/vp-close-20261230/stage2-d657b9ee/bin/simple` | `2b9086028a338c2cbd5824808be109268265e40b04f48c02b5881cce9d177e18` | `ELF 64-bit LSB executable, ARM aarch64`, built from `d657b9eea7f810e38ac658181edee1a37572a6c0` with `SIMPLE_BOOTSTRAP=1` (`stage2-native-build-bs1-strict.log`, `exit=0`, `compiled=1 reused=2025 failed=0`, `E_ATTR_REQUIRED_UNINIT_COUNT=0`). |
| Cached Stage-1 seed (`#22417`) | `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple` | `60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21` | Used by prior Lane V2 receipts (`rcpt_vpv2_seed_*`); distinct from `2daffdd5...` above. |

## Source Checks (`7a19782fff90522e81cb650e645d1f0ca3699264` & `d657b9eea7f810e38ac658181edee1a37572a6c0`)

- `a7dfacd88e67e015e2b527d3d99c229bab90e60f` is an ancestor of both `d657b9eea7f810e38ac658181edee1a37572a6c0` and `7a19782fff90522e81cb650e645d1f0ca3699264`.
- `src/os/kernel/loader/byte_utils.spl` defines `fn byte_len(data: [u8]) -> i64` on all 6 `@cfg` arms (lines `54`, `59`, `64`, `69`, `74`, `79`); `lb_byte_len` is retired.
- All three Rust seed fixes are present at `d657b9eea7f810e38ac658181edee1a37572a6c0`:
  - `src/compiler_rust/compiler/src/pipeline/native_project/mangle.rs`: `is_text_builtin_method_call` (lines `364`, `1005`, `1486`)
  - `src/compiler_rust/compiler/src/codegen/instr/closures_structs.rs`: `is_bare_text_only_builtin_method` (lines `343`, `1766`, unit tests `2428-2436`)
  - `src/compiler_rust/compiler/src/hir/lower/lowerer.rs` (`2020`, `2163`) and `hir/lower/expr/mod.rs` (`6886`, `6890`): `flatten_free_fn_out_of_scope`

## `cold_scv_probe.log` Audit

Raw log: `/home/yoon/.cache/vp-close-20261230/stage2-d657b9ee/logs/cold_scv_probe.log`

1. **Section 1 (`=== COLD SCV COMPILE PROBE (fresh git repo, post-a7dfacd88e67e) 2026-12-30T07:08:12Z ===`):**
   - `[hir-cache] hits=1 misses=0 stores=0` — no `[scv] cold-init` lines printed.
   - `COLD_SCV_COMPILE_RC=0`, `COLD_SCV_RUN_RC=0 OUT=COLD_SCV_HELLO_OK`.
2. **Section 2 (`=== COLD SCV NATIVE-BUILD IN CLEAN WT (fresh build/scv) ===`):**
   - `[scv] cold-init scan start lines=68343`
   - `[scv] cold-init checkpoint rows=0`
   - `[scv] cold-init scan done events=22218`
   - `[scv] cold-apply start events=22336`
   - `[scv] cold-apply done entries=22336`
   - `[hir-cache] hits=0 misses=1 stores=1 refused=0 io_failed=0`
   - `[native-build] Artifact published: /home/yoon/.cache/vp-close-20261230/stage2-d657b9ee/cold_scv_probe/hello_wt_cold`
   - `COLD_SCV_WT_NATIVE_BUILD_RC=0`
   - `COLD_SCV_WT_RUN_RC=0 OUT=COLD_SCV_WT_HELLO_OK`
   - Note: `cold_scv_probe.log` does not echo the compiler path or SHA-256 directly; attribution to `2b9086028a338c2cbd5824808be109268265e40b04f48c02b5881cce9d177e18` is corroborated by timestamps (`stage2-native-build-bs1-strict.log` ended `07:03:19Z`, `fast_probes.log` logged `S2_SHA=2b908602...` at `07:03:36Z`, `cold_scv_probe.log` ran `07:08:12Z–07:09:29Z`, matching `wt-close-vp-stage2-tip/build/scv/snapshots/scv-revision-v2-9dc6a38c5cbb4bb7c57256f25660da97e39e3c5755e6747dcaf69fe184f95a69` mtime `16:09:20 +0900` = `07:09:20Z`) and `doc/08_tracking/evidence/vp_v4_stage2_d657b9ee_2026-12-30.md`.
   - `executed_count=1` for `rcpt_stage2_cold_scv_d657b9ee_20261230` (only Section 2 performed `[scv] cold-init`).

## Why §9 Closure Is Held (Strict Audit)

1. **`seed_interp` scope-selector mismatch (`check-bug-close-evidence.shs` would refuse closure):**
   - `bug_classification.applicability` is `multi_platform`, so `policy=one_eligible` evaluates as `all_required_routes`.
   - Group `seed_interp` requires `host_os=linux`, `host_arch=x86_64`, `stage=seed`, `execution=interpreter`.
   - Existing `text_byte_len_specs` receipts:
     - `wsl_q1_byte_len_cl_20261218`: `environment_id=wsl-ubuntu-p2-x86_64` (fails `host_os=linux` substring check), `execution_mode=native` (fails `execution=interpreter`), `source_sha=ef51cbf6...` (pre-`a7dfacd88e67e`).
     - `rcpt_vpv2_seed_byte_len_20261230`: `environment_id=linux_aarch64` (fails `host_arch=x86_64` substring check), `source_sha=d657b9ee...`.
   - Existing `inventory_refusal_spec` receipts:
     - `wsl_q1_inv_refusal_20261218`: `environment_id=wsl-ubuntu-p2-x86_64` (fails `host_os=linux` substring check), `source_sha=ef51cbf6...` (pre-`a7dfacd88e67e`, which updated `inventory_refusal_reason_spec.spl`).
     - `rcpt_vpv2_seed_inv_refusal_20261230`: `environment_id=linux_aarch64` (fails `host_arch=x86_64` substring check), `source_sha=d657b9ee...`.
2. **Hosted Linux aarch64 Stage-2 does not link `os.kernel.loader.byte_utils`:**
   - `src/os/posix/dynlib.spl` wraps `use os.posix.dylib_async` inside `@when(baremetal or simpleos): ... @else: ... @end` (hosted Linux builds get local stand-ins).
   - `nm /home/yoon/.cache/vp-close-20261230/stage2-d657b9ee/bin/simple` finds `os__smf__provider_loader` and `os__posix__dynlib` (`165` `os__` symbols) and `app__compiler_entrypoint__inventory_events___compiler_inventory_git_events_traced_cost_v1`, but **0** `byte_utils` or `os__kernel__loader__` symbols.
   - Therefore `cold_scv_probe.log` proves the post-`a7dfacd88e67e` aarch64 Stage-2 admits cold SCV start on a clean checkout, but does not by itself verify a free `fn byte_len` coexisting in the Stage-2 link closure alongside `inventory_events.spl`.
3. **Inline provenance gap in raw log:**
   - `cold_scv_probe.log` does not print the compiler path or SHA-256 directly on stdout.

## Required to Close Cleanly Under §9

- Either run `text_byte_len_out_of_scope_free_fn_spec.spl` and `inventory_refusal_reason_spec.spl` on `linux_x86_64` (with `environment_id` containing both `linux` and `x86_64`, `execution_mode=interpreter`, post-`a7dfacd88e67e` `source_sha`), or get an explicit owner review updating the `seed_interp` scope selector to reflect `linux_aarch64` (and clarifying `wsl-ubuntu-p2-x86_64`).
- Explicitly decide whether `blk_r3b_rename_and_stage2_20261225` is satisfied by the post-`a7dfacd88e67e` hosted aarch64 Stage-2 cold SCV probe despite `os.kernel.loader.byte_utils` being `@when(baremetal or simpleos)`-excluded from the hosted link closure (or add a native closure probe / `byte_utils`-included check).
- Close with distinct `close_evidence reproducer=test/01_unit/compiler/text_byte_len_out_of_scope_free_fn_spec.spl prevention=test/01_unit/app/compiler_entrypoint/inventory_refusal_reason_spec.spl` once those items pass.
