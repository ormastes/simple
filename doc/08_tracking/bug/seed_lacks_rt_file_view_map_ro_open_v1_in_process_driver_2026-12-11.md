# Deployed Rust seed lacks extern `rt_file_view_map_ro_open_v1`: in-process driver runs abort (2026-12-11)

**Status:** verification_pending. **Severity:** P2. **Area:** seed / runtime deploy. **Host:** aarch64 Linux (x86_64 Dec 11 seed verified; aarch64 deployed `bin/local/simple` re-verify pending).

## Observation

Seed `bin/simple -> /home/yoon/dev/simple/bin/local/simple` (ELF aarch64,
55,214,880 B, built 2026-12-07 14:41, sha256:c51f041049ac5486). `strings` finds
0 occurrences of `rt_file_view_map_ro_open_v1`. Seed source binds it at
`src/compiler_rust/compiler/src/interpreter_extern/cache_host.rs:419`, added by
`6e62330f4a3` (2026-12-08), one day after the deploy.

At release tip `fd1e1692036`, a spec that calls `interpret_file` in-process
aborts with an uncatchable interpreter error. This was measured on a source with
no manifest row and on a source with an admitted cached SMF:

```
semantic: src/lib/nogc_sync_mut/io/read_only_file_view.spl:299:20: ...
unknown extern function: rt_file_view_map_ro_open_v1
```

The frames did not print (`SIMPLE_DEBUG_FIELD_ACCESS=1` added nothing). The
calling site is therefore inferred: the only `read_only_file_view_map_ro_open_v1`
users in `src/compiler` are the FPT1 frozen-provider bridge
(`driver_frozen_provider_bridge_v1.spl:1517/1566`). That bridge has a fallback for
a *returned* mapping error. On this seed the extern call throws, so the fallback
never runs.

## Not caused by #16067

The plain no-row interpret aborts the same way. The seed CLI does not consult the
SMF cache. With an admitted row for a source that prints a marker and returns 7,
both `bin/simple <f>` and `bin/simple run <f>` printed the marker and exited 7.
strace showed 0 opens of `build/smf/manifest.sdn`.

## Related: self-hosted binary failed the run on an admitted-but-unloadable SMF (fixed forward)

The stage2-admitted self-hosted binary
(`/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`,
built from `8a7484785a2`, which predates #16067) does take the cached route on
the same row: `[interp] Loading pre-compiled SMF`, 1 manifest open. It then exited
1 with `SMF execution failed: Failed to load SMF: build/smf/sub4cli.smf` instead
of running the source.

`try_load_smf_cached` now treats a pre-execution failure as a miss
(`smf_cached_result_falls_back_v1`, spec
`test/01_unit/compiler/80.driver/smf_cached_load_failure_fallback_spec.spl`).
Pre-execution failures are an executor load error or a CodegenError. The fix
reaches binaries only after a rebuild.

## Unblock

Redeploy the seed from a tree containing `6e62330f4a3`.

## 2026-12-18 Verification Update (x86_64 Dec 11 seed)

- **Tip source check:** `rt_file_view_map_ro_open_v1` and all 6 sibling `rt_file_view_map_ro_*_v1` externs are registered in `src/compiler_rust/compiler/src/interpreter_extern/cache_host.rs` (`SUPPORTED` + `dispatch` lines 159, 419-456) and routed via `src/compiler_rust/compiler/src/interpreter_extern/mod.rs:4183-4185`; `src/lib/nogc_sync_mut/io/read_only_file_view.spl:299` invokes it cleanly.
- **x86_64 Dec 11 seed check:** Tested `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (`ba39f22f819bc6659239f877e03f82a962b04fe6`, sha256 `d99f98ab558214aa45ff744ea7b945db997c91c5e7de6ebf788c93d21c133bab`). `read_only_file_view_map_ro_spec.spl` (3/3), `driver_frozen_provider_bridge_spec.spl` (2/2), `rb_load_cached_admission_spec.spl` (8/8), and `smf_generate_and_record_real_compile_spec.spl` (3/3) all pass.
- **Cached SMF `smf_exec` dispatch fix:** Testing in-process `interpret_file` with an admitted cached SMF row hit a dispatch gap in `src/compiler/80.driver/driver_orchestration.spl`: `compile_mode_text == "smf_exec"` ran frontend `load_sources_impl()`/`stage_parse()` on the `.smf` path (failing with `ParseError`: `native entry source not found: ` after 437s) instead of dispatching directly to `dispatch_phase5_mode_v1` -> `execute_smf()`. Added early `smf_exec` dispatch in `driver_orchestration.spl` and empty-`input_files` guard in `src/compiler/80.driver/driver_pipeline_execution.spl:execute_smf`.
- **SPipe specs (RED -> GREEN on x86_64 Dec 11 seed):**
  - Reproducer: `test/01_unit/compiler/80.driver/seed_file_view_map_ro_in_process_interpret_spec.spl` — failed RED (`ParseError` / 900s timeout) before `smf_exec` dispatch fix; passed GREEN 4/4 (43s) after fix (exercises `read_only_file_view_map_ro_open_v1`, uncached `interpret_file`, admitted cached-SMF `interpret_file` fallback, and missing/invalid source rejection).
  - Prevention: `test/01_unit/compiler/80.driver/seed_file_view_map_ro_dispatch_prevention_spec.spl` — passed 3/3 (21.6s; verifies `cache_host.rs`/`mod.rs`/`driver_orchestration.spl` contracts, `rt_file_view_map_ro_open_v1(-1) == -1`, directory/missing/escape errors, and FPT1 mapped/tampered handling).
- **Pending for `fixed`:** `bin/local/simple` on `aarch64 Linux` (the deployed binary reported in this bug) is not present on this `x86_64` lane; holding at `verification_pending` until verified on a rebuilt/redeployed `aarch64` seed (`>= 6e62330f4a3`).
