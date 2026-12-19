# P4b: cso_03_tui_geometry_dialogs_mouse_spec exceeds a 6 GB cap

Status: VERIFICATION_PENDING (P2)

Diagnostic only (R8, 2026-12-16). Binary sha256 83cbc9d14b6e6f11ab5603dcf24290ae2bb465be7018095bf75de7a01899061f (P4b hand-linked, aarch64). Under MemoryMax=6G the run is terminated "Memory limit exceeded (6144MiB)" (outcome NOT_RUN). Seed passes 4/4 under 8G.
Repro: `<p4b> test test/01_unit/app/llm_caret/cso_03_tui_geometry_dialogs_mouse_spec.spl` in a 6 GB cgroup. Owner rule: whole build/test must fit 6 GB.

**Caveat (coordinator, 2026-12-16):** the binary was hand-linked from reltip 9906f8a2ea2, 5,409 commits behind the pinned tree 4ded55ccda0, and the stdlib is read as source on every run. The "invalid array handle ... ABI mismatch" therefore most likely comes from a stale binary running against newer stdlib source, not from a self-hosted defect in this code. Re-run on an admitted aarch64 Stage 4 (todo 1445 / AC-12) before triaging or fixing; close this record if that run is clean.

## Update (2026-12-19, carbon-lane-d, linux_aarch64)

Root-caused the 2026-12-18 Stage-4 `simple-p4 run test/01_unit/app/llm_caret/cso_03_tui_geometry_dialogs_mouse_spec.spl` `11,749,624 KiB` (11.75 GB) RSS / 120s timeout in case 4 (`overlays the New CLI sessions dialog and host picker cell-exactly over Korean rows at 80x24, 120x40, 160x48`) and landed the fix in `c05bffe58d08613580f1165243a138089c9d80fa`:

- **Primary root cause (`src/compiler/70.backend/backend/interpreter_calls.spl:module_context` & `env.spl`):** `InterpreterBackendImpl.module_context(owner, ctx)` was not cached per `(Environment, owner.name)`. Every cross-module function lookup, call, and struct probe constructed a fresh `EvalContext` class instance with 16 `Dict` fields (`names`, `fn_by_name`, `fn_by_id`, `method_by_key`, `struct_by_name`, `class_by_name`, `scope_owner`, `scope_unbound`, `scope_type_owner`, `scope_type_unbound`, `module_indexes`, `provider_method_by_key`, `provider_method_owner`, `provider_method_collisions`, `fn_owner`, `type_owner`). Under native codegen (`stored_array_copy`), storing those 16 Dict fields triggered 16 `rt_dict_copy` deep copies (~200 KB) onto the no-free native heap on every cross-module transition (~50,000+ cross-module calls in `cso_03` case 4 across `clip_and_pad_cells_v1` -> `text_codepoints` -> `utf8_decode_all`, `codepoint_cells`, `char_from_codepoint`, `text_cell_width`), leaking ~11.75 GB RSS.
- **Fix (`c05bffe58d08613580f1165243a138089c9d80fa`):**
  1. Cached `EvalContext` per `(Environment, owner.name)` in `Environment.module_contexts` (`src/compiler/70.backend/backend/env.spl`, `interpreter.spl`, `interpreter_calls.spl`) with same-module short-circuit, `owner.path` / non-empty `owner.name` isolation (also hardened in `ensure_module_index`), `cache_scope_binding` propagation into cached contexts, and `strict_mem` / `has_jit_dispatch` / `jit_dispatch_id` flag synchronization.
  2. Eliminated the per-codepoint intermediate `[i64]` allocation in `char_from_codepoint` (`src/lib/common/encoding/utf8.spl`) by encoding non-ASCII UTF-8 bytes directly into `[u8]`.

Verification on fresh Dec 19 `linux_aarch64` seed (`/home/yoon/dev/wt-rel100-carbon/cargo-target-w1c/bootstrap/simple`, `sha256=13803b89e794234e1061cb5c211e8244e0a0e25c72c860d10ab4ec55f2d27ca3`) at `c05bffe58d08613580f1165243a138089c9d80fa` under `systemd-run --user --scope -p MemoryMax=6G`:
- `test/01_unit/app/llm_caret/cso_03_tui_geometry_dialogs_mouse_spec.spl`: `4/4` PASS (`341,820 KiB` = `333.8 MiB` max RSS, well under the 6,144 MiB cap; `0` SIGSEGV, `0` invalid-array-handle warnings).
- `test/01_unit/compiler/backend/interpreter_module_context_cache_repro_spec.spl`: `2/2` PASS (`868,376 KiB` max RSS; 2,000 cross-module transitions build only 2 `EvalContext`s).
- `test/01_unit/compiler/backend/interpreter_module_context_cache_prevention_spec.spl`: `3/3` PASS (`823,664 KiB` max RSS).

Transitioned to `verification_pending` awaiting rebuilt `linux_aarch64` Stage-4 P4b `simple` + `essentials/simple_test_runner` incorporating `c05bffe58d08613580f1165243a138089c9d80fa` to replay `cso_03` natively under `MemoryMax=6G`.
