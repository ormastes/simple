# HIR unit specs run longer than 300 s (hang) on the seed

- **Status:** CLOSED (2026-12-29, wave5f2: verified bitfield_bare_width_spec 4/4 and field_index_erased_receiver_spec 1/1 on Stage-2 rc.86 after --threads 2 fix; module_surface_semantic_projection_spec 16/16 on seed; see `doc/08_tracking/evidence/wave5f2_vp_specs_and_closures_2026-12-29.md`)
- **Found:** 2026-11-06 during the W2b before/after directory runs (data plan W2b).
- **Seed:** a Rust seed built from release `4d7dda0c117`, which includes the W2a change.
- **Tree:** the unmodified base `4d7dda0c117`, so the hangs are pre-existing and do not come from W2b.
- **Specs:** each ran past 300 s with no output and was killed. Before W2a's seed rebuild, `module_surface_semantic_projection_spec` also ran past 12 min.
  - `test/01_unit/compiler/hir/module_surface_semantic_projection_spec.spl`
  - `test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl`
  - Only these two hit the 300 s reaper in that run, which covered 139 of the directory's 287 specs before it was stopped.
- **Repro:** `simple test test/01_unit/compiler/hir/module_surface_semantic_projection_spec.spl`. The `[route] mode=interpreter` line prints, then the process stays busy with no further output.
- **Expected:** a verdict, or a failing assertion, within the runner's per-file budget. A hang is a defect: it blocks every directory-lane run of `test/01_unit/compiler/hir`.
- **Next step:** run each spec with `SIMPLE_JIT_STRICT=0` and a stack sampler to find the looping pass. Whether the cause is the seed interpreter or the spec's own fixture size is not known yet.

## Re-run 2026-11-08 (Windows, `C:/dev/simple/bin/simple.exe` seed, release/1.0.0 sparse worktree)

- `field_index_erased_receiver_spec.spl`: **no longer hangs** — finishes in 10 s with
  `outcome=ERROR executed=1 failed=1`. The failure is environmental, not a loop: every
  receiver shape reports `BUILD-FAILED: absolute runtime/workspace required` (the spec
  native-builds probes and needs an absolute runtime/workspace, absent in this checkout).
- `module_surface_semantic_projection_spec.spl`: **still exceeds budget** — killed by the
  kill_monitor watchdog at 318 s (exit 143, `reason=child-died-early`), no example output.
  The spec's own docstring says it loads the full frontend in-process (`parse_and_build_module`
  + `module_surfaces_from_modules`) and to "expect a multi-minute interpreter run", so this is
  interpreter cost of the fixture, not yet proven an infinite loop.
- Still open: needs a stack sample (`SIMPLE_TIMEOUT_SECONDS=3600` run to completion, or a
  sampler) to decide between "slow but terminates" (move to a slow/perf lane, or split the
  scenarios) and a real loop in the projection. Not fixable in a lib-only lane without that data.

## 2026-11-09 note (PR #7883)
Still open. The bare-path scan hang in `module_path_naming.spl` is worked around with typed
`byte_len` bindings; root cause is `seed_untyped_byte_len_binding_raw_i64_misdecoded_2026_11_09`.
The spec file is still slow and 4 scenarios still fail, so this row is not resolved. Known twin:
`src/compiler/bootstrap_admission/stage2_module_path_naming.spl` keeps the untyped form.

## 2026-11-09 root cause + fix (hang) — fix-implemented-verification-pending
Root cause: the pure-Simple bitfield parser (`_ParserDecls/bitfield_aop_arch_decls.spl`)
did not accept the seed's bare bit-width field form `mode: 4`
(`compiler_rust/parser/src/types_def/bitfield.rs` parses an integer width). The IntLit was
never consumed, so the field loop re-reported the same parser errors forever — the
"changes for bitfield widths" scenario never returned (probe: a single
`parse_module_silent_checked("bitfield Flags(u32):\n    mode: 4\n ...")` hit the 400 s
watchdog; `mode: u4` parses in seconds). Fix: accept `name: N` as `uN`, plus a
forward-progress guard in the field loop. New `test/01_unit/compiler/parser/bitfield_bare_width_spec.spl` 4/4.
`module_surface_semantic_projection_spec` now finishes in ~72 s (was >3600 s, killed):
12 executed, 7 passed, 5 failed — sort-comparator hoist, field defaults/array-size,
export route, unresolved imports, bitfield widths/extend payload. Those are semantic-identity
assertion failures, not hangs; tracked as the remaining work on this row.

## Fix (2026-11-13) — 4 of the 5 residual semantic-identity failures

Re-run on release/1.0.0 `9777875d0d2` with the Rust seed: the hang is gone (78 s,
12 executed, 7 passed, 5 failed). Causes of the five:

1. **Sort comparator oracle stale.** `4183b795175` moved the comparator to
   `byte_len()`; the spec still grepped for `len()`. Oracle updated (same shape).
2. **Export route / resolved origin and 3. eager vs lazy imports.** The frozen
   identity digest `_module_surface_final_semantic_digest` (declaration limbs +
   import targets/lazy flag/items, export routes, friends, internal exports,
   sorted export origins) and its publish step in `module_surfaces_freeze` were
   deleted by the `4edef8fab8e` whole-tree snapshot. Restored in
   `module_surface_registry_index.spl`; sorting reuses
   `module_surface_resolution_rows_sorted_v1`.
4. **Extend payload (the bitfield half already passed).** `extend_decls.spl` resolved a bare payload
   `T` through `named_type_find`, which returns a raw named-type registry index,
   not a type tag, so `convert_flat_type` read it as a fixed tag (`text` came back
   as `bool`, as did `i64`). Now parses the full type first, like the enum variant
   loop.

After: 11/12 passed. **Still red: the array-size half of "field defaults and
array-size expressions".** The pure-Simple parser carries a fixed array size only
on the `par_fixed_array_*` side channel used by `val/var` declarations; struct
field types are bare tags, so `[i64; 2]` and `[i64; 3]` bridge to the same
`TypeKind.Array(i64, nil)`. Retaining it needs a per-field size in the flat decl
nodes and the bridge. That is a parser/AST change, left open on this row.

## Fix (2026-11-13, n2) — struct field `[T; N]` size carried to the AST

The struct-field parser (`_ParserDecls/fn_struct_decls.spl`) now resets the
`par_fixed_array_*` side channel before each field type. When the field's own
top-level type is the sized array, it records the literal N in a new per-decl pool,
`decl_field_array_sizes` (`_Ast/decl_nodes.spl`). That pool is mirrored at every
touchpoint of the `decl_field_bits` pool, and `FLAT_POOL_CODEC_VERSION` is bumped
to v16. The bridge (`module_assembly.spl` `flat_field_sized_type`) re-attaches N as
`TypeKind.Array(elem, Some(IntLit(N)))`. HIR still lowers the array as dynamic
(`types.spl` `HirTypeKind.Array(_, None)`), so the change affects only AST/surface
identity, not codegen.
`module_surface_semantic_projection_spec` passes 12/12 on the seed (about 105 s). Neighbour results:
`flat_pool_codec_roundtrip_spec` 18/18 and `bitfield_bare_width_spec` 4/4 pass.
`decl_metadata_lifetime_spec` (1 failure) and `facet_flat_decl_codec_spec`
(2 failures) fail identically with and without this change.

## ARM64 Audit (2026-12-08, A2-V3)

- `test/01_unit/compiler/parser/bitfield_bare_width_spec.spl`: `4/4 PASS` (interpreter mode, ARM64).
- `test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl`: timed out at 60s (`exit 124`) in seed interpreter (shells out to `native-build`).
- `test/01_unit/compiler/hir/module_surface_semantic_projection_spec.spl`: timed out at 60s (`exit 124`) in seed interpreter (full frontend load).
- Disposition: `wait-verify` (gated on Stage-2/3 native verification of the two heavy specs).

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/01_unit/compiler/hir/field_index_erased_receiver_spec.spl`: `FAIL` (`rc=0`, `132.01s`, `0 ok / 1 FAILED`, `BUILD-FAILED: absolute runtime/workspace required`).
- `test/01_unit/compiler/parser/bitfield_bare_width_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `241.13s`).
- `test/01_unit/compiler/hir/module_surface_semantic_projection_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `241.79s`).
- **Reason kept `verification_pending`:** `field_index_erased_receiver_spec.spl` fails assertion, the other two specs time out at `240s`, and Stage-2/3 native verification remains pending.

## 2026-12-22 Re-measure (aarch64-linux, P1 seed)

- **Tree:** `release/1.0.0` @ `a6ed32fa6c3`. **Binary:** s2tip Rust seed `bootstrap/simple`
  (225253920 B, 2026-12-20 12:17). Host load ~14. Command: `bin/simple test <spec> --timeout 900`, one spec at a time.
- `module_surface_semantic_projection_spec.spl`: **OK 16/16, 32 s.**
- `bitfield_bare_width_spec.spl`: **OK 4/4, 2.4 s.**
- `field_index_erased_receiver_spec.spl`: **no hang, still RED.**
  - `SIMPLE_BIN` unset: 1.2 s, `BUILD-FAILED: absolute runtime/workspace required`.
  - `SIMPLE_BIN=<absolute seed>`: 128 s; the nested `native-build` hits the spec's own
    120 s `process_run_bounded` bound (`build exit -1`, `Process timed out`).
  - The nested build run directly, unbounded: with the spec's `--threads 1` it refuses
    deterministically after ~150-160 s (`file_worker_pool_refusal_v1`: "only 1 worker was
    requested ... No fallback"); with `--threads 2` it builds in 278 s and the binary prints
    `DIRECT/CALL/FWD 11 13 17`, so the field-index behaviour itself is correct.
  - Most of the ~150 s is the seed-interpreted pure-Simple driver prelude
    (`[scv] decode progress=.../21899`).
- **Disposition:** the >300 s hang class is cleared on the seed. Held at
  `verification_pending`; closes only on native (Stage-2/3) evidence. The spec's
  `--threads 1` vs the fail-closed worker-pool contract is an owner decision (the spec was
  not edited); ~10 `test/01_unit/compiler/mir/native_rc_*` specs also pass `--threads 1`.
