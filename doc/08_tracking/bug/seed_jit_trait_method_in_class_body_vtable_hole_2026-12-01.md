# Seed JIT core-dumps when an abstract trait method lives only in the class body

- Status: fixed in the Rust seed (HIR lowering), branch `work/seed-jit-trait-class-body-20261201`
- Found by: seed JIT blockers lane (PR #13332), desktop-shell bug doc
  `desktop_shell_jit_lowering_blockers_2026-12-01.md`
- Spec: `test/01_unit/compiler/driver/jit_trait_class_body_method_spec.spl`
- Fixtures: `test/fixtures/jit_trait_class_body_method/{class_body,in_impl,split}`

## Symptom

```
trait Back:
    fn get_px() -> i64
    fn tag() -> i64
class A:
    v: i64
    fn get_px() -> i64: self.v + 1      # class body, NOT the impl
impl Back for A:
    fn tag() -> i64: 7
fn use_back(b: Back) -> i64: b.get_px()
```

Deployed seed (sha256 `db800f2d82523104`): `SIMPLE_EXECUTION_MODE=jit` exits
139 (SIGSEGV) on `use_back(a)`, single-file and three-file (trait / class+impl /
caller) alike. `SIMPLE_EXECUTION_MODE=interpret` exits 1 with
`semantic: type `A` does not implement required method `get_px` from trait `Back``.

## Language rule

A class-body (or inherent `impl Type:`) method is not a trait implementation.
Both the interpreter (`interpreter_eval.rs`, impl registration) and the
self-hosted checker (`src/compiler/25.traits/trait_impl.spl`) require every
abstract trait method inside the `impl Trait for Type:` block.

## Root cause

`lower_impl_block` (`hir/lower/module_lowering/module_pass.rs`) published a
`HirImpl` whose `methods` map held only the impl-block methods plus inherited
defaults. MIR (`lowering_core.rs`, vtable_impls) indexes vtables by canonical
slot and leaves a `None` where the impl has no entry; the JIT dispatched
through that hole.

## Fix

`hir/lower/module_lowering/trait_impl_conformance.rs`: after the trait is
resolved for an impl, reject any abstract method missing from the impl block
with the interpreter's exact message (`LowerError::TraitConformance`). Same
rule as the interpreter: defaults are not required, and the impl conforms if
ANY same-named trait declaration is satisfied. Arity is out of scope.

## Existing violators (deploy gate)

Confirmed with the interpreter on the deployed seed (each already fails to
load there); with the new seed they also fail JIT / native lowering:

- `src/os/services/fat32/fat32_filesystem_ops.spl` `Fat32Driver` — `stat_no_follow`, `readlink` (`Filesystem`)
- `src/os/apps/coreutils/checksum_vfs_adapter.spl` `ChecksumProcessFilesystem` — `stat_no_follow`, `readlink`
- `src/os/apps/coreutils/grep_vfs_adapter.spl` `GrepProcessFilesystem` — `stat_no_follow`, `readlink`
- `src/os/services/nvfs/driver/fs_driver_impl.spl` `NvfsDriver` — `opendir` (`FsDriver`)
- `src/os/services/nvfs/posix/fs_driver_impl.spl` `NvfsPosixDriver` — `opendir`
- `src/lib/gc_async_mut/gpu/engine3d/backend_metal_ext.spl` `MetalBackend3D` — bind-group methods (`Engine3DExtended`)
- Added by review (2026-12-01): `DevFs`, `ProcFs`, `WinVfsDriver`, `GcTorchOps`; the trait-conformance lane fixes all ten.

These need real implementations (owner call), not a seed workaround. Census
method: an awk scan for top-level impls missing abstract methods, each lead
confirmed by importing the module under `SIMPLE_EXECUTION_MODE=interpret`;
the scan skips nested/multi-line declarations, so it is a lower bound.

## Companion fix in the same seed: second trait through the first vtable

Bug doc: `seed_jit_second_trait_dispatches_through_first_vtable_2026-12-01.md`
(PR #13390, branch `work/pixel-buffer-capability-trait-20261201`). An object's
header holds only its FIRST impl's vtable, and `MethodCallVirtual` carried only
a slot, so a call through any other trait indexed the wrong table (silent wrong
values, e.g. `viap=2077` instead of 555004).

Fix: `MethodCallVirtual.trait_name` (the `trait_infos` key from
`find_trait_for_method_on_receiver` / the declared dispatch);
`emit_vtable_data_objects` records, per trait, `(header table, this trait's
table)` for every struct whose header table differs;
`redirect_to_trait_vtable` (`codegen/instr/closures_structs.rs`) swaps the
loaded header before indexing. Header layout and first-wins header unchanged;
traits that are every implementor's header table emit no extra code.

Not fixed: the LLVM backend (`codegen/llvm/functions.rs`, ignores
`trait_name`), and per-unit native builds where a struct's impls are split
across units (the redirect only sees tables in the same module).

## Evidence (2026-12-01)

| spec | deployed seed `34aaa3af2bf15f7a` | staged seed `b71aa5634bc1117e` |
|---|---|---|
| jit_trait_class_body_method_spec | 2/4 (JIT rc 139 x2) | 4/4 |
| jit_two_trait_vtable_spec | 1/3 (`viap=2077`) | 3/3 |
| jit_block_array_release_spec | 35/35 | 35/35 |
| jit_block_array_release_s2_spec | 22/22 | 22/22 |
| jit_block_array_release_s3_spec | 31/31 | 31/31 |
| jit_nested_enum_pattern_co_compiled_spec | 2/2 | 2/2 |
| jit_blind_field_vtable_header_spec | 2/2 | 2/2 |

Staged seed: `/home/yoon/.cache/seed-stage-jittrait/simple`, features
`vulkan,cuda`, built on release `2ad46e28c32` (includes #13332). Full `simple-compiler --lib`: 5403 passed, 16 failed. Fifteen of those also fail with the conformance check disabled; the sixteenth, `seed_builtin_discriminants_are_the_declared_ordinal`, fails only in the full parallel run and passes alone. Rust: `trait_impl_conformance::tests` 4/4,
`test_cranelift_jit_second_trait_dispatches_through_its_own_vtable` red
(`run_ap` 3325 vs 555049) then green; 25 vtable/trait tests pass.
`test_cranelift_jit_vtable_dispatch_partial_impl_compaction` now uses a default
middle method (its old source is invalid under the conformance rule).

## Tracked gaps (todo_db 590-594)

- 590: the LLVM backend ignores `MethodCallVirtual.trait_name`.
- 591: the redirect sees only tables in the same module, so per-unit native split impls are still affected.
- 592: Fix 1 does not match the interpreter on arity, or on reporting against the closest same-named candidate.
- 593: when another same-named trait is satisfied, the check returns Ok, but lowering keeps the unsatisfied selected trait, so a vtable hole can survive.
- 594: the compare chain is a per-call cost (see below).

## Perf: hot second-trait dispatch (2026-12-01)

The benchmark makes 30M trivial calls through `PxBuf`, which is the second trait of 3 classes (one redirect chain of 3 compares). JIT, under the gpu-perf flock, run order alternated, 3 runs. Old seed `34aaa3af2bf15f7a` (it dispatches through the WRONG table, but does the same amount of work); new seed `b71aa5634bc1117e`.

| run | old second / first (us) | new second / first (us) |
|---|---|---|
| 1 (old first) | 184413 / 192177 | 210838 / 116735 |
| 2 (new first) | 182501 / 122341 | 217460 / 108004 |
| 3 (old first) | 115495 / 116239 | 249625 / 124045 |

Median for the second trait: 217 ms new vs 183 ms old, about +1 to 3 ns per call. On the new seed a second-trait call is about 1.8x a first-trait call. The host was loaded and the numbers are noisy. First-trait calls are unchanged. Tracked as todo 594.
