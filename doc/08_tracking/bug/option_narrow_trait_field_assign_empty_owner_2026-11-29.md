# Native MIR loses Option refinement at a trait field assignment

**Status: VERIFICATION-PENDING (2026-12-05) — .is_none()/.is_some() narrowing added (narrowing.spl _analyze_option_probe_call) plus mandatory E-OPTION-UNGUARDED-ASSIGN (inference_control.spl check_unguarded_option_assign; hir_typecheck_consumer_v1.spl); verified via HmInferContext specs on seed interpreter, no current native binary; seed equivalent and var/field/call values are todo 907. Previous: OPEN (2026-11-29) — workaround-level fix; static rejection of unguarded T?→T needs `.is_none()` narrowing in 35.semantics/narrowing.spl:126-146 + mandatory error class in hir_typecheck_consumer_v1.spl:33,135.** The native MIR lowering of `slot = opt` assignment STATEMENTS now unwraps fail-closed (`coerce_native_trait_assignment_statement`, see "Compiler fix" below); every other conversion site is unchanged. Engine2D keeps its explicit `active.unwrap()` (#12682) until a rebuilt compiler is deployed.

The Linux ARM64 self-hosted LLVM producer fails to lower a guarded Option local assigned to a non-optional trait field. A `val` and a `var` alias both reproduce the failure. Calling `is_none()` before returning reproduces the Engine2D case. Comparing the immutable local with `nil` also reproduces the failure and exercises a documented guard. [Flow-sensitive narrowing design](../../05_design/language/type_system/flow_sensitive_narrowing_design.md)

```simple
trait Backend:
    fn tag() -> i64

class VkBackend:
    tag_value: i64

impl Backend for VkBackend:
    fn tag() -> i64:
        self.tag_value

class Engine:
    backend: Backend
    vk: VkBackend?

    me swap() -> i64:
        val active = self.vk
        if active == nil:
            return -1
        var parent = active
        self.vk = Some(parent)
        self.backend = parent
        self.backend.tag()

fn main() -> i64:
    val backend = VkBackend(tag_value: 7)
    var engine = Engine(backend: backend, vk: Some(backend))
    val result = engine.swap()
    print "r={result}"
    0
```

Build the fixture with `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 <self-hosted-simple> native-build <fixture> --threads=1 -o <output>`. Native MIR reports `missing native trait implementation: <module>::Backend for ` with an empty concrete owner. The conversion sees the Option type at the sink and does not have a refined payload type.

With `var parent = active.unwrap()` after the early return, the native fixture builds and prints `r=7`. A `None` input takes the early return and prints `r=-1`. These focused ARM64 checks used the frozen self-hosted Phase 3a compiler whose executable SHA-256 begins `480241e1fa8d2528`.

A compiler fix must apply the payload conversion where the guard proves presence and retain rejection for an unguarded assignment. Its regressions should cover both immutable and mutable aliases, intervening writes, and control-flow joins. The interpreter cases in `test/01_unit/compiler/option_narrowing_var_binding_spec.spl` already exercise related shapes.

## Compiler fix (2026-11-29)

### Cause

Not `var` vs `val` — both fail. The engine2d `val` sibling compiled only
because it never assigns the trait field. The checker does not narrow (the
binding's HIR type stays `VkB?`) yet admits the assignment, and
`coerce_native_trait_object` (non-optional expected path) only derives a
concrete owner from a `Named` source type, so an `Optional(Named)` source
searched implementations with concrete owner `""`.

### Fix (workaround level)

Scoped to assignment STATEMENTS only (`x = v` and `obj.f = v`, the two
`coerce_native_trait_assignment_statement` call sites in
`src/compiler/50.mir/mir_lowering_stmts.spl`). Call arguments, return tails,
let-inits, constructor fields and consts keep the plain conversion and still
reject an Option source. When the declared source type is `Optional(inner)`
and `inner` is a class/struct or the expected trait itself, the payload is
taken with `rt_unwrap_or_trap`. That is fail closed: a None aborts with
`.unwrap() called on None`. The payload is typed `inner`; a `Trait?` payload
is bitcast to `native_trait_object_type()`. It then goes through the normal
`coerce_native_trait_assignment` (`native_trait_unwrap_option_payload`).

### Evidence

Fixtures: `test/01_unit/compiler/codegen/fixtures/option_narrow_var_trait_field_<case>.spl`.
Binary: seed `~/.cache/cargo-target-wr-seed1126b/release/simple` (sha256
`fb80903917d6d5f5…`), `SIMPLE_BOOTSTRAP=1 native-build`. This seed runs the
pure-Simple MIR lowering from the checkout. Each run is capped at 8 GB.

| case | before fix | after fix (head with assignment-only gate) |
|---|---|---|
| var | FAIL `missing native trait implementation: …::Backend for ` (P3a sha256 `480241e1fa8d2528…` and seed) | build 0, run 0, `r=7` |
| val | FAIL, same message (P3a) | build 0, run 0, `r=7` |
| trait_opt (`Trait?` place) | — | build 0, run 0, `r=8` |
| trait_opt_call (`Trait?` non-place call result, bitcast path) | — | build 0, run 0, `r=9` |
| none_traps (unguarded None) | — | build 0, run 134, stderr `simple runtime: .unwrap() called on None` |
| call_arg_rejected (`VkB?` as a `Backend` call arg) | FAIL | still FAILS with the same message: the scope stays assignment-only |

P3a was not re-run after the fix; it needs a rebuild.
`test/01_unit/compiler/codegen/option_narrow_trait_field_native_spec.spl` encodes
these cases (child `native-build`, set `SIMPLE_SPEC_COMPILER`). It has not been
run end to end: the seed `test` runner timed out at 1800 s before the spec body.
`test/01_unit/compiler/option_narrow_trait_field_assign_spec.spl` runs on the
interpreter (3/3) and does NOT reach this MIR code.

### Remaining gap: unguarded assignment

MIR lowering has no guard facts (flow narrowing lives in
`src/compiler/35.semantics/narrowing.spl`, consumed by `30.types`), so the
conversion cannot tell a guarded alias from an unguarded one. The existing MIR
precedent (`narrow_optional_text_receiver`) also unwraps by type alone. An
unguarded `slot = opt` therefore now COMPILES and aborts at runtime on None
(fixture `option_narrow_var_trait_field_none_traps.spl`). Before this fix it
failed to compile, but only by accident, with the empty-owner message.
Rejecting it statically belongs in the type checker's assignment check and is
still open.

TODO(option-narrow-static-reject, partial 2026-12-05, see todo 907): teach `.is_none()` / `== nil` early-return
narrowing in `src/compiler/35.semantics/narrowing.spl:126-146` and make the
unguarded `T?` -> `T` assignment a mandatory error class in
`hir_typecheck_consumer_v1.spl:33,135`; then drop the MIR unwrap and the
Engine2D `active.unwrap()` workarounds.

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/01_unit/compiler/option_narrow_trait_field_assign_spec.spl`: `FAIL` (`rc=1`, `136.29s`, `Interpret error: unresolved method call: is_none (receiver kind option) at test/01_unit/compiler/option_narrow_trait_field_assign_spec.spl:39:12`).
- `test/01_unit/compiler/option_narrowing_var_binding_spec.spl`: `FAIL` (`rc=1`, `136.30s`, `Interpret error: unresolved method call: is_none (receiver kind option) at test/01_unit/compiler/option_narrowing_var_binding_spec.spl:90:8`).
- `test/01_unit/compiler/codegen/option_narrow_trait_field_native_spec.spl`: `FAIL` (`rc=1`, `131.10s`, `Interpret error: indexing requires an array`).
- **Reason kept `verification_pending`:** All 3 specs fail on Stage-4 Windows `simple.exe run`, and post-rc-74 native binary verification + retirement of workarounds remain pending.

## 2026-12-18 TODO 907 item 3 — workaround retirement (`work/todo-907-option-narrow-trait`)

With item 2 landed (`E-OPTION-UNGUARDED-ASSIGN` is a mandatory error even under
Advisory, `80.driver/hir_typecheck_consumer_v1.spl:option_shape_severity_verdict_v1`),
every unnarrowed `T? -> T` assignment is rejected statically, so any Optional
source that still reaches the native MIR assignment conversion is a
flow-narrowed `val` (runtime-guaranteed Some). Item 3 retires the two remaining
workarounds:

- `native_trait_unwrap_option_payload`
  (`src/compiler/50.mir/_MirLowering/native_trait_conversion.spl`) now takes the
  payload with the proof-based `rt_unwrap_or_self` (the accessor the
  optional-trait split path already uses for proven-present words) instead of
  the workaround-level fail-closed `rt_unwrap_or_trap`. The two
  `coerce_native_trait_assignment_statement` call sites in
  `mir_lowering_stmts.spl` are unchanged.
- All nine `active.unwrap()` sites in
  `src/lib/gc_async_mut/gpu/engine2d/engine.spl` are dominated by an
  `active.is_none()` guard (early return or else branch), so `active` is a
  narrowed val: each now binds the payload directly (`val cuda = active`, …)
  with a `todo 907` comment. No site needed a new runtime guard; none can
  genuinely be None at the binding.

Spec updates (`test/01_unit/compiler/codegen/option_narrow_trait_field_native_spec.spl`):
the stale `none_traps` expectation (build succeeds, then traps) is replaced by
the item-2 static rejection (build fails with `E-OPTION-UNGUARDED-ASSIGN`), and
a new `guarded_none` fixture exercises the runtime None early-return path
(`r=-1`) through the `rt_unwrap_or_self` payload take. Not run locally: no
runnable Simple runtime on the authoring host; CI runs the native spec.

## Evidence from the rc.71 Windows binary (2026-12-22)

`simple.exe` of rc-1.0.0-rc.71 (sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f)
fails on `src/lib/gc_async_mut/gpu/engine2d/engine.spl` in MIR with `fatal_count=2`,
first `missing native trait implementation: lib.gc_async_mut.gpu.engine2d.backend::RenderBackend for `
and an empty type name. Two places store a guarded `val x = self.<backend>` into the
trait field: lines 2349/2356 and 4518/4523.

This does not show that the fix is wrong. The binary does not contain the text
"native narrowed optional trait conversion lacks payload", which 70037d6123bec
(2026-11-29) added with the fix, while the other complete texts of that source file
are in it. The source taken for rc.71 until now, 8d226d6a95bd, does have the text, so
the binary was most likely built from older source. It carries no commit stamp;
`--version` prints `Simple v1.0.0-rc.1`.

`active.unwrap()` after the guard works on that binary: a native probe with a class,
a trait field and `var` and `val` bindings gave 8, 9, 22 and 24 as expected, and a
None input took the early return and kept the old backend. Field reads, a mutating
method call and the store back into the optional field were also right without the
unwrap; only the store into the trait field needs it.
