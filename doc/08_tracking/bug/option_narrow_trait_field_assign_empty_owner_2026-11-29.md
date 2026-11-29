# Native MIR loses Option refinement at a trait field assignment

**Status (2026-11-29): MIR lowering fixed** (`coerce_native_trait_narrowed_option`, see "Compiler fix" below). Engine2D still extracts the guarded payload explicitly (`active.unwrap()`, #12682); that workaround can be removed once a rebuilt compiler is deployed. Remaining gap: an UNGUARDED assignment is not rejected at compile time (see below).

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

### Fix

When the declared source type is `Optional(inner)` and `inner` is a
class/struct (or the expected trait itself), unwrap with `rt_unwrap_or_trap`
(fail closed: a None aborts with `.unwrap() called on None` instead of
building a trait object over a None word), type the payload `inner`, and
convert that (`coerce_native_trait_narrowed_option`).

### Evidence

Fixtures under `test/01_unit/compiler/codegen/fixtures/option_narrow_var_trait_field_*.spl`.

| binary | case | before fix | after fix |
|---|---|---|---|
| P3a `/home/yoon/dev/p3p3-lane-20261128/build/phase3-a/simple` (sha256 `480241e1fa8d2528…`) | var, val | FAIL `missing native trait implementation: …::Backend for ` | not re-run: P3a is a built binary and needs a rebuild to carry the fix |
| seed `~/.cache/cargo-target-wr-seed1126b/release/simple` (sha256 `fb80903917d6d5f5…`), `SIMPLE_BOOTSTRAP=1 native-build` (runs the pure-Simple MIR lowering from the checkout) | var | FAIL, same message | build rc=0, prints `r=7` |
| same seed | val | — | `r=7` |
| same seed | trait_opt (`Trait?` source) | — | `r=8` |
| same seed | none_traps (unguarded None) | — | aborts `.unwrap() called on None` |

Specs: `test/01_unit/compiler/option_narrow_trait_field_assign_spec.spl`
(interpreter contract, 3/3) and
`test/01_unit/compiler/codegen/option_narrow_trait_field_native_spec.spl`
(native-build in a child process; `SIMPLE_SPEC_COMPILER`, seed needs
`SIMPLE_BOOTSTRAP=1`).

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
