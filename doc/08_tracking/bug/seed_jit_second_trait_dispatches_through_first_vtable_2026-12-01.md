# Bug: seed JIT dispatches a class's SECOND trait through its FIRST trait's vtable (2026-12-01)

Status: OPEN (compiler). Severity: P1 — silent wrong result, no diagnostic.
Seed: `bin/local/simple` sha256 `db800f2d82523104` (vulkan,cuda), base
`origin/release/1.0.0` `5cdbf19f94d`.

## Repro

```
trait PxBuf:
    fn pmarker() -> i32
    fn pcount() -> i32

trait Back:
    fn width() -> i32
    fn height() -> i32

class A:
    w: i32
    pixels: [u32]

impl Back for A:
    fn width() -> i32: self.w
    fn height() -> i32: 77

impl PxBuf for A:
    fn pmarker() -> i32: 555
    fn pcount() -> i32: self.pixels.len().to_i32()

fn viap(p: PxBuf) -> i32: p.pmarker() * 1000 + p.pcount()
fn viab(b: Back) -> i32: b.width() * 1000 + b.height()
# A(w: 2, pixels: [1,2,3,4])
```

| lane | `viab` | `viap` |
|---|---|---|
| interpreter | 2077 | 555004 |
| seed JIT (`SIMPLE_JIT_SPEC_ENTRY=1 ... run`) | 2077 | **2077** (want 555004) |

With `PxBuf` returning `[u32]` from slot 0 the JIT reads `width()`'s `i32` as
an array (length 0), and a later call core-dumped.

## Cause

`emit_vtable_data_objects` (`src/compiler_rust/compiler/src/codegen/common_backend.rs`
~2985) keeps ONE vtable per struct name — `vtable_data_ids.entry(struct_name)
.or_insert(data_id)`, "first registration wins" — and `compile_struct_init`
writes that single pointer at object offset 0. `compile_method_call_virtual`
(`codegen/instr/closures_structs.rs:3619`) then indexes `vtable[slot]` with the
slot of whichever trait the receiver is typed as. For any trait other than the
first one implemented, the slot indexes the wrong table.

The first-wins rule was a deliberate fix for Engine2D (`RenderBackend` before
`Engine2DExtended`, bug `simpleos_native_build_field_defaults_and_boxed_trait_dispatch_2026-07-16`);
it hides the general case instead of fixing it. A real fix needs per-(struct,
trait) vtables with the trait-object carrying the right table (fat pointer or
per-trait header word), or a refusal at the trait-object coercion site.

## Affected today

Every class that implements `CompositorBackend` AND `CompositorGlassCapable`
(`BrowserCompositorBackend`, `HostedCocoaBackend`, `HostedCompositorBackend`):
`as_glass_capable()` returns `self` as a `CompositorGlassCapable`, whose
dispatch under the JIT goes through the `CompositorBackend` vtable.

## Workaround used

`work/pixel-buffer-capability-trait-20261201` (pixel-buffer capability): the
new `CompositorPixelBuffer` trait is implemented by small adapter classes that
implement ONLY that trait and hold the backend (composition), so no class
carries two dispatched traits.
