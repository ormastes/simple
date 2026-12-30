# The seed says nothing when `me` and `fn` differ between a trait and its class (2026-12-30)

**Status:** open. Seen with seed fb5428f3 (built 2026-12-30).

```simple
trait Store:
    fn put(value: i64) -> i64

class Box:
    held: i64

impl Store for Box:
    me put(value: i64) -> i64:
        self.held = self.held + value
        self.held

fn use_store(store: Store) -> i64:
    store.put(3)

fn main():
    val box = Box(held: 4)
    print("answer={use_store(box)} held={box.held}")
```

`fn` promises that the method does not change the object, `me` says that it does.

| compiler | answer |
|---|---|
| seed fb5428f3, `simple run` | prints `answer=7 held=7`, no message |
| self-hosted Stage 2, `native-build` | refuses: `incompatible native trait object signature: ... method put: receiver mutability expected=false actual=true` |

With `me put` in the trait both build it and print `answer=7 held=7`.

**What it costs:** a program passes all specs and runs from the seed, and then
no kernel can be built from it with the self-hosted compiler. In SimpleOS, 220
of 828 methods behind the trait `Filesystem` differed; it was found only when an
arm64 kernel was built.

**Where:** `trait_conformance_problems` in
`src/compiler_rust/compiler/src/hir/lower/module_lowering/trait_impl_conformance.rs`
compares missing methods and the number of parameters, not the receiver. The
interpreter (`interpreter_eval.rs`) has the same check twice. The self-hosted
compiler compares it in
`src/compiler/50.mir/_MirLowering/native_trait_registration.spl`.

**Repair:** compare the receiver in both places of the seed, with the wording of
the self-hosted compiler. The library has such differences in its own tests
(for example `test/01_unit/lib/common/ui/ui_scene_ports_v2_spec.spl`), so these
must be corrected first or in the same change.
