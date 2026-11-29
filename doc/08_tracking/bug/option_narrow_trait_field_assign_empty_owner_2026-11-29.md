# Native MIR loses Option refinement at a trait field assignment

The compiler issue remains open. Engine2D extracts the guarded payload explicitly.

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
