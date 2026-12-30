# Seed JIT: `C.from_iter(self)` in a trait default leaves `array_dot_from_iter` unresolved

```simple
trait IterLike:
    type Item
    me next() -> Option<Self.Item>
    fn collect<C: FromIterLike<Self.Item>>(self) -> C:
        return C.from_iter(self)

trait FromIterLike<T>:
    fn from_iter<I: IterLike<Item=T>>(iter: I) -> Self

struct One:
    n: i64

impl IterLike for One:
    type Item = i64
    me next() -> Option<Self.Item>:
        return None

fn main():
    print "ok"
```

`SIMPLE_JIT_STRICT_ALL=1 simple run t.spl` stops:
`SIMPLE_JIT_STRICT: unresolved external symbol 'array_dot_from_iter'`.
`SIMPLE_EXECUTION_MODE=interpreter` prints `ok`.

## Resolution (2026-12-30, Wave 5F-52)

- **Status:** `closed` (`fixed`) on `linux-x86_64`.
- **Root cause:** `MirLowerer::lower_module` in `src/compiler_rust/compiler/src/mir/lower/lowering_core.rs` lowered unspecialized generic trait default templates (containing `HirExprKind::TypeParamStaticCall`, such as `C.from_iter(self)`) into MIR with the dangling fallback call `array.from_iter` (`array_dot_from_iter`) and placed them in `module.vtable_impls`, rooting them against reachability pruning.
- **Fix:** `MirLowerer::unspecialized_template_fns` (`hir_func_has_unresolved_type_param_static_call`) omits unspecialized template bodies from `module.functions` and leaves their vtable slots empty (`None`) while keeping them in `hir_functions_by_name` for `$__spec_*` specialization.
- **Evidence:** `doc/08_tracking/evidence/wave5f52_seed_jit_fromiter_externval_2026-12-30.md`.
- **Specs:** `test/01_unit/compiler/jit/jit_generic_trait_static_from_iter_repro_spec.spl` (2/2 PASS), `test/01_unit/compiler/jit/jit_generic_trait_static_from_iter_prevention_spec.spl` (2/2 PASS), and `jit_extern_native_link_tests` (18/18 PASS).
