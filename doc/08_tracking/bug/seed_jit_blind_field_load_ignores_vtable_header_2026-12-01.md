# Bug: seed JIT receiver-blind field load ignores the vtable header (2026-12-01)

Status: FIXED 2026-12-01 (fail closed) in the seed source (branch
`work/seed-jit-gui-callers-20261201`).

## Symptom (silent wrong value)

`test/fixtures/jit_blind_field_vtable_header/main.spl`:

```
trait ZqSized:
    fn zq_size() -> i64
class ZqBox:
    zq_id: i64
    zq_wide: i64
impl ZqSized for ZqBox:
    fn zq_size() -> i64:
        self.zq_wide
fn blind_wide(b) -> i64:
    b.zq_wide
```

Seed `db800f2d82523104`: `SIMPLE_EXECUTION_MODE=jit` prints `wide=5 size=42`,
`SIMPLE_EXECUTION_MODE=interpret` prints `wide=42 size=42`.

Found through `os.compositor.glass_dispatch.cap_read_pixel(backend, ..)`: with one
`CompositorBackend` implementor co-compiled, `backend.width` loaded byte 8
(`id`) instead of byte 16 (`SIMPLE_TRACE_FIELD_GET`: `ANY/width -> UNAMBIGUOUS
idx=1`, `FieldGet byte_offset=8`, while `BrowserCompositorBackend.width` reads
byte 16).

## Cause

A trait implementor's instance carries an 8-byte vtable pointer before field 0.
`codegen/instr/mod.rs` `effective_field_offset` adds the 8 bytes only when it
knows the owner (`owner_name`, or the object's vreg type). A receiver-blind load
(`hir/lower/type_resolver.rs` `resolve_unambiguous_receiver_blind_field_info`)
has neither: it proves slot AGREEMENT among the candidate structs, not layout
agreement, and MIR emits `owner_name: None`.

## Fix

`resolve_unambiguous_receiver_blind_field_info` returns `None` when any local
struct declaring the field implements a trait (`impl T for X` in the module's
AST, collected up front because `module.impls` is filled during body lowering).
The access then fails closed with the existing "cannot infer field type"
diagnostic, like an ambiguous slot. Typed receivers are unaffected.

Not covered: candidates known only through `global_struct_defs` (separately
lowered modules); their header is not known at HIR.

Rust: `hir::lower::tests::blind_field_vtable_header_tests` (red with the check
disabled).
