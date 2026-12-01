//! A receiver-blind field load (`fn f(b): b.zq_wide`) whose candidate owner
//! implements a trait must fail closed. Trait implementors carry an 8-byte
//! vtable header before field 0; the blind load has no owner for codegen to
//! key that shift on and read the PREVIOUS field (JIT: `wide=5`, interpreter:
//! `wide=42`).
//! Bug: doc/08_tracking/bug/seed_jit_blind_field_load_ignores_vtable_header_2026-12-01.md

const WITH_TRAIT_IMPL: &str = "trait ZqSized:\n    fn zq_size() -> i64\n\nclass ZqBox:\n    zq_id: i64\n    zq_wide: i64\n\nimpl ZqSized for ZqBox:\n    fn zq_size() -> i64:\n        self.zq_wide\n\nfn blind_wide(b: any) -> i64:\n    b.zq_wide\n";

#[test]
fn blind_load_of_a_trait_implementor_field_fails_closed() {
    let err = super::parse_and_lower(WITH_TRAIT_IMPL).err().expect("blind load past a vtable header must not lower");
    assert!(err.to_string().contains("cannot infer field type"), "got {err}");
}

#[test]
fn blind_load_of_a_plain_struct_field_still_lowers() {
    let src = "class ZqBox:\n    zq_id: i64\n    zq_wide: i64\n\nfn blind_wide(b: any) -> i64:\n    b.zq_wide\n";
    super::parse_and_lower(src).expect("no header: the agreed slot is exact");
}

#[test]
fn typed_load_of_a_trait_implementor_field_still_lowers() {
    let src = WITH_TRAIT_IMPL.replace("fn blind_wide(b: any) -> i64:", "fn blind_wide(b: ZqBox) -> i64:");
    super::parse_and_lower(&src).expect("a nominal receiver keys the header shift on its owner");
}
