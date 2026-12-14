//! BUG-LLVM-F32-MAX-RETURNS-BITS-20261210. Exercise the LLVM library even
//! when the system test uses a self-hosted compiler with a different backend.
#![cfg(feature = "llvm")]

use simple_common::target::Target;
use simple_compiler::codegen::{backend_trait::NativeBackend, llvm::LlvmBackend};
use simple_compiler::{hir, mir};
use simple_parser::Parser;

#[test]
fn typed_f32_max_does_not_convert_a_packed_word_as_an_integer() {
    let src = include_str!("../../../../test/03_system/native/f32_max.spl");
    let ast = Parser::new(src).parse().unwrap();
    let hir = hir::lower(&ast).unwrap();
    let mir = mir::lower_to_mir(&hir).unwrap();
    let mut backend = LlvmBackend::new(Target::host()).unwrap();
    backend.compile(&mir).unwrap();
    let ir = backend.get_ir().unwrap();
    assert!(ir.contains("call double @rt_math_max("), "{ir}");
    // The entire fixture uses floating-point operands and typed locals.
    assert!(!ir.contains("sitofp i64"), "{ir}");
}
