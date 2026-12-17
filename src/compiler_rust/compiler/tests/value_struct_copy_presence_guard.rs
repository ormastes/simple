//! native_build_module_level_binding_segv_bind_module_constants_2026-12-16:
//! `val e = self.env[k]` on a dict miss is nil. The planned `rt_array_copy`
//! of the value struct's array field (`stored_array_copy.rs`
//! `copy_struct_array_fields`) was emitted right after the `AggregateCopy`,
//! before any presence test, and loaded field 0 of a nil block (Stage 2 SEGV
//! in `_bind_module_constants`). The field copies must sit behind a presence
//! branch. A value struct read from a field or index place is no longer
//! planned (stored_array_copy.rs `struct_local`), so the fixture copies the
//! possibly-nil LOCAL: `var found = self.env[k]; val existing = found` with
//! `found` written later.
//!
//! Expected values are the tree-walk interpreter's.

mod common;

use common::{lower_to_mir, parse_and_lower};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::mir::{CallTarget, MirInst, Terminator};
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const DEFS: &str = r#"
struct Sch:
    vars: [i64]
    ty: i64

class Ctx:
    env: {text: Sch}

impl Ctx:
    me bind(name: text, s: Sch):
        self.env[name] = s

    me probe(names: [text]) -> i64:
        var bound = 0
        var i = 0
        while i < names.len():
            var found = self.env[names[i]]
            val existing = found
            val bind_name = not existing.?
            if bind_name:
                self.bind(names[i], Sch(vars: [i], ty: i))
                bound = bound + 1
            else:
                found.vars.push(i)
            i = i + 1
        bound
"#;

fn is_call(i: &MirInst, name: &str) -> bool {
    matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(name))
}

fn run(main_body: &str) -> i64 {
    let source = format!("{DEFS}\nfn main() -> i64:\n{main_body}");
    let ast = Parser::new(&source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

#[test]
fn struct_array_field_copy_sits_behind_a_presence_branch() {
    let hir = parse_and_lower(&format!("{DEFS}\nfn main() -> i64:\n    0\n"));
    let m = lower_to_mir(&hir, None).expect("MIR lowering failed");
    let found: Vec<_> = m.functions.iter().filter(|f| f.name.ends_with("probe")).collect();
    assert_eq!(found.len(), 1, "fixture must lower exactly one *probe");
    let f = found[0];
    let copies = f
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| is_call(i, "rt_array_copy"))
        .count();
    assert!(copies > 0, "fixture must plan the `existing` field copy");
    for b in &f.blocks {
        let Some(at) = b
            .instructions
            .iter()
            .position(|i| matches!(i, MirInst::AggregateCopy { type_name: Some(n), .. } if n == "Sch"))
        else {
            continue;
        };
        assert!(
            !b.instructions[at..].iter().any(|i| is_call(i, "rt_array_copy")),
            "rt_array_copy follows the Sch AggregateCopy in the same block, unguarded"
        );
        assert!(
            matches!(b.terminator, Terminator::Branch { .. }),
            "the Sch AggregateCopy block must branch on presence before the field copies"
        );
    }
}

#[test]
fn dict_miss_struct_read_runs() {
    // interpreter: 2 (k, j bound; the second k is present)
    assert_eq!(run("    var c = Ctx(env: {})\n    c.probe([\"k\", \"j\", \"k\"])\n"), 2);
}
