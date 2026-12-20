//! A generic parameter `T` instantiated with a declared `struct` keeps value
//! semantics on every engine.
//!
//! `T` erases to `ANY` in HIR, so the callee's site-J entry copy
//! (`copy_param_if_value_type`) cannot see that `x: T` holds a struct, and the
//! JIT/native lanes handed back the caller's own storage: `gen(a)` aliased `a`.
//! The tree-walk interpreter copies every value-type argument at bind
//! (`arg_binding.rs`, `copy_value_type_params`) whatever the declared type, so
//! it was already right. The fix copies at the CALL site, where the argument's
//! struct type is known.
//! Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md
//!
//! `main` returns 0, or the number of the first case that aliased (or, for the
//! class/scalar rows, the first case that stopped behaving as before).

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
struct Memo:
    length: i64

class Box:
    var n: i64

class Holder<T>:
    var item: T

    me put(x: T):
        self.item = x

class Plain:
    var k: i64

    static fn pick<U>(x: U) -> U:
        x

fn gen<T>(x: T) -> T:
    x

fn stash<T>(x: T) -> [T]:
    var arr: [T] = []
    arr.push(x)
    arr

fn unused<T>(x: T) -> i64:
    7

fn main() -> i64:
    var a = Memo(length: 1)
    val g = gen(a)
    val n = gen(gen(a))
    val arr = stash(a)
    a.length = 11
    if g.length != 1: return 1
    if n.length != 1: return 2
    if arr[0].length != 1: return 3
    var g2 = gen(a)
    g2.length = 22
    if a.length != 11: return 4
    if g2.length != 22: return 5
    var b = Box(n: 1)
    val gb = gen(b)
    b.n = 5
    if gb.n != 5: return 6
    if gen(7) != 7: return 7
    if gen("hi") != "hi": return 8
    if unused(a) != 7: return 9
    var h = Holder(item: Memo(length: 0))
    h.put(a)
    a.length = 12
    if h.item.length != 11: return 10
    val sp = Plain.pick(a)
    a.length = 13
    if sp.length != 12: return 11
    return 0
"#;

fn run_interpreter() -> i32 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{SOURCE}\nmain = main()\n");
    let module = Parser::new(&source).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter")
}

fn lower() -> mir::MirModule {
    let ast = Parser::new(SOURCE).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    mir::lower_to_mir(&hir_module).expect("source must lower to MIR")
}

fn run_jit() -> i64 {
    let mir_module = lower();
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn generic_struct_argument_is_a_value_copy_on_interpreter_and_jit() {
    let interpreted = run_interpreter();
    let native = run_jit();
    assert_eq!(interpreted, 0, "interpreter control failed at case {interpreted}");
    assert_eq!(native, 0, "JIT failed at case {native} (interpreter: {interpreted})");
}

const ELISION_SOURCE: &str = r#"
struct Memo:
    length: i64

class Box:
    var n: i64

fn gen<T>(x: T) -> T:
    x

fn unused<T>(x: T) -> i64:
    7

fn call_gen() -> i64:
    val a = Memo(length: 1)
    gen(a).length

fn call_unused() -> i64:
    val a = Memo(length: 1)
    unused(a)

fn call_gen_class() -> i64:
    val b = Box(n: 1)
    gen(b).n
"#;

fn aggregate_copies_in(mir: &mir::MirModule, func_name: &str) -> usize {
    mir.functions
        .iter()
        .filter(|f| f.name == func_name || f.name.ends_with(&format!(".{func_name}")))
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, mir::MirInst::AggregateCopy { .. }))
        .count()
}

/// The copy is made exactly where it is observable (the specialization's entry
/// copy for a struct `T`): one per struct argument
/// to a generic callee that mentions the parameter, none when the callee's
/// body never mentions it (the #13342 read-only-leaf elision), none for a
/// class argument.
#[test]
fn generic_struct_argument_copy_is_placed_only_where_observable() {
    let ast = Parser::new(ELISION_SOURCE).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    // A struct `T` is instantiated (`gen$__spec_N`): its entry copy is the one
    // copy, and the caller makes none.
    let gen = aggregate_copies_in(&mir_module, "call_gen")
        + mir_module
            .functions
            .iter()
            .filter(|f| f.name.starts_with("gen$__spec_"))
            .flat_map(|f| f.blocks.iter())
            .flat_map(|b| b.instructions.iter())
            .filter(|i| matches!(i, mir::MirInst::AggregateCopy { .. }))
            .count();
    let unused = aggregate_copies_in(&mir_module, "call_unused");
    assert_eq!(
        gen,
        unused + 1,
        "gen(a) must copy its struct argument once more than unused(a) (gen: {gen}, unused: {unused})"
    );
    assert_eq!(aggregate_copies_in(&mir_module, "call_gen_class"), 0, "a class argument is never copied");
}
