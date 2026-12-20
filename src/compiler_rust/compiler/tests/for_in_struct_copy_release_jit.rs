//! A per-iteration for-in `AggregateCopy` is a BORROWED-FIELDS copy: it owns
//! its outer block (and the nested value-struct blocks `deep_fields` copied)
//! but shares every array/text field word with the source element. Nothing may
//! release those shared words through the copy. This is the rule `val w = v`
//! (site G) Lets already follow: `returned_struct_free` frees only the outer
//! block of a `bind_locals` copy, never its array/text fields.
//!
//! Pinned here, on both the native (`lower_to_mir`) and JIT
//! (`lower_to_mir_jit`, block-end releases on) lanes:
//! * MIR: a copied loop binding gets no release call of any kind (no
//!   `rt_free`, no array/string/object release), so no double release;
//! * JIT: a field-writing / `me`-method loop run 50 rounds leaves every source
//!   element's array, text and nested fields intact (no use-after-free) and
//!   unchanged (value semantics); passing `v` to a function that writes its
//!   parameter leaves the source unchanged through the callee's entry copy.
//!
//! Bug: doc/08_tracking/bug/seed_for_in_struct_copy_shallow_release_stage2_segv_2026-12-12.md

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
struct Inner:
    v: i64

    me bump():
        self.v = self.v + 1

struct Rec:
    x: i64
    items: [i64]
    name: text
    inner: Inner

    me bump():
        self.x = self.x + 1

fn touch(r: Rec) -> i64:
    r.x = 500
    r.items.len() + r.x

fn field_write(arr: [Rec]) -> i64:
    var sum = 0
    for v in arr:
        v.x = 99
        v.inner.v = 7
        sum = sum + v.x + v.items.len() + v.name.len()
    sum

fn me_method(arr: [Rec]) -> i64:
    var sum = 0
    for v in arr:
        v.bump()
        v.inner.bump()
        sum = sum + v.x + v.inner.v
    sum

fn main() -> i64:
    var arr = [Rec(x: 1, items: [1, 2, 3], name: "alpha", inner: Inner(v: 1)), Rec(x: 2, items: [4, 5], name: "beta", inner: Inner(v: 2))]
    var round = 0
    var acc = 0
    while round < 50:
        acc = acc + field_write(arr) + me_method(arr)
        for v in arr:
            v.x = 99
            v.items = [0]
            v.name = "gone"
            v.inner.bump()
            v.bump()
        round = round + 1
    if arr[0].x != 1: return 1
    if arr[0].inner.v != 1: return 2
    if arr[0].items.len() != 3: return 3
    if arr[0].items[2] != 3: return 4
    if arr[1].name != "beta": return 5
    if arr[1].items[1] != 5: return 6
    var total = 0
    for v in arr:
        total = total + touch(v)
    if arr[0].x != 1: return 7
    if total != 1005: return 8
    if arr[1].x != 2: return 9
    return 0
"#;

const RELEASES: &[&str] = &[
    "rt_free",
    "rt_array_free",
    "rt_string_drop",
    "rt_string_release",
    "rt_object_release",
    "rt_enum_release_fresh",
    "rt_struct_free",
];

fn lower_hir() -> hir::HirModule {
    let ast = Parser::new(SOURCE).parse().expect("source must parse");
    // Lenient, as in `simple run` / `native-build`: `v.x = 99` on a loop
    // binding is admitted with a W1006 warning.
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.lower_module(&ast).expect("source must lower to HIR")
}

fn copies_and_releases(m: &mir::MirModule, name: &str) -> (usize, Vec<String>) {
    let funcs: Vec<_> = m.functions.iter().filter(|f| f.name == name).collect();
    assert_eq!(funcs.len(), 1, "fixture must lower exactly one {name}");
    let mut copies = 0;
    let mut releases = Vec::new();
    for inst in funcs[0].blocks.iter().flat_map(|b| b.instructions.iter()) {
        match inst {
            mir::MirInst::AggregateCopy { .. } => copies += 1,
            mir::MirInst::Call { target, .. } => {
                let n = target.name();
                if RELEASES.iter().any(|r| n.starts_with(r)) {
                    releases.push(n.to_string());
                }
            }
            _ => {}
        }
    }
    (copies, releases)
}

#[test]
fn copied_for_in_binding_is_never_released_through_its_shared_fields() {
    let h = lower_hir();
    for (lane, m) in [
        ("native", mir::lower_to_mir(&h).expect("native MIR")),
        ("jit", mir::lower_to_mir_jit(&h).expect("JIT MIR")),
    ] {
        for name in ["field_write", "me_method"] {
            let (copies, releases) = copies_and_releases(&m, name);
            assert!(copies >= 1, "{lane} {name}: the written loop binding must keep its private copy");
            assert!(
                releases.is_empty(),
                "{lane} {name}: a borrowed-fields loop copy must not be released (found {releases:?})"
            );
        }
    }
}

fn run_interpreter() -> i32 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{SOURCE}\nmain = main()\n");
    let module = Parser::new(&source).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter")
}

fn run_jit() -> i64 {
    let m = mir::lower_to_mir_jit(&lower_hir()).expect("JIT MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&m).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn for_in_copy_keeps_source_fields_alive_and_unchanged_on_jit() {
    let interpreted = run_interpreter();
    let native = run_jit();
    assert_eq!(interpreted, 0, "interpreter control failed at case {interpreted}");
    assert_eq!(native, 0, "JIT failed at case {native} (interpreter: {interpreted})");
}
