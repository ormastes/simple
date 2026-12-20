//! `xs.get(i)` on an array and `.get(i)` on an erased receiver are decided in
//! MIR lowering from the index's HIR type, not by the backends' lossy vreg
//! type maps. See
//! doc/08_tracking/bug/llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md.
//!
//! - array + int index -> `rt_at(xs, raw)`;
//! - array + untyped index (already a tagged RuntimeValue) -> `rt_get(xs, k)`;
//! - erased receiver -> `rt_get(d, boxed)`, int boxed, float raw.

use super::super::lower_to_mir;
use crate::mir::function::{MirFunction, MirModule};
use crate::mir::MirInst;

const SRC: &str = r#"
struct Cursor:
    pos: i64
    fn at() -> i64:
        self.pos

trait Idx:
    fn idx() -> i64

struct Fixed:
    n: i64

impl Idx for Fixed:
    fn idx() -> i64:
        self.n

fn by_method(ts: [text], c: Cursor) -> text?:
    ts.get(c.at())

fn by_method_expr(xs: [i64], c: Cursor) -> i64?:
    xs.get(c.at() - 7)

fn by_trait(ts: [text], x: Fixed) -> text?:
    ts.get(x.idx())

fn by_text_len(ts: [text], t: text) -> text?:
    ts.get(t.len() - 2)

fn by_array_len(ts: [text]) -> text?:
    ts.get(ts.len() - 1)

fn by_element(ts: [text], idxs: [i64]) -> text?:
    ts.get(idxs[0])

fn by_untyped(ts: [text], k) -> text?:
    ts.get(k)

fn erased_int(d, t: text):
    d.get(t.len() - 2)

fn erased_float(d, x: f64):
    d.get(x)
"#;

fn function<'m>(mir: &'m MirModule, name: &str) -> &'m MirFunction {
    mir.functions
        .iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("function {name} must lower"))
}

fn instructions(func: &MirFunction) -> Vec<&MirInst> {
    func.blocks.iter().flat_map(|b| &b.instructions).collect()
}

/// The single `get` of `func`: (runtime name, whether its index is a
/// `BoxInt` result). Fails on a backend-decided `get` method call.
fn get_call(func: &MirFunction) -> Result<(String, bool), String> {
    let insts = instructions(func);
    let boxed: Vec<_> = insts
        .iter()
        .filter_map(|i| match i {
            MirInst::BoxInt { dest, .. } => Some(*dest),
            _ => None,
        })
        .collect();
    let mut found = Vec::new();
    for inst in &insts {
        match inst {
            MirInst::Call { target, args, .. } if matches!(target.name(), "rt_at" | "rt_get") => {
                found.push((target.name().to_string(), args.get(1).is_some_and(|a| boxed.contains(a))));
            }
            MirInst::MethodCallStatic { func_name, .. } if func_name.ends_with("get") => {
                return Err(format!("{}: backend-decided `{func_name}`", func.name));
            }
            MirInst::BuiltinMethod { method, .. } if method == "get" => {
                return Err(format!("{}: backend-decided builtin `get`", func.name));
            }
            _ => {}
        }
    }
    match found.as_slice() {
        [one] => Ok(one.clone()),
        _ => Err(format!("{}: expected one rt_at/rt_get call, got {found:?}", func.name)),
    }
}

#[test]
fn array_and_erased_get_are_decided_from_the_index_hir_type() {
    // Lenient HIR lowering: an untyped parameter (`k`, `d`) is the shape
    // under test, and the strict test lowering rejects it.
    let ast = simple_parser::Parser::new(SRC).parse().expect("parse");
    let mir = lower_to_mir(&crate::hir::lower_with_context_lenient(&ast, std::path::Path::new("get_index.spl")).expect("hir")).expect("lower");
    let expected = [
        ("by_method", "rt_at", false),
        ("by_method_expr", "rt_at", false),
        ("by_trait", "rt_at", false),
        ("by_text_len", "rt_at", false),
        ("by_array_len", "rt_at", false),
        ("by_element", "rt_at", false),
        ("by_untyped", "rt_get", false),
        ("erased_int", "rt_get", true),
        ("erased_float", "rt_get", false),
    ];
    let mut failures = Vec::new();
    for (name, rt, boxed) in expected {
        match get_call(function(&mir, name)) {
            Ok((got_rt, got_boxed)) if got_rt == rt && got_boxed == boxed => {}
            Ok(got) => failures.push(format!("{name}: expected ({rt}, boxed={boxed}), got {got:?}")),
            Err(e) => failures.push(e),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `n.max(k)` with an untyped `k`: the tagged word must be decoded before
/// the raw compare (`3.max(k)` with k = 8 returned 64, and `ts.get(n.max(k))`
/// then read past the end).
#[test]
fn int_max_min_decode_an_untyped_argument() {
    const MAX_SRC: &str = r#"
fn u_max(n: i64, k) -> i64:
    n.max(k)

fn u_min(n: i64, k) -> i64:
    n.min(k)
"#;
    let ast = simple_parser::Parser::new(MAX_SRC).parse().expect("parse");
    let mir = lower_to_mir(&crate::hir::lower_with_context_lenient(&ast, std::path::Path::new("max.spl")).expect("hir"))
        .expect("lower");
    let mut failures = Vec::new();
    for (name, method) in [("u_max", "max"), ("u_min", "min")] {
        let insts = instructions(function(&mir, name));
        let decoded: Vec<_> = insts
            .iter()
            .filter_map(|i| match i {
                MirInst::UnboxInt { dest, .. } => Some(*dest),
                MirInst::Call { dest: Some(dest), target, .. } if target.name().starts_with("rt_any_cast") => {
                    Some(*dest)
                }
                MirInst::Cast { dest, .. } => Some(*dest),
                _ => None,
            })
            .collect();
        let ok = insts.iter().any(|i| match i {
            MirInst::MethodCallStatic { func_name, args, .. } if func_name.ends_with(method) => {
                args.first().is_some_and(|a| decoded.contains(a))
            }
            _ => false,
        });
        if !ok {
            failures.push(format!("{name}: {method} argument not decoded: {insts:#?}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// `xs.contains(n)` with an int needle boxes it in MIR, not by the backend
/// vreg maps, which left `t.len() + 8` untyped on LLVM
/// (doc/08_tracking/bug/llvm_array_contains_needle_boxed_by_vreg_type_2026-12-09.md).
#[test]
fn array_contains_int_needle_is_boxed_in_mir() {
    const CONTAINS_SRC: &str = r#"
fn has_len(xs: [i64], t: text) -> bool:
    xs.contains(t.len() + 8)
"#;
    let ast = simple_parser::Parser::new(CONTAINS_SRC).parse().expect("parse");
    let mir = lower_to_mir(&crate::hir::lower_with_context_lenient(&ast, std::path::Path::new("contains.spl")).expect("hir"))
        .expect("lower");
    let insts = instructions(function(&mir, "has_len"));
    let boxed: Vec<_> = insts
        .iter()
        .filter_map(|i| match i {
            MirInst::BoxInt { dest, .. } => Some(*dest),
            _ => None,
        })
        .collect();
    assert!(
        insts.iter().any(|i| matches!(i, MirInst::Call { target, args, .. }
            if target.name() == "rt_contains" && args.get(1).is_some_and(|a| boxed.contains(a)))),
        "has_len: expected Call rt_contains with a BoxInt needle: {insts:#?}"
    );
}
