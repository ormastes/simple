//! A `for` over a list in a field does not copy its records because of
//! `xs.map(f)` when `f` is known and writes nothing (since #22758 it does).

use simple_compiler::mir::MirInst;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

const SOURCE: &str = "
struct Rec:
    kind: i64

class Block:
    recs: [Rec]

var seen = 0

fn inc(x: i64) -> i64:
    x + 1

fn count(x: i64) -> i64:
    seen = seen + 1
    x

fn use_rec(r: Rec) -> i64:
    r.kind

fn known_fields(b: Block, xs: [i64]) -> i64:
    var sum = 0
    for r in b.recs:
        sum = sum + xs.map(inc).len() + r.kind
    sum

fn known_whole(b: Block, xs: [i64]) -> i64:
    var sum = 0
    for r in b.recs:
        sum = sum + xs.map(inc).len() + use_rec(r)
    sum

fn unknown_fields(b: Block, xs: [i64]) -> i64:
    var sum = 0
    for r in b.recs:
        sum = sum + xs.map(count).len() + r.kind
    sum
";

fn copies(function: &str) -> usize {
    let ast = Parser::new(SOURCE).parse().expect("parse");
    let mir = mir::lower_to_mir_jit(&hir::lower(&ast).expect("HIR")).expect("MIR");
    let f = mir.functions.iter().find(|f| f.name == function).expect("function");
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::AggregateCopy { .. }))
        .count()
}

#[test]
fn a_known_function_that_writes_nothing_causes_no_copy() {
    assert_eq!((copies("known_fields"), copies("known_whole")), (0, 0));
    // The control: a function that writes a module variable still does.
    assert!(copies("unknown_fields") > 0);
}
