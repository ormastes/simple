//! Statics of an enum declared inside a function body or a block closure (a
//! BDD `it` body) are lexical locals of that scope. They must not be written
//! into the module-wide function table under the bare `Opt__m`, where they
//! clobbered a module-level `Opt`'s statics and another function's local `Opt`.
//!
//! Bug: doc/08_tracking/bug/interpreter_generic_overload_candidate_never_scores_2026-11-30.md

use simple_compiler::interpreter::{clear_interpreter_state, clear_module_cache, evaluate_module};
use simple_parser::Parser;

fn eval(source: &str) -> i32 {
    clear_module_cache();
    clear_interpreter_state();
    let module = Parser::new(source).parse().expect("parse");
    evaluate_module(&module.items).expect("eval")
}

const MODULE_OPT: &str = "enum Opt:
    Yes
    No
    static fn make() -> i64:
        10
";

#[test]
fn function_local_enum_statics_do_not_clobber_module_enum() {
    let source = format!(
        "{MODULE_OPT}
fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn make() -> i64:
            1
    Opt.make() * 100 + Opt__make()

fn main() -> i64:
    if local() != 101:
        return 1
    if Opt.make() != 10:
        return 2
    if Opt__make() != 10:
        return 3
    0
"
    );
    assert_eq!(eval(&source), 0);
}

#[test]
fn two_functions_with_same_named_local_enums_keep_their_own_statics() {
    let source = "fn first() -> i64:
    enum Opt:
        Yes
        No
        static fn make() -> i64:
            1
    val before = Opt.make()
    val other = second()
    before * 100 + Opt.make() * 10 + Opt__make() + other * 0

fn second() -> i64:
    enum Opt:
        Yes
        No
        static fn make() -> i64:
            2
    Opt.make() + Opt__make()

fn main() -> i64:
    if first() != 111:
        return 1
    if second() != 4:
        return 2
    0
";
    assert_eq!(eval(source), 0);
}

#[test]
fn nested_function_sees_enclosing_local_enum_statics() {
    let source = format!(
        "{MODULE_OPT}
fn outer() -> i64:
    enum Opt:
        Yes
        No
        static fn make() -> i64:
            4
    fn inner() -> i64:
        Opt.make()
    inner()

fn main() -> i64:
    if outer() != 4:
        return 1
    if Opt.make() != 10:
        return 2
    0
"
    );
    assert_eq!(eval(&source), 0);
}

#[test]
fn it_block_enum_statics_shadow_module_enum() {
    let source = format!(
        "{MODULE_OPT}
var captured = 0
describe \"g\":
    it \"x\":
        enum Opt:
            Yes
            No
            static fn make() -> i64:
                1
        captured = Opt.make() * 100 + Opt__make()
main = captured * 1000 + Opt.make() * 10 + Opt__make()
"
    );
    assert_eq!(eval(&source), 101110);
}

/// A module-level `Opt` whose statics answer differently from every block one,
/// so a call that escapes to the module table shows as a wrong number.
const MODULE_OPT_FULL: &str = "enum Opt:
    Yes
    No
    static fn base() -> i64:
        1000
    static fn make() -> i64:
        10
    static fn count(n: i64) -> i64:
        50
";

const LOCAL_OPT_FULL: &str = "enum Opt:
        Yes
        No
        static fn base() -> i64:
            1
        static fn make() -> i64:
            Opt__base() + Opt.base() * 10
        static fn count(n: i64) -> i64:
            if n == 0:
                return 0
            Opt.count(n - 1) + 1";

#[test]
fn function_local_enum_statics_call_their_siblings_and_recurse() {
    let source = format!(
        "{MODULE_OPT_FULL}
fn local() -> i64:
    {LOCAL_OPT_FULL}
    if Opt.make() != 11:
        return 1
    if Opt__make() != 11:
        return 2
    if Opt.count(3) != 3:
        return 3
    0

fn main() -> i64:
    val r = local()
    if r != 0:
        return r
    if Opt.make() != 10:
        return 4
    0
"
    );
    assert_eq!(eval(&source), 0);
}

#[test]
fn it_block_enum_statics_call_their_siblings_and_recurse() {
    let source = format!(
        "{MODULE_OPT_FULL}
var captured = 0
describe \"g\":
    it \"x\":
        {}
        captured = Opt.make() * 100 + Opt.count(3)
main = captured
",
        LOCAL_OPT_FULL.replace("\n        ", "\n            ")
    );
    assert_eq!(eval(&source), 1103);
}

/// A module-level `Opt` whose `cnt`/`c`/`a`/`b` answer with large numbers, so
/// any hop that escapes the block group shows in the result.
const MODULE_OPT_CHAIN: &str = "enum Opt:
    Yes
    No
    static fn c() -> i64:
        9000
    static fn cnt(n: i64) -> i64:
        5000
    static fn a() -> i64:
        7000
    static fn b() -> i64:
        8000
";

/// The block-local `Opt`, indented for a function body (`pad` = 4) or an `it`
/// body (`pad` = 8): `cnt(n)` recurses and calls its sibling `c` at every
/// level, and `a -> b -> c` is a three-link chain through both spellings.
fn local_opt_chain(pad: usize) -> String {
    let body = "enum Opt:
    Yes
    No
    static fn c() -> i64:
        1
    static fn cnt(n: i64) -> i64:
        if n == 0:
            return 0
        Opt.cnt(n - 1) + Opt.c()
    static fn a() -> i64:
        Opt.b() + 100
    static fn b() -> i64:
        Opt__c() + 10";
    let indent = " ".repeat(pad);
    body.lines().map(|line| format!("{indent}{line}")).collect::<Vec<_>>().join("\n")
}

fn function_local_chain(module: &str) -> String {
    format!(
        "{module}
fn local() -> i64:
{}
    if Opt.cnt(3) != 3:
        return 1
    if Opt__cnt(2) != 2:
        return 2
    if Opt.a() != 111:
        return 3
    if Opt__a() != 111:
        return 4
    0

fn main() -> i64:
    local()
",
        local_opt_chain(4)
    )
}

fn it_block_chain(module: &str) -> String {
    format!(
        "{module}
var captured = 0
describe \"g\":
    it \"x\":
{}
        captured = Opt.cnt(3) * 1000 + Opt.a()
main = captured
",
        local_opt_chain(8)
    )
}

#[test]
fn function_local_recursion_calls_sibling_at_every_level() {
    assert_eq!(eval(&function_local_chain("")), 0);
}

#[test]
fn function_local_recursion_and_chain_beside_module_namesake() {
    assert_eq!(eval(&function_local_chain(MODULE_OPT_CHAIN)), 0);
}

#[test]
fn it_block_recursion_and_chain() {
    assert_eq!(eval(&it_block_chain("")), 3111);
}

#[test]
fn it_block_recursion_and_chain_beside_module_namesake() {
    assert_eq!(eval(&it_block_chain(MODULE_OPT_CHAIN)), 3111);
}

#[test]
fn macro_emitted_enum_statics_stay_module_visible() {
    let source = "macro mk() -> (returns result: i64):
    emit result:
        enum Opt:
            Yes
            No
            static fn make() -> i64:
                7

mk!()

fn main() -> i64:
    Opt__make()
";
    assert_eq!(eval(source), 7);
}
