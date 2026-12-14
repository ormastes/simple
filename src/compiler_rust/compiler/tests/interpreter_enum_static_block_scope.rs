//! Statics of an enum declared inside a function body or a block closure (a
//! BDD `it` body) are lexical locals of that scope. They must not be written
//! into the module-wide function table under the bare `Opt__m`, where they
//! clobbered a module-level `Opt`'s statics and another function's local `Opt`.
//!
//! Bug: doc/08_tracking/bug/interpreter_generic_overload_candidate_never_scores_2026-11-30.md

use simple_compiler::interpreter::{
    clear_bdd_state, clear_interpreter_state, clear_module_cache, evaluate_module, get_test_results,
};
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
    body.lines()
        .map(|line| format!("{indent}{line}"))
        .collect::<Vec<_>>()
        .join("\n")
}

/// `main` checks, after a local `Opt` ran, that the module `Opt` still answers.
const MODULE_OPT_CHAIN_UNTOUCHED: &str = "    if Opt.c() != 9000:
        return 5
    if Opt__c() != 9000:
        return 6
    if Opt.cnt(3) != 5000:
        return 7
    if Opt.a() != 7000:
        return 8
";

fn function_local_chain(module: &str, top_checks: &str) -> String {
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
    val r = local()
    if r != 0:
        return r
{top_checks}    0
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
    assert_eq!(eval(&function_local_chain("", "")), 0);
}

#[test]
fn function_local_recursion_and_chain_beside_module_namesake() {
    assert_eq!(
        eval(&function_local_chain(MODULE_OPT_CHAIN, MODULE_OPT_CHAIN_UNTOUCHED)),
        0
    );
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

/// A module `Opt` whose statics answer with large numbers.
const MODULE_OPT_BIG: &str = "enum Opt:
    Yes
    No
    static fn c() -> i64:
        9000
    static fn make() -> i64:
        7000
    static fn even(n: i64) -> i64:
        8000
    static fn odd(n: i64) -> i64:
        8500
";

#[test]
fn closure_and_escaped_static_keep_their_scope() {
    let source = format!(
        "{MODULE_OPT_BIG}
fn mk():
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            1
        static fn make() -> i64:
            Opt.c() + 10
    val f = \\: Opt.make() + Opt__c() * 100
    f

fn mk2():
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            2
        static fn make() -> i64:
            Opt.c() + 20
    Opt__make

fn main() -> i64:
    val f = mk()
    val g = mk2()
    if f() != 111:
        return 1
    if g() != 22:
        return 2
    if Opt.make() != 7000 or Opt__c() != 9000:
        return 3
    if f() != 111:
        return 4
    0
"
    );
    assert_eq!(eval(&source), 0);
}

#[test]
fn escaped_recursive_static_runs_in_another_scope_with_its_own_enum() {
    let source = "fn apply(f) -> i64:
    f()

fn mk2():
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            2
        static fn make() -> i64:
            Opt.c() + 20
        static fn deep(n: i64) -> i64:
            if n == 0:
                return Opt.make()
            Opt.deep(n - 1) + 1
    Opt__deep

fn user() -> i64:
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            5
        static fn make() -> i64:
            Opt.c() + 50
    val g = mk2()
    g(3) * 1000 + apply(Opt__make) * 10 + (Opt.c() - 5)

fn main() -> i64:
    user()
";
    assert_eq!(eval(source), 25550);
}

#[test]
fn mutually_recursive_statics_across_two_functions_local_enums() {
    let source = format!(
        "{MODULE_OPT_BIG}
fn first(d: i64) -> i64:
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            1
        static fn even(n: i64) -> i64:
            if n == 0:
                return Opt.c()
            Opt.odd(n - 1)
        static fn odd(n: i64) -> i64:
            if n == 0:
                return Opt.c() * 10
            Opt__even(n - 1)
    val x = Opt.even(5)
    if d > 0:
        return x * 1000 + second() * 100 + Opt.even(4)
    x

fn second() -> i64:
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            2
        static fn even(n: i64) -> i64:
            first(0) - 10 + Opt.c()
    Opt.even(1)

fn main() -> i64:
    if Opt.even(1) != 8000 or Opt.odd(1) != 8500 or Opt.c() != 9000:
        return 1
    first(1)
"
    );
    assert_eq!(eval(&source), 10201);
}

#[test]
fn enum_name_containing_double_underscore() {
    let source = format!(
        "{MODULE_OPT_BIG}
fn local() -> i64:
    enum My__E:
        A
        B
        static fn c() -> i64:
            1
        static fn make() -> i64:
            My__E.c() + 10
        static fn twice() -> i64:
            My__E__make() * 2
    fn Opt__helper() -> i64:
        3
    My__E.make() * 100 + My__E.twice() * 10 + Opt__helper()

fn main() -> i64:
    if Opt.make() != 7000:
        return 1
    local()
"
    );
    assert_eq!(eval(&source), 1100 + 220 + 3);
}

#[test]
fn inner_block_enum_ends_with_its_block() {
    let source = format!(
        "{MODULE_OPT_BIG}
fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            1
        static fn make() -> i64:
            Opt.c() + 10
    var r = Opt.make()
    if true:
        enum Opt:
            A
            B
            static fn c() -> i64:
                2
            static fn make() -> i64:
                Opt.c() + 20
        r = r * 100 + Opt.make()
    r * 100 + Opt.make()

fn only_inner() -> i64:
    if true:
        enum Opt:
            A
            B
            static fn make() -> i64:
                3
        if Opt.make() != 3:
            return 1
    Opt.make()

fn main() -> i64:
    if only_inner() != 7000:
        return 1
    if Opt.make() != 7000:
        return 2
    local()
"
    );
    assert_eq!(eval(&source), 112211);
}

#[test]
fn static_calls_another_scopes_same_named_static_then_its_own_sibling() {
    let source = format!(
        "{MODULE_OPT_BIG}
fn other():
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            300
        static fn make() -> i64:
            Opt.c() + 200
    Opt__make

fn local(f) -> i64:
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            1
        static fn mix(g) -> i64:
            g() + Opt.c() + Opt__c() * 10
    Opt.mix(f)

fn main() -> i64:
    local(other())
"
    );
    assert_eq!(eval(&source), 511);
}

#[test]
fn it_block_inner_block_enum_ends_with_its_block() {
    let source = format!(
        "{MODULE_OPT_BIG}
var captured = 0
describe \"g\":
    it \"x\":
        enum Opt:
            Yes
            No
            static fn make() -> i64:
                1
        var r = Opt.make()
        if true:
            enum Opt:
                A
                B
                static fn make() -> i64:
                    2
            r = r * 10 + Opt.make()
        captured = r * 10 + Opt.make()
main = captured
"
    );
    assert_eq!(eval(&source), 121);
}

#[test]
fn lambda_with_parameter_keeps_block_enum() {
    let source = format!(
        "{MODULE_OPT_BIG}
fn apply(f, v: i64) -> i64:
    f(v)

fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            1
    val f1 = \\x: x + Opt.c()
    val f2 = \\x: x + Opt__c()
    var h = 0
    if true:
        val h1 = \\x: x + Opt.c()
        h = h1(0)
    val ys = [1, 2].map(\\x: x + Opt.c())
    val zs = [1, 2].filter(\\x: x == Opt.c())
    f1(0) * 100000 + f2(0) * 10000 + apply(f1, 0) * 1000 + (ys[0] + ys[1]) * 100 + zs.len() * 10 + h

fn main() -> i64:
    local()
"
    );
    assert_eq!(eval(&source), 111511);
}

#[test]
fn nested_fn_declared_before_the_enum_sees_it() {
    let source = format!(
        "{MODULE_OPT_BIG}
fn local() -> i64:
    fn before() -> i64:
        Opt.c()
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            1
    fn after() -> i64:
        Opt.c()
    before() * 10 + after()

fn main() -> i64:
    if Opt.c() != 9000:
        return 1
    local()
"
    );
    assert_eq!(eval(&source), 11);
}

/// A static resolves OTHER block enums lexically through its declaring
/// scope's block-enum table, not through its call site. `Other.get()` called
/// inside the inner block still sees the outer `Opt` (1) and yields 1121.
#[test]
fn static_resolves_other_block_enums_lexically() {
    let source = format!(
        "{MODULE_OPT_BIG}
fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn c() -> i64:
            1
    enum Other:
        A
        static fn get() -> i64:
            Opt.c()
    var r = Other.get()
    if true:
        enum Opt:
            P
            Q
            static fn c() -> i64:
                2
        r = r * 10 + Other.get()
        r = r * 10 + Opt.c()
    r * 10 + Other.get()

fn main() -> i64:
    local()
"
    );
    assert_eq!(eval(&source), 1121);
}

#[test]
fn it_block_nested_fn_declared_before_the_enum_sees_it() {
    let source = format!(
        "{MODULE_OPT_BIG}
var captured = 0
describe \"g\":
    it \"x\":
        fn before() -> i64:
            Opt.c()
        enum Opt:
            Yes
            No
            static fn c() -> i64:
                1
        captured = before() * 10 + Opt.c()
main = captured
"
    );
    assert_eq!(eval(&source), 11);
}

#[test]
fn match_arm_enum_does_not_replace_the_enclosing_same_named_enum() {
    let source = "fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn make() -> i64:
            1
    val x = match 1:
        case 1:
            enum Opt:
                Yes
                No
                static fn make() -> i64:
                    2
            Opt.make()
        case _:
            0
    x * 10 + Opt.make()

fn main() -> i64:
    local()
";
    assert_eq!(eval(source), 21);
}

#[test]
fn match_arm_enum_statics_end_with_the_arm() {
    let source = format!(
        "{MODULE_OPT}
fn local() -> i64:
    enum Loc:
        Yes
        No
        static fn make() -> i64:
            1
    val x = match 1:
        case 1:
            enum Opt:
                Yes
                No
                static fn make() -> i64:
                    2
            Opt.make()
        case _:
            0
    Loc.make() * 1000 + x * 100 + Opt.make()

fn main() -> i64:
    local()
"
    );
    assert_eq!(eval(&source), 1210);
}

#[test]
fn inner_enum_without_statics_hides_the_outer_statics() {
    clear_module_cache();
    clear_interpreter_state();
    let source = "fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn make() -> i64:
            1
    var r = 0
    if true:
        enum Opt:
            Yes
            No
        r = Opt.make()
    r

fn main() -> i64:
    local()
";
    let module = Parser::new(source).parse().expect("parse");
    assert!(
        evaluate_module(&module.items).is_err(),
        "inner Opt.make() ran the outer static"
    );
}

#[test]
fn outer_enum_statics_come_back_after_an_inner_enum_without_statics() {
    let source = "fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn make() -> i64:
            1
    if true:
        enum Opt:
            Yes
            No
    Opt.make()

fn main() -> i64:
    local()
";
    assert_eq!(eval(source), 1);
}

fn eval_is_err(source: &str) -> bool {
    clear_module_cache();
    clear_interpreter_state();
    let module = Parser::new(source).parse().expect("parse");
    evaluate_module(&module.items).is_err()
}

/// Bug: doc/08_tracking/bug/db/block_enum_mask_falls_through_to_module_table_2026-12-05.sdn
#[test]
fn inner_enum_without_statics_does_not_fall_through_to_module_enum() {
    let source = "enum Opt:
    Yes
    No
    static fn make() -> i64:
        7

fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn make() -> i64:
            1
    var r = 0
    if true:
        enum Opt:
            Yes
            No
        r = Opt.make()
    r

fn main() -> i64:
    local()
";
    assert!(eval_is_err(source), "inner statics-less Opt.make() reached the module enum");
}

#[test]
fn block_enum_without_the_called_static_does_not_fall_through_to_module_enum() {
    let source = "enum Opt:
    Yes
    No
    static fn make() -> i64:
        7

fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn other() -> i64:
            1
    Opt.make()

fn main() -> i64:
    local()
";
    assert!(eval_is_err(source), "block Opt without make() reached the module enum");
}

#[test]
fn inner_enum_without_statics_over_module_only_enum_masks_it() {
    let source = "enum Opt:
    Yes
    No
    static fn make() -> i64:
        7

fn local() -> i64:
    var r = 0
    if true:
        enum Opt:
            Yes
            No
        r = Opt.make()
    r

fn main() -> i64:
    local()
";
    assert!(eval_is_err(source), "inner statics-less Opt.make() reached the module-only enum");
}

#[test]
fn mangled_static_call_is_masked_like_the_dotted_call() {
    let source = "enum Opt:
    Yes
    No
    static fn make() -> i64:
        7

fn local() -> i64:
    var r = 0
    if true:
        enum Opt:
            Yes
            No
        r = Opt__make()
    r

fn main() -> i64:
    local()
";
    assert!(eval_is_err(source), "inner statics-less Opt__make() reached the module enum");
}

#[test]
fn mask_ends_with_the_block_and_module_statics_come_back() {
    let source = "enum Opt:
    Yes
    No
    static fn make() -> i64:
        7

fn local() -> i64:
    if true:
        enum Opt:
            Yes
            No
    Opt.make() * 10 + Opt__make()

fn main() -> i64:
    local()
";
    assert_eq!(eval(source), 77);
}

#[test]
fn match_arm_enum_variants_do_not_leak_after_match_expr() {
    let source = "fn local() -> i64:
    val x = match 1:
        case 1:
            enum Arm:
                P
                Q
            0
        case _:
            1
    val leaked = Arm.P
    x

fn main() -> i64:
    local()
";
    assert!(
        eval_is_err(source),
        "enum Arm declared inside match-expression arm must not resolve after the match"
    );
}

#[test]
fn match_arm_enum_variants_do_not_leak_after_match_stmt() {
    let source = "fn local() -> i64:
    match 1:
        case 1:
            enum Arm:
                P
                Q
            val ok = Arm.P
        case _:
            pass_do_nothing
    val leaked = Arm.P
    0

fn main() -> i64:
    local()
";
    assert!(
        eval_is_err(source),
        "enum Arm declared inside match-statement arm must not resolve after the match"
    );
}

#[test]
fn match_arm_enum_variants_restore_outer_same_named_enum() {
    let source = "fn local() -> i64:
    enum Arm:
        P
        Q
    val inner = match 1:
        case 1:
            enum Arm:
                X
                Y
            match Arm.X:
                case Arm.X: 1
                case _: 0
        case _:
            0
    val outer = match Arm.P:
        case Arm.P: 2
        case _: 0
    inner * 10 + outer

fn main() -> i64:
    local()
";
    assert_eq!(eval(source), 12);

    let leaked_inner_variant = "fn local() -> i64:
    enum Arm:
        P
        Q
    val _ = match 1:
        case 1:
            enum Arm:
                X
                Y
            0
        case _:
            0
    val bad = Arm.X
    0

fn main() -> i64:
    local()
";
    assert!(
        eval_is_err(leaked_inner_variant),
        "inner arm variant Arm.X must not remain visible over outer Arm"
    );
}

#[test]
fn if_block_enum_variants_do_not_leak_after_block() {
    let source = "fn local() -> i64:
    if true:
        enum Arm:
            P
            Q
        val _ok = Arm.P
    val leaked = Arm.Q
    0

fn main() -> i64:
    local()
";
    assert!(
        eval_is_err(source),
        "enum Arm declared inside if block must not resolve after the block"
    );
}

#[test]
fn it_block_match_arm_enum_variants_do_not_leak() {
    let source = "var leaked = 0
describe \"g\":
    it \"x\":
        val ok = match 1:
            case 1:
                enum Arm:
                    P
                    Q
                val inside = Arm.P
                1
            case _:
                0
        if ok != 1:
            leaked = 2
        val bad = Arm.P
        leaked = 1
main = leaked
";
    clear_bdd_state();
    assert_eq!(eval(source), 0);
    assert_eq!(
        get_test_results(),
        vec![("g".to_string(), "x".to_string(), false, false)],
        "enum Arm declared inside match arm of an it block must fail at Arm.P after the match"
    );
    clear_bdd_state();
}

#[test]
fn macro_emit_enum_in_function_does_not_clobber_module_statics() {
    let source = format!(
        "{MODULE_OPT_BIG}
macro mk() -> (returns result: i64):
    emit result:
        enum Opt:
            Yes
            No
            static fn make() -> i64:
                7

fn local() -> i64:
    mk!()
    Opt.make() * 10 + Opt__make()

fn main() -> i64:
    val before = Opt.make()
    val r = local()
    val after = Opt.make()
    val after_dunder = Opt__make()
    if before != 7000 or r != 77 or after != 7000 or after_dunder != 7000:
        return 1
    0
"
    );
    assert_eq!(eval(&source), 0);
}

#[test]
fn macro_emit_enum_in_nested_if_does_not_clobber_enclosing_fn_enum() {
    let source = format!(
        "{MODULE_OPT_BIG}
macro mk() -> (returns result: i64):
    emit result:
        enum Opt:
            Yes
            No
            static fn make() -> i64:
                7

fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn make() -> i64:
            1
    var inner = 0
    if true:
        mk!()
        inner = Opt.make()
    inner * 10 + Opt.make()

fn main() -> i64:
    val r = local()
    if r != 71 or Opt.make() != 7000 or Opt__make() != 7000:
        return 1
    0
"
    );
    assert_eq!(eval(&source), 0);
}

#[test]
fn macro_emit_enum_in_function_ends_with_function() {
    let source = "macro mk() -> (returns result: i64):
    emit result:
        enum Opt:
            Yes
            No
            static fn make() -> i64:
                7

fn local() -> i64:
    mk!()
    Opt.make()

fn main() -> i64:
    val r = local()
    if r != 7:
        return 1
    Opt.make()
";
    assert!(
        eval_is_err(source),
        "macro-emitted enum inside a function must not stay visible after the function returns"
    );
}

/// Bug: doc/08_tracking/bug/db/block_enum_static_frame_inherits_caller_table_2026-12-05.sdn
#[test]
fn outer_helper_static_resolves_outer_opt_not_call_site_inner_opt() {
    let source = "fn local() -> i64:
    enum Opt:
        Yes
        No
        static fn make() -> i64:
            1
    enum Helper:
        A
        static fn h() -> i64:
            Opt.make()
    if true:
        enum Opt:
            Yes
            No
            static fn make() -> i64:
                2
        return Helper.h()
    0

fn main() -> i64:
    local()
";
    assert_eq!(eval(source), 1);
}

#[test]
fn outer_helper_static_resolves_outer_variants_not_inner_variants() {
    let source = "fn local() -> i64:
    enum Opt:
        OuterOnly
        static fn make() -> i64:
            1
    enum Helper:
        A
        static fn h() -> i64:
            match Opt.OuterOnly:
                case Opt.OuterOnly: Opt.make()
                case _: 99
    if true:
        enum Opt:
            InnerOnly
            static fn make() -> i64:
                2
        return Helper.h() * 10 + Opt.make()
    0

fn main() -> i64:
    local()
";
    assert_eq!(eval(source), 12);
}

#[test]
fn it_block_helper_static_resolves_other_block_enums_lexically() {
    let source = "var captured = 0
describe \"g\":
    it \"x\":
        enum Opt:
            Yes
            static fn make() -> i64:
                1
        enum Helper:
            A
            static fn h() -> i64:
                Opt.make()
        var r = Helper.h()
        if true:
            enum Opt:
                No
                static fn make() -> i64:
                    2
            r = r * 10 + Helper.h()
            r = r * 10 + Opt.make()
        captured = r * 10 + Helper.h()
main = captured
";
    clear_bdd_state();
    assert_eq!(eval(source), 1121);
    clear_bdd_state();
}

/// Bug: doc/08_tracking/bug/db/block_enum_use_before_declaration_half_hoisted_2026-12-05.sdn
#[test]
fn block_enum_used_before_declaration_errors_on_variant_static_and_mangled() {
    let early_variant = "enum Opt:
    Yes
    No
    static fn c() -> i64:
        9000

fn local() -> i64:
    val v = Opt.Yes
    enum Opt:
        Yes
        No
        Local
        static fn c() -> Opt:
            Opt.Local
    0

fn main() -> i64:
    local()
";
    assert!(
        eval_is_err(early_variant),
        "Opt.Yes before local enum Opt declaration must error instead of reaching module Opt"
    );

    let early_static = "enum Opt:
    Yes
    No
    static fn c() -> i64:
        9000

fn local() -> i64:
    val v = Opt.c()
    enum Opt:
        Yes
        No
        Local
        static fn c() -> Opt:
            Opt.Local
    0

fn main() -> i64:
    local()
";
    assert!(
        eval_is_err(early_static),
        "Opt.c() before local enum Opt declaration must error"
    );

    let early_mangled = "enum Opt:
    Yes
    No
    static fn c() -> i64:
        9000

fn local() -> i64:
    val v = Opt__c()
    enum Opt:
        Yes
        No
        Local
        static fn c() -> Opt:
            Opt.Local
    0

fn main() -> i64:
    local()
";
    assert!(
        eval_is_err(early_mangled),
        "Opt__c() before local enum Opt declaration must error"
    );

    let after_decl = "enum Opt:
    Yes
    No
    static fn c() -> i64:
        9000

fn local() -> i64:
    enum Opt:
        Yes
        No
        Local
        static fn c() -> Opt:
            Opt.Local
    match Opt.c():
        case Opt.Local: 42
        case _: 0

fn main() -> i64:
    local()
";
    assert_eq!(
        eval(after_decl),
        42,
        "local enum static constructing local-only variant must succeed after declaration even beside module Opt"
    );
}

#[test]
fn inner_block_enum_used_before_declaration_does_not_reach_outer_block_enum() {
    let source = "fn local() -> i64:
    enum Opt:
        Yes
        static fn make() -> i64:
            1
    if true:
        val early = Opt.make()
        enum Opt:
            No
            static fn make() -> i64:
                2
        return early
    0

fn main() -> i64:
    local()
";
    assert!(
        eval_is_err(source),
        "inner block referencing Opt before its own enum Opt must error instead of reaching outer block Opt"
    );
}

#[test]
fn nested_fn_called_before_enum_declaration_errors_and_after_succeeds() {
    let early_call = "enum Opt:
    Yes
    static fn c() -> i64:
        9000

fn local() -> i64:
    fn before() -> i64:
        Opt.c()
    val bad = before()
    enum Opt:
        Yes
        static fn c() -> i64:
            1
    bad

fn main() -> i64:
    local()
";
    assert!(
        eval_is_err(early_call),
        "calling nested fn before enum Opt executes must error"
    );

    let after_call = "enum Opt:
    Yes
    static fn c() -> i64:
        9000

fn local() -> i64:
    fn before() -> Opt:
        Opt.Local
    enum Opt:
        Yes
        Local
        static fn c() -> i64:
            1
    match before():
        case Opt.Local: 7
        case _: 0

fn main() -> i64:
    local()
";
    assert_eq!(
        eval(after_call),
        7,
        "nested fn declared before enum Opt and called after it resolves local variants"
    );
}

#[test]
fn it_block_enum_used_before_declaration_errors() {
    let source = "var reached = 0
describe \"g\":
    it \"x\":
        val v = Opt.Yes
        enum Opt:
            Yes
            Local
            static fn c() -> Opt:
                Opt.Local
        reached = 1
main = reached
";
    clear_bdd_state();
    assert_eq!(eval(source), 0);
    assert_eq!(
        get_test_results(),
        vec![("g".to_string(), "x".to_string(), false, false)],
        "it-block enum used before declaration must fail the example before reaching reached = 1"
    );
    clear_bdd_state();
}

#[test]
fn match_pattern_enum_used_before_declaration_errors() {
    let source = "enum Opt:
    Yes
    No

fn local(x: Opt) -> i64:
    val r = match x:
        case Opt.Yes: 1
        case _: 0
    enum Opt:
        Yes
        No
    r

fn main() -> i64:
    local(Opt.Yes)
";
    assert!(
        eval_is_err(source),
        "match arm qualifying Opt.Yes before local enum Opt declaration must error"
    );
}
