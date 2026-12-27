//! Contextual soft-keyword identifiers in expression position.
//!
//! Bug: doc/08_tracking/bug/move_identifier_rejected_as_expression_2026-08-15.md
//!
//! `move` is a contextual keyword: it introduces a move-closure (`move \x: ...`)
//! and a unary move (`move value`), but it is also an ordinary variable name.
//! Until 2026-08-17 the parser accepted the *declaration* `var move = 3` and
//! then rejected the very next *use* — `while move + 1u32 < n` died with
//! `expected expression, found Plus`, because `move` unconditionally consumed
//! the following token as its operand.
//!
//! There is already a `.spl` regression spec
//! (`test/01_unit/compiler/parser_move_contextual_keyword_spec.spl`), but it can
//! only run on a rebuilt seed — the deployed `bin/simple` predates the fix and
//! still reports the Plus error, so that spec cannot settle the question today.
//! These tests exercise the parser crate directly and therefore give a verdict
//! now, on current source.

use simple_parser::{lexer::Lexer, token::TokenKind, Parser};

fn parse_ok(src: &str) {
    let mut parser = Parser::new(src);
    if let Err(err) = parser.parse() {
        panic!("should parse, got error: {err}\n--- source ---\n{src}");
    }
}

/// REPRODUCING TEST. Every one of these is `move` used as an ordinary
/// identifier in expression position; each fails with
/// "expected expression, found <operator>" if `parse_unary` goes back to
/// treating `move` as an unconditional prefix operator.
#[test]
fn move_reads_as_an_ordinary_identifier_in_expression_position() {
    // The exact shape from the bug report: declare, then read on the left of a
    // binary operator.
    parse_ok("var move = 3\nlet a = move + 1");
    // ... and on the right.
    parse_ok("var move = 3\nlet b = 2 + move");
    // The literal `while move + 1 < limit` loop condition that broke draw_ir.
    parse_ok("var move = 0\nwhile move + 1 < 4:\n    move = move + 1");
    // Reassignment, comparison, and passing it as an argument.
    parse_ok("var move = 1\nmove = move * 10");
    parse_ok("var move = 1\nlet c = move < 5 and move > 0");
    parse_ok("var move = 1\nlet d = str(move)");
    // Field access and indexing off a receiver named `move`.
    parse_ok("var move = [1, 2]\nlet e = move[0]");
}

/// COUNTERPART: the contextual rule must not disable the keyword meaning.
/// A fix that simply demoted `move` to a plain identifier would pass the test
/// above while silently breaking move-closures, so this pins the other side.
#[test]
fn move_still_introduces_a_move_closure_and_a_unary_move() {
    parse_ok("let f = move \\x: x + 1");
    parse_ok("var v = 1\nlet g = move v");
}

/// REPRODUCING TEST for the 2026-08-17 slice of this bug: `move` had been fixed
/// but eleven sibling soft keywords had not. Each line below failed on the
/// pre-fix parser with a *different* error message, which is why the class
/// sweep found them and per-keyword bug reports never did:
///   `spawn + 1`     -> "expected expression, found Plus"   (primary/mod.rs)
///   `skip = ...`    -> "expected expression, found Assign" (parser_impl/core.rs)
///   `var into = 3`  -> "expected pattern, found Into"      (parser_patterns.rs)
///   `bind = ...`    -> "expected identifier, found Assign"
///   `on = ...`      -> "expected pointcut expression 'pc{...}', found Assign"
///   `requires = ..` -> "expected LBracket, found Assign"
///   `and_then = ..` -> "expected Colon, found Assign"
#[test]
fn soft_keywords_that_also_start_a_statement_read_back_as_variables() {
    parse_ok("var spawn = 3\nlet a = spawn + 1");
    parse_ok("var skip = 0\nskip = skip + 1");
    parse_ok("var into = 3\nlet b = into + 1");
    parse_ok("var bind = 0\nbind = bind + 1");
    parse_ok("var on = 0\non = on + 1");
    parse_ok("var with = 0\nwith = with + 1");
    parse_ok("var use = 0\nuse = use + 1");
    parse_ok("var export = 0\nexport = export + 1");
    parse_ok("var requires = 0\nrequires = requires + 1");
    parse_ok("var auto = 0\nauto = auto + 1");
    parse_ok("var mod = 0\nmod = mod + 1");
    parse_ok("var and_then = 0\nand_then = and_then + 1");
}

/// COUNTERPART to the test above: demoting these tokens to plain identifiers
/// would pass it while silently deleting the statement forms from the grammar.
/// Each of these is the KEYWORD meaning and must keep parsing.
#[test]
fn the_statement_forms_of_those_soft_keywords_still_parse() {
    parse_ok("use std.text");
    parse_ok("mod inner:\n    val x = 1");
    parse_ok("fn f():\n    skip");
    parse_ok("var w = 1\nlet s = spawn w");
    parse_ok("let c = spawn \\x: x + 1");
}

/// REPRODUCING TEST for bare_trailing_identifier_named_context_fails_to_parse_2026-08-09.
///
/// The lexer intentionally reserves `context` so `context value:` remains a
/// statement. A bare `context` at a block boundary is instead an identifier
/// expression. Before the fix, `parse_statement` treated Newline/Dedent as
/// proof of the statement form and `parse_context` rejected the missing colon.
#[test]
fn context_is_an_identifier_when_it_ends_a_block() {
    parse_ok("fn identity(context: i64) -> i64:\n    context\n");
    // A dedent after the nested block must keep the same trailing-expression
    // interpretation rather than re-entering the context-statement parser.
    parse_ok("fn identity(context: i64) -> i64:\n    if true:\n        context\n");
}

/// COUNTERPART: accepting the identifier use must retain the context statement
/// grammar, including its required colon and indented body.
#[test]
fn context_statement_still_parses_as_a_statement() {
    parse_ok("context active:\n    pass\n");
}

/// The Phase-1 tool matrix exposed an authority leak by reporting this exact
/// current source as invalid through an older deployed `bin/simple`.  Pin both
/// halves of the diagnosis: the lexer deliberately emits the hard `Auto`
/// token, while the current parser accepts that token contextually as a named
/// argument label and as its value expression.
#[test]
fn auto_token_parses_contextually_in_the_exact_frontend_offload_source() {
    let mut lexer = Lexer::new("P(auto: auto)");
    assert!(matches!(lexer.next_token().kind, TokenKind::Identifier { .. }));
    assert_eq!(lexer.next_token().kind, TokenKind::LParen);
    assert_eq!(lexer.next_token().kind, TokenKind::Auto);
    assert_eq!(lexer.next_token().kind, TokenKind::Colon);
    assert_eq!(lexer.next_token().kind, TokenKind::Auto);
    assert_eq!(lexer.next_token().kind, TokenKind::RParen);

    parse_ok(include_str!(
        "../../../compiler/00.common/structural_contracts/frontend_offload_switch.spl"
    ));
}

/// SIMILAR-PROBLEM DETECTION TEST for the defect CLASS: a soft keyword that is
/// accepted where it is *declared* but rejected where it is *used*.
///
/// `move` was the third instance of this shape in this parser, after `examples`
/// and `and_then` (see
/// doc/08_tracking/bug/examples_identifier_rejected_in_named_argument_position_2026-08-10.md).
/// The class is what matters, not the individual name: for every contextual
/// keyword the parser lets you bind, reading it back in the ordinary expression
/// positions — binary operand, comparison, assignment target, index base,
/// call argument — must parse. A newly-added soft keyword that forgets its
/// identifier arm fails here without anyone having to remember to file it.
#[test]
fn every_bindable_soft_keyword_reads_back_in_ordinary_expression_positions() {
    // Soft keywords this parser has an explicit identifier arm for
    // (parser/src/expressions/primary/identifiers.rs) plus the two that were
    // historically broken. `self`/`me` are excluded: they are not bindable.
    let soft_keywords = [
        "move", "spawn", "lazy", "skip", "into", "bind", "unwrap", "on", "with", "use", "export", "requires", "auto",
        "where", "mod", "onto", "by", "examples", "and_then",
    ];

    for kw in soft_keywords {
        // binary operand, both sides
        parse_ok(&format!("var {kw} = 3\nlet a = {kw} + 1"));
        parse_ok(&format!("var {kw} = 3\nlet b = 1 + {kw}"));
        // comparison in a loop condition — where `move` actually blew up
        parse_ok(&format!("var {kw} = 0\nwhile {kw} + 1 < 4:\n    {kw} = {kw} + 1"));
        // assignment target
        parse_ok(&format!("var {kw} = 1\n{kw} = {kw} * 10"));
        // call argument
        parse_ok(&format!("var {kw} = 1\nlet d = str({kw})"));
    }
}

/// REPRODUCING TEST. `unit`/`newunit` lex as `TokenKind::Unit`; expression
/// position already reads them back as identifiers, but a statement that
/// STARTS with `unit` was routed unconditionally to `parse_unit()` and died
/// on `unit = ...` (src/lib/common/encoding/host_text_boundary_v1.spl:101).
#[test]
fn unit_reassignment_statement_parses_as_an_assignment() {
    parse_ok("var unit = 1\nunit = unit + 1\nprint(unit)");
    parse_ok("var unit = 1\nunit += 1\nunit -= 1\nunit *= 2");
    parse_ok("fn f(x: i64) -> i64:\n    var unit = x\n    if unit > 0:\n        unit = 0x10000 + ((unit - 0xD800) << 10)\n    while unit > 10:\n        unit = unit - 1\n    return unit");
    parse_ok("var newunit = 1\nnewunit = newunit + 1");
    parse_ok("var unit = [1, 2]\nunit[0] = 3");
    parse_ok("var unit = 1\nunit.foo = 3");
}

/// COUNTERPART: unit declarations still parse as declarations.
#[test]
fn unit_declarations_still_parse_as_declarations() {
    for src in [
        "unit UserId: i64 as uid",
        "newunit UserId: i64 as uid",
        "unit velocity = length / time",
        "unit length(base: f64): m = 1.0, km = 1000.0",
    ] {
        let mut parser = Parser::new(src);
        let items = parser.parse().unwrap_or_else(|e| panic!("{src}: {e}"));
        let dbg = format!("{:?}", items);
        assert!(dbg.contains("Unit"), "{src} should parse as a unit decl, got {dbg}");
    }
    let mut parser = Parser::new("newunit velocity = length / time");
    assert!(parser.parse().is_err(), "newunit compound must still be rejected");
}

#[test]
fn match_identifier_index_and_spaced_match_expression_disambiguate() {
    parse_ok("var match = [7, 9]\nlet first = match[0]");
    parse_ok("let selected = match [0]:\n    0 => 7\n    _ => 9");
}

#[test]
fn admit_and_assume_work_as_member_names_and_path_segments() {
    parse_ok("val admitted = (link.admit)(signed, approval)?");
    parse_ok("val assumed = (link.assume)(signed, approval)");
    parse_ok("val f = link.admit\nval g = link.assume");
    parse_ok("use app.admit.assume as check_mod");
    // Verification statements must still parse when in statement position.
    parse_ok("fn check(x: i64):\n    admit x > 0\n    assume x >= 0");
}

#[test]
fn remote_run_v1_parses() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../app/orchestrator/remote_run_v1.spl");
    let src = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("read {path}: {e}"));
    parse_ok(&src);
}

/// A soft keyword that the self-hosted parser reads as an ordinary name must be
/// accepted wherever a name is bound. `fn f(skip: i64)` died with
/// "expected identifier, found Skip" and took the whole file with it.
/// `actor`, `gen` and `exists` are refused as parameter names on purpose.
#[test]
fn soft_keywords_are_names_at_every_binding_place() {
    let mut refused = Vec::new();
    for word in ["skip", "move"] {
        for source in [
            format!("fn f({word}: i64) -> i64:\n    1 + {word}"),
            format!("fn f(a: i64, {word}: i64 = 2) -> i64:\n    a + {word}"),
            format!("fn f():\n    val {word} = 2\n    print({word})"),
            format!("fn f():\n    var {word}: i64 = 2\n    {word} = {word} + 1"),
            format!("struct Q:\n    {word}: i64\nfn f(q: Q) -> i64:\n    q.{word}"),
            format!("class Q:\n    a: i64\n    {word}: i64\nfn f() -> Q:\n    Q(a: 1, {word}: 2)"),
            format!("fn f():\n    for {word} in [1, 2]:\n        print({word})"),
            format!("fn f() -> i64:\n    [1].map(\\{word}: {word} + 1)[0]"),
        ] {
            if let Err(err) = Parser::new(&source).parse() {
                refused.push(format!("{err} in {source:?}"));
            }
        }
    }
    assert!(refused.is_empty(), "{}", refused.join("\n"));
}

/// `skip + 1` at the start of a line was the statement `skip` followed by `+1`.
#[test]
fn skip_starts_an_expression_when_an_operator_follows() {
    use simple_parser::ast::{Expr, Node};
    for source in ["skip + 1", "skip - 1", "skip < 2", "skip == 1", "skip as i64"] {
        let module = Parser::new(source).parse().unwrap_or_else(|e| panic!("{source}: {e}"));
        assert_eq!(module.items.len(), 1, "{source}: {:?}", module.items);
        assert!(
            matches!(
                &module.items[0],
                Node::Expression(Expr::Binary { .. } | Expr::Cast { .. })
            ),
            "{source}: {:?}",
            module.items[0]
        );
    }
    let module = Parser::new("skip += 1").parse().expect("compound store");
    assert!(matches!(module.items[..], [Node::Assignment(_)]), "{:?}", module.items);
}

/// COUNTERPART: `skip` stays a statement, a label and a test word.
#[test]
fn skip_is_still_a_statement_and_a_test_word() {
    use simple_parser::ast::Node;
    for source in ["skip", "skip:\n    print 1", "skip\nval a = 1"] {
        let module = Parser::new(source).parse().unwrap_or_else(|e| panic!("{source}: {e}"));
        assert!(
            matches!(module.items[0], Node::Skip(_)),
            "{source}: {:?}",
            module.items[0]
        );
    }
    parse_ok("fn f():\n    if true:\n        skip\n    skip");
    parse_ok("describe \"a\":\n    skip:\n        print 1");
    parse_ok("fn skip(n: i64) -> i64:\n    n\nval a = skip(1)");
}

/// With a binding named `skip` in scope a bare `skip` is that name. It was the
/// statement: `if a: skip` in a branch gave 0 in the JIT, and as the last line of a
/// function it ended the JIT with a core dump.
#[test]
fn bare_skip_is_the_name_while_one_is_bound() {
    for source in [
        "fn f(skip: i64) -> i64:\n    skip",
        "fn f(skip: i64) -> i64:\n    if skip > 0:\n        skip\n    else:\n        0",
        "fn f(skip: i64) -> i64:\n    if skip > 0: skip else: 0",
        "fn f() -> i64:\n    val skip = 2\n    skip",
        "fn f() -> i64:\n    var skip: i64 = 2\n    skip",
        "fn f() -> i64:\n    val (skip, b) = (1, 2)\n    skip",
        "fn f(x: i64?) -> i64:\n    match x:\n        Some(skip):\n            skip\n        _: 0",
        "fn f(x: i64) -> i64:\n    match x:\n        skip: skip",
        "fn f(xs: [i64]):\n    for skip in xs:\n        skip",
        "fn f(x: i64?):\n    if val skip = x:\n        skip",
        "fn f() -> i64:\n    val g = \\skip:\n        skip\n    g(1)",
        "fn f() -> i64:\n    val g = fn(skip: i64) -> i64:\n        skip\n    g(1)",
        "trait T:\n    fn f(self, skip: i64) -> i64:\n        skip",
        "fn f(skip: i64) -> i64:\n    fn g() -> i64:\n        skip\n    g()",
        "fn f(skip: i64) -> i64:\n    if val a = nil:\n        1\n    else:\n        skip",
        "fn f(skip: i64, a: bool) -> i64:\n    if a: print(1)\n    else: skip",
        "class C:\n    a: i64\n    fn f(skip: i64) -> i64:\n        skip",
        "fn f(skip: i64) -> i64:\n    skip ** 2",
        "fn f(skip: i64) -> i64:\n    skip << 2",
        "fn f(skip: i64) -> i64:\n    skip & 2",
        "fn f(skip: i64) -> i64:\n    skip |> g",
    ] {
        let module = Parser::new(source).parse().unwrap_or_else(|e| panic!("{source}: {e}"));
        assert!(!format!("{module:?}").contains("SkipStmt"), "{source}: {module:?}");
    }
}

/// COUNTERPART: the binding ends with its scope, and `skip:` is always the statement.
#[test]
fn bare_skip_is_the_statement_outside_the_scope_of_the_name() {
    for source in [
        "fn f(skip: i64):\n    print(skip)\nfn g():\n    skip",
        "fn f(a: bool):\n    if a:\n        val skip = 1\n    skip",
        "fn f(xs: [i64]):\n    for skip in xs:\n        print(skip)\n    skip",
        "fn f(x: i64?):\n    if val skip = x:\n        print(skip)\n    skip",
        "fn f():\n    val g = \\skip: skip + 1\n    skip",
        "fn f(x: i64?):\n    if val skip = x:\n        print(skip)\n    else:\n        skip",
        "fn f(x: i64?):\n    if val skip = x: return\n    else: skip",
        "fn f(x: i64?):\n    if val skip = x: print(skip)\n    else: skip",
        "fn f(x: i64?):\n    var y = 0\n    if val skip = x: y = skip\n    else: skip",
        "fn f(x: i64?):\n    var y = 0\n    if val skip = x: y = skip\n    elif true: skip",
        "fn f(x: i64?):\n    if~ val skip = x:\n        print(skip)\n    else:\n        skip",
        "fn f(a: bool):\n    if a: skip",
        "fn f(a: bool):\n    if a: skip\n    else: print(1)",
        "fn f(a: bool):\n    if a: print(1)\n    else: skip",
        "fn f(x: i64?):\n    if val skip = x:\n        print(skip)\n    elif true:\n        skip",
        "fn f(x: i64?):\n    val a = if val skip = x: skip else: 0\n    skip",
        "fn f(a: bool):\n    if a:\n        val skip = 1\n        print(skip)\n    else:\n        skip",
        "fn f():\n    fn g(skip: i64) -> i64:\n        skip\n    skip",
        "fn f(skip: i64):\n    skip:\n        print(1)",
        "trait T:\n    fn f(self, skip: i64)\n    fn g(self):\n        skip",
    ] {
        let module = Parser::new(source).parse().unwrap_or_else(|e| panic!("{source}: {e}"));
        assert_eq!(
            format!("{module:?}").matches("SkipStmt").count(),
            1,
            "{source}: {module:?}"
        );
    }
}

/// `print skip` printed nothing: the argument was dropped.
#[test]
fn skip_is_an_argument_of_a_call_without_parentheses() {
    use simple_parser::ast::Node;
    let module = Parser::new("fn f(skip: i64):\n    print skip")
        .parse()
        .expect("print skip");
    let Node::Function(f) = &module.items[0] else {
        panic!("{module:?}")
    };
    assert_eq!(f.body.statements.len(), 1, "{:?}", f.body);
    assert!(format!("{:?}", f.body).contains("Identifier(\"skip\")"), "{:?}", f.body);
}

/// Regression tests for `seed_one_line_elif_skip_read_as_a_name_2026-12-25`:
/// `if a: print(1)\nelif b: skip` must parse `skip` as `SkipStmt` (statement
/// position), while `val x = if a: 1 else: skip` (expression position) must
/// NOT treat `skip` as a no-op statement, and bound `skip` stays a variable.
#[test]
fn one_line_elif_skip_after_call_is_statement_when_unbound() {
    for source in [
        "fn f(a: bool, b: bool):\n    if a: print(1)\n    elif b: skip",
        "fn f(a: bool, b: bool):\n    if a: print(1)\n    else if b: skip",
        "fn f(a: bool, b: bool):\n    if a: print(1)\n    elif b: print(2)\n    else: skip",
        "fn f(a: bool, b: bool):\n    if a: print(1)\n    elif b: skip\n    else: print(2)",
        "fn f(x: i64?, b: bool):\n    if val skip = x: print(skip)\n    elif b: skip",
    ] {
        let module = Parser::new(source).parse().unwrap_or_else(|e| panic!("{source}: {e}"));
        assert_eq!(
            format!("{module:?}").matches("SkipStmt").count(),
            1,
            "{source}: {module:?}"
        );
    }
}

#[test]
fn one_line_elif_skip_stays_variable_when_bound_or_in_value_if_expr() {
    for source in [
        "fn f(skip: i64, a: bool, b: bool) -> i64:\n    if a: 1\n    elif b: skip\n    else: 2",
        "fn f(a: bool, x: i64?) -> i64:\n    if a: 1\n    elif val skip = x: skip\n    else: 0",
        "fn f(a: bool) -> i64:\n    val x = if a: 1 else: skip\n    x",
        "fn f(a: bool, b: bool) -> i64:\n    val x = if a: 1 elif b: skip else: 2\n    x",
    ] {
        let module = Parser::new(source).parse().unwrap_or_else(|e| panic!("{source}: {e}"));
        assert!(
            !format!("{module:?}").contains("SkipStmt"),
            "must not parse as SkipStmt in {source}: {module:?}"
        );
    }
}
