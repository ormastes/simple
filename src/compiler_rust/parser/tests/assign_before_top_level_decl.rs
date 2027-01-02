//! assignment_before_toplevel_declaration_accepted_2026-12-23, seed half.
use simple_parser::Parser;

fn parse(source: &str) -> Result<(), String> {
    Parser::new(source).parse().map(|_| ()).map_err(|e| format!("{e}"))
}

#[test]
fn assignment_above_the_declaration_is_refused() {
    for (what, source) in [
        ("var", "later = 3\nvar later = 0\n"),
        ("val", "later = 3\nval later = 0\n"),
        ("typed var", "later = 3\nvar later: i64 = 0\n"),
        ("compound", "later += 3\nvar later = 0\n"),
        ("beside main", "later = 3\nvar later = 0\nfn main():\n    print(later)\n"),
    ] {
        let error = parse(source).expect_err(what);
        assert!(
            error.contains("top-level assignment to `later` at line 1 appears before its declaration at line 2"),
            "{what}: {error}"
        );
    }
}

#[test]
fn both_lines_are_named_across_other_items() {
    let error = parse("val a = 1\nb = a\nfn f() -> i64:\n    a\nvar b = 0\n").unwrap_err();
    assert!(error.contains("`b` at line 2 appears before its declaration at line 5"), "{error}");
}

#[test]
fn other_orders_and_scopes_stay_legal() {
    for source in [
        "var later = 0\nlater = 3\n",
        "var later = 0\nlater = 3\nlater += 1\n",
        "script_name = 3\nprint(script_name)\n",
        "later = 3\nfn f() -> i64:\n    var later = 0\n    later\n",
        "fn f() -> i64:\n    later = 4\n    later\nvar later = 0\n",
        "other = 3\nvar later = 0\n",
    ] {
        parse(source).unwrap_or_else(|e| panic!("{source}: {e}"));
    }
}
