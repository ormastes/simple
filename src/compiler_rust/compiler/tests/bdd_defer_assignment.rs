use simple_compiler::interpreter::evaluate_module;
use simple_parser::Parser;

#[test]
fn inline_defer_updates_outer_local() {
    let source = r#"
var captured = -1
describe "defer":
    it "writes":
        var items = [7, 11]
        var seen = 0
        if items.len() == 2:
            val read = \: items[0]
            defer:
                seen = read()
            items[0] = 9
        captured = seen
main = captured
"#;
    let module = Parser::new(source).parse().expect("parse");
    assert_eq!(evaluate_module(&module.items).expect("eval"), 7);
}

#[test]
fn example_defers_run_last_in_first_out() {
    let source = r#"
var captured = 0
describe "defer":
    it "orders":
        defer:
            captured = captured * 10 + 1
        defer:
            captured = captured * 10 + 2
        captured = 3
main = captured
"#;
    let module = Parser::new(source).parse().expect("parse");
    assert_eq!(evaluate_module(&module.items).expect("eval"), 321);
}

#[test]
fn named_function_defer_preserves_snapshot() {
    let source = r#"
fn capture_on_defer() -> i64:
    var items = [7, 11]
    var seen = 0
    if items.len() == 2:
        val read = \: items[0]
        defer:
            seen = read()
        items[0] = 9
    seen
main = capture_on_defer()
"#;
    let module = Parser::new(source).parse().expect("parse");
    assert_eq!(evaluate_module(&module.items).expect("eval"), 7);
}

#[test]
fn loop_defers_run_on_continue_and_break() {
    let source = r#"
var captured = -1
describe "defer":
    it "exits":
        var count = 0
        var i = 0
        while i < 3:
            i = i + 1
            defer:
                count = count + 1
            if i == 1:
                continue
            break
        captured = count
main = captured
"#;
    let module = Parser::new(source).parse().expect("parse");
    assert_eq!(evaluate_module(&module.items).expect("eval"), 2);
}
