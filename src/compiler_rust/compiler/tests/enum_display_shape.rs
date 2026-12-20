use simple_compiler::interpreter::evaluate_module;
use simple_parser::Parser;

#[test]
fn display_distinguishes_fields_from_a_single_tuple() {
    let source = r#"
enum Sample:
    Pair(f64, f64)
    Mixed(i64, f64, text)
    Single((i64, i64))
    Plain(i64)
    Empty

fn main() -> i64:
    val pair = Sample.Pair(0.375, -3.125)
    if "{pair}" != "Sample::Pair(0.375, -3.125)": return 1
    val mixed = Sample.Mixed(7, 6.5, "tag")
    if "{mixed}" != "Sample::Mixed(7, 6.5, tag)": return 2
    val single = Sample.Single((1, 2))
    if "{single}" != "Sample::Single((1, 2))": return 3
    val plain = Sample.Plain(9)
    if "{plain}" != "Sample::Plain(9)": return 4
    val empty = Sample.Empty
    if "{empty}" != "Sample::Empty": return 5
    return 0
"#;
    let ast = Parser::new(source).parse().expect("parse");
    assert_eq!(evaluate_module(&ast.items).expect("interpret"), 0);
}

#[test]
fn local_fields_preserve_nested_values_and_pattern_binding() {
    let source = r#"
fn main() -> i64:
    enum Local:
        Entry(i64, (i64, i64))
    val entry = Local.Entry(3, (4, 5))
    if "{entry}" != "Local::Entry(3, (4, 5))": return 1
    val wrapped = Some((4, 5))
    if "{wrapped}" != "Option::Some((4, 5))": return 2
    match entry:
        case Local.Entry(key, pair): return key + pair.0 + pair.1
        case _: return -1
"#;
    let ast = Parser::new(source).parse().expect("parse");
    assert_eq!(evaluate_module(&ast.items).expect("interpret"), 12);
}
