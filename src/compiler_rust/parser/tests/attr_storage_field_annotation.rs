use simple_parser::ast::Node;
use simple_parser::Parser;

fn fields_of(source: &str) -> Vec<String> {
    let module = Parser::new(source).parse().expect("attr_storage source parses");
    match &module.items[0] {
        Node::Class(c) => c.fields.iter().map(|f| f.name.clone()).collect(),
        Node::Struct(s) => s.fields.iter().map(|f| f.name.clone()).collect(),
        other => panic!("expected class or struct: {other:?}"),
    }
}

#[test]
fn class_field_pins_are_accepted_and_ignored() {
    let names = fields_of(
        "@node_tree(\"t\")\n@attr_storage(\"column\")\nclass N:\n    @attr_storage(\"sparse_hash\")\n    inferred: text\n    @attr_storage(\"direct\")\n    span: i64\n    op: i64\n",
    );
    assert_eq!(names, vec!["inferred", "span", "op"]);
}

#[test]
fn struct_field_pins_are_accepted_and_ignored() {
    let names = fields_of("struct S:\n    @attr_storage(\"column\")\n    a: i64\n    b: i64\n");
    assert_eq!(names, vec!["a", "b"]);
}

#[test]
fn unknown_field_attribute_is_still_rejected() {
    let err = Parser::new("class N:\n    @bogus_tag(\"x\")\n    a: i64\n").parse();
    assert!(err.is_err());
}

#[test]
fn struct_and_class_field_lint_allow_annotations_are_accepted() {
    let source = "pub struct CliOpts:\n    xray: bool = false\n    # reason: explicit CLI switch\n    @allow(primitive_api)\n    disable_startup_extensions: bool = false\n    @allow(primitive_api)\n    pub count: i64 = 0\n    @allow(primitive_api)\n    pub fn helper() -> bool:\n        self.disable_startup_extensions\n\nclass Boxed:\n    @allow(primitive_api)\n    var handle: i64\n    @warn(unused)\n    pub val flag: bool\n    @allow(primitive_api)\n    me reset():\n        self.handle = 0\n";
    let module = Parser::new(source).parse().expect("@allow on fields and methods must parse");
    match &module.items[0] {
        Node::Struct(s) => {
            let field_names: Vec<_> = s.fields.iter().map(|f| f.name.as_str()).collect();
            let method_names: Vec<_> = s.methods.iter().map(|m| m.name.as_str()).collect();
            assert_eq!(field_names, vec!["xray", "disable_startup_extensions", "count"]);
            assert_eq!(method_names, vec!["helper"]);
        }
        other => panic!("expected struct: {other:?}"),
    }
    match &module.items[1] {
        Node::Class(c) => {
            let field_names: Vec<_> = c.fields.iter().map(|f| f.name.as_str()).collect();
            let method_names: Vec<_> = c.methods.iter().map(|m| m.name.as_str()).collect();
            assert_eq!(field_names, vec!["handle", "flag"]);
            assert_eq!(method_names, vec!["reset"]);
        }
        other => panic!("expected class: {other:?}"),
    }
}

#[test]
fn compile_targets_file_parses_with_field_allow_annotation() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../app/io/_CliCompile/compile_targets.spl");
    let source = std::fs::read_to_string(&path).expect("read compile_targets.spl");
    Parser::new(&source).parse().expect("compile_targets.spl must parse cleanly");
}
