use simple_parser::{ast::Node, Parser};

#[test]
fn outer_allow_attribute_preserves_public_value_parsing() {
    let module = Parser::new("@allow(primitive_api)\npub val X: text = \"y\"\n")
        .parse()
        .expect("an outer lint allowance may precede a public value");

    assert_eq!(module.items.len(), 1);
    let Node::Let(binding) = &module.items[0] else {
        panic!("expected the public value binding, found {:?}", module.items[0]);
    };
    assert!(binding.value.is_some(), "the initializer must survive parsing");
}

#[test]
fn outer_allow_attribute_does_not_hide_invalid_public_value() {
    assert!(Parser::new("@allow(primitive_api)\npub val X: text = [\n")
        .parse()
        .is_err());
}
