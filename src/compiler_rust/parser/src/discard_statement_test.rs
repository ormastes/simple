#[cfg(test)]
mod discard_statement {
    use crate::ast::{Expr, Node, Pattern};

    fn stmts(src: &str) -> Vec<Node> {
        let module = crate::Parser::new(src).parse().expect("source must parse");
        match module.items.into_iter().next().expect("one function") {
            Node::Function(f) => f.body.statements,
            other => panic!("expected function, got {other:?}"),
        }
    }

    #[test]
    fn bare_and_parenthesized_discard_desugar_to_wildcard_let() {
        let body = stmts("fn f():\n    discard g()\n    discard(g())\n    discard 1 + 2\n    discard x\n");
        assert_eq!(body.len(), 4);
        for stmt in &body {
            match stmt {
                Node::Let(l) => {
                    assert!(matches!(l.pattern, Pattern::Wildcard));
                    assert!(l.value.is_some());
                }
                other => panic!("expected wildcard let, got {other:?}"),
            }
        }
        match &body[0] {
            Node::Let(l) => assert!(matches!(l.value, Some(Expr::Call { .. }))),
            _ => unreachable!(),
        }
        match &body[2] {
            Node::Let(l) => assert!(matches!(l.value, Some(Expr::Binary { .. }))),
            _ => unreachable!(),
        }
    }

    #[test]
    fn identifier_uses_of_discard_keep_ordinary_meaning() {
        let body = stmts("fn f():\n    var discard = 1\n    discard = discard + 1\n    discard.bump()\n    val y = discard(2)\n");
        assert!(matches!(body[1], Node::Assignment(_)), "discard = ... must stay an assignment");
        assert!(matches!(body[2], Node::Expression(Expr::MethodCall { .. })), "discard.bump() must stay a method call");
        match &body[3] {
            Node::Let(l) => {
                assert!(!matches!(l.pattern, Pattern::Wildcard));
                assert!(matches!(l.value, Some(Expr::Call { .. })));
            }
            other => panic!("val y = discard(2) must stay a call binding, got {other:?}"),
        }
    }

    #[test]
    fn discard_arity_errors_and_trailing_line_is_not_swallowed() {
        assert!(crate::Parser::new("fn f():\n    discard()\n").parse().is_err());
        let two_args = crate::Parser::new("fn f():\n    discard(1, 2)\n").parse();
        assert!(format!("{two_args:?}").contains("discard expects exactly one expression"));
        let body = stmts("fn f():\n    val x = 1\n    discard\n    val y = 2\n");
        assert_eq!(body.len(), 3);
        assert!(matches!(body[2], Node::Let(_)));
    }
}
