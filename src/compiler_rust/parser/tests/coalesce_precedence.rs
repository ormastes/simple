//! Precedence and left-operand rules for `??` in the Rust seed parser.
//!
//! Regression tests for `seed_reads_coalesce_with_other_precedence_2026-12-25`,
//! mirroring `test/01_unit/compiler/parser/coalesce_precedence_spec.spl`:
//! `??` is weaker than arithmetic, bit operators and ranges, stronger than
//! comparisons, shifts, `in`, `not in`, `is`, `not`, `and`, `or` and `|>`,
//! and right-associative. An unparenthesized operator expression directly left
//! of `??` is an error, except `*p` (dereference).

use simple_parser::ast::{BinOp, Expr, Node, UnaryOp};
use simple_parser::Parser;

fn show(expr: &Expr) -> String {
    match expr {
        Expr::Identifier(name) => name.clone(),
        Expr::Integer(n) => n.to_string(),
        Expr::Coalesce { expr, default } => format!("({} ?? {})", show(expr), show(default)),
        Expr::Binary { op, left, right } => {
            let sym = match op {
                BinOp::Eq => "==",
                BinOp::NotEq => "!=",
                BinOp::Lt => "<",
                BinOp::Gt => ">",
                BinOp::LtEq => "<=",
                BinOp::GtEq => ">=",
                BinOp::ShiftLeft => "<<",
                BinOp::ShiftRight => ">>",
                BinOp::In => "in",
                BinOp::NotIn => "not in",
                BinOp::Is => "is",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::PipeForward => "|>",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::Pow => "**",
                BinOp::BitOr => "|",
                BinOp::BitAnd => "&",
                BinOp::BitXor => "xor",
                other => return format!("({} {other:?} {})", show(left), show(right)),
            };
            format!("({} {sym} {})", show(left), show(right))
        }
        Expr::Range { start, end, .. } => {
            let s = start.as_deref().map(show).unwrap_or_default();
            let e = end.as_deref().map(show).unwrap_or_default();
            format!("({s} .. {e})")
        }
        Expr::Unary { op, operand } => {
            let tag = match op {
                UnaryOp::Not => "not",
                UnaryOp::Neg => "-",
                UnaryOp::BitNot => "~",
                UnaryOp::Ref => "&",
                UnaryOp::RefMut => "&mut",
                UnaryOp::Deref => "*",
                other => return format!("({other:?} {})", show(operand)),
            };
            format!("({tag} {})", show(operand))
        }
        Expr::Call { callee, args } => {
            let rendered: Vec<String> = args.iter().map(|a| show(&a.value)).collect();
            format!("[{} {}]", show(callee), rendered.join(" "))
        }
        Expr::Cast { expr, .. } => format!("(cast {})", show(expr)),
        other => format!("{other:?}"),
    }
}

fn tree(source: &str) -> String {
    let mut parser = Parser::new(source);
    match parser.parse() {
        Err(_) => "refused".to_string(),
        Ok(module) => {
            assert_eq!(module.items.len(), 1, "expected 1 item for `{source}`: {:?}", module.items);
            match &module.items[0] {
                Node::Expression(expr) => show(expr),
                other => panic!("expected expression for `{source}`, got {other:?}"),
            }
        }
    }
}

#[test]
fn coalesce_is_stronger_than_comparisons_shifts_in_and_is() {
    for op in ["==", "!=", "<", ">", "<=", ">=", "<<", ">>", "in", "not in", "is"] {
        assert_eq!(
            tree(&format!("a ?? b {op} c")),
            format!("((a ?? b) {op} c)"),
            "failed for right `{op}`"
        );
        assert_eq!(
            tree(&format!("c {op} a ?? b")),
            format!("(c {op} (a ?? b))"),
            "failed for left `{op}`"
        );
    }
}

#[test]
fn coalesce_is_stronger_than_and_or_not_and_pipe() {
    assert_eq!(tree("a ?? b and c"), "((a ?? b) and c)");
    assert_eq!(tree("a ?? b or c"), "((a ?? b) or c)");
    assert_eq!(tree("c and a ?? b"), "(c and (a ?? b))");
    assert_eq!(tree("not a ?? b"), "(not (a ?? b))");
    assert_eq!(tree("a ?? b |> f"), "((a ?? b) |> f)");
}

#[test]
fn coalesce_is_weaker_than_arithmetic_bit_ops_and_ranges_on_right() {
    for op in ["+", "-", "*", "/", "%", "**", "|", "&", "xor"] {
        assert_eq!(
            tree(&format!("a ?? b {op} c")),
            format!("(a ?? (b {op} c))"),
            "failed for right `{op}`"
        );
    }
    assert_eq!(tree("a ?? 0..c"), "(a ?? (0 .. c))");
}

#[test]
fn coalesce_is_right_associative() {
    assert_eq!(tree("a ?? b ?? c"), "(a ?? (b ?? c))");
}

#[test]
fn coalesce_refuses_unparenthesized_operator_expressions_on_left() {
    for op in ["+", "-", "*", "/", "%", "**", "|", "&", "xor"] {
        assert_eq!(
            tree(&format!("x {op} a ?? b")),
            "refused",
            "expected refusal for `x {op} a ?? b`"
        );
    }
    for source in [
        "0..a ?? b",
        "-a ?? b",
        "~a ?? b",
        "&a ?? b",
        "&mut a ?? b",
        "a ?? x + b ?? c",
        "f(x + a ?? b)",
        "(x) + a ?? b",
        "x + (a) ?? b",
        "(a) + (b) ?? c",
        "-(a) ?? b",
        "x + *p ?? b",
    ] {
        assert_eq!(tree(source), "refused", "expected refusal for `{source}`");
    }
}

#[test]
fn coalesce_allows_dereference_on_left() {
    assert_eq!(tree("*p ?? b"), "((* p) ?? b)");
}

#[test]
fn coalesce_error_names_both_parenthesized_forms() {
    let mut parser = Parser::new("x + a ?? b");
    let err = parser.parse().expect_err("`x + a ?? b` must be refused");
    let msg = format!("{err}");
    assert!(msg.contains("(a ?? b)"), "error must suggest `x + (a ?? b)`: {msg}");
    assert!(msg.contains("(x + a) ?? b"), "error must suggest `(x + a) ?? b`: {msg}");
}

#[test]
fn coalesce_accepts_parenthesized_left_and_call_arguments() {
    assert_eq!(tree("x + (a ?? b)"), "(x + (a ?? b))");
    assert_eq!(tree("(x + a) ?? b"), "((x + a) ?? b)");
    assert_eq!(tree("((x + a)) ?? b"), "((x + a) ?? b)");
    assert_eq!(tree("(-a) ?? b"), "((- a) ?? b)");
    assert_eq!(tree("(0..a) ?? b"), "((0 .. a) ?? b)");
    assert_eq!(tree("a ?? (x + b) ?? c"), "(a ?? ((x + b) ?? c))");
    assert_eq!(tree("f(a ?? b == c)"), "[f ((a ?? b) == c)]");
    assert_eq!(tree("f(a ?? b ?? c)"), "[f (a ?? (b ?? c))]");
    assert_eq!(tree("f((x + a) ?? b)"), "[f ((x + a) ?? b)]");
    assert_eq!(tree("a as i64 ?? b"), "((cast a) ?? b)");
}

#[test]
fn coalesce_does_not_continue_from_dedented_line() {
    let mut parser = Parser::new("val x = if c:\n    a\nelse:\n    b\n?? d");
    let err = parser.parse().expect_err("dedented `?? d` must not attach to if-else");
    let _ = err;
}
