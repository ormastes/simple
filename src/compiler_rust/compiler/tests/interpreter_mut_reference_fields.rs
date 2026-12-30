//! Whole aggregate fields assigned through a `&mut` struct parameter reach the
//! caller, and so does a new value for the parameter; through a plain parameter they do not, also when it is lent on.
//! Bug: seed_interp_mut_param_aggregate_field_write_lost_2026-12-25
use simple_compiler::interpreter::evaluate_module;
use simple_parser::Parser;

const TYPES: &str = "
struct Inner:
    n: i64
struct Route:
    inner: Inner
    xs: [i64]
fn assign(r: &mut Route):
    r.inner = Inner(n: 6)
    r.xs = [7, 8]
fn pass_on(r: &mut Route):
    assign(r)
fn whole(r: &mut Route):
    r = Route(inner: Inner(n: 50), xs: [])
fn lends(r: Route) -> i64:
    assign(r)
    r.inner.n
fn lends_whole(r: Route) -> i64:
    whole(r)
    r.inner.n
fn bump(r: &mut Route):
    r.inner.n = 6
fn lends_nested(r: Route) -> i64:
    bump(r)
    r.inner.n
";

fn run(call: &str) -> i32 {
    let source = format!("{TYPES}\nvar r = Route(inner: Inner(n: 1), xs: [1])\n{call}\nmain = r.inner.n * 10 + r.xs.len()\n");
    let module = Parser::new(&source).parse().expect("fixture grammar");
    evaluate_module(&module.items).expect("evaluation")
}

#[test]
fn a_replaced_field_reaches_the_caller() {
    for call in ["assign(r)", "assign(&mut r)", "pass_on(r)"] {
        assert_eq!(run(call), 62, "{call}");
    }
}

#[test]
fn a_new_value_for_the_name_replaces_the_callers_value() {
    for call in ["whole(r)", "whole(&mut r)"] {
        assert_eq!(run(call), 500, "{call}");
    }
}

#[test]
fn a_plain_parameter_that_is_lent_on_keeps_the_callers_value() {
    for call in ["lends(r)", "lends_nested(r)", "lends_whole(r)"] {
        assert_eq!(run(call), 11, "{call}");
    }
}
