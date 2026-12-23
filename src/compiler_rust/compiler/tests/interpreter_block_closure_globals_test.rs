use simple_compiler::interpreter::evaluate_module;
use simple_parser::Parser;

fn eval_exit(source: &str) -> i32 {
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("source should parse");
    evaluate_module(&module.items).expect("program should succeed")
}

#[test]
fn block_closure_sequential_module_var_updates_are_not_lost() {
    let src = r#"
var counter = 0
var hooks: [fn()] = []

fn add_hook(body: fn()):
    hooks.push(body)

fn two(body: fn()):
    hooks[0]()
    body()

fn main() -> i64:
    add_hook:
        counter = counter + 10
    two:
        counter = counter + 1
    counter
"#;
    assert_eq!(eval_exit(src), 11);
}

#[test]
fn three_sequential_block_closures_chain_module_var_updates() {
    let src = r#"
var counter = 0
var hooks: [fn()] = []

fn add_hook(body: fn()):
    hooks.push(body)

fn run_all(last: fn()):
    hooks[0]()
    hooks[1]()
    last()

fn main() -> i64:
    add_hook:
        counter = counter + 10
    add_hook:
        counter = counter + 1
    run_all:
        counter = counter * 2
    counter
"#;
    assert_eq!(eval_exit(src), 22);
}

#[test]
fn block_closure_and_lambda_share_live_module_var() {
    let src = r#"
var counter = 0
var hooks: [fn()] = []

fn add_hook(body: fn()):
    hooks.push(body)

fn run_both(lam: fn()):
    hooks[0]()
    lam()

fn main() -> i64:
    add_hook:
        counter = counter + 10
    val bump = \():
        counter = counter + 5
    run_both(bump)
    counter
"#;
    assert_eq!(eval_exit(src), 15);
}

#[test]
fn block_closure_early_return_still_syncs_module_var() {
    let src = r#"
var counter = 0
var hooks: [fn() -> i64] = []

fn add_hook(body: fn() -> i64):
    hooks.push(body)

fn run_both(second: fn() -> i64) -> i64:
    val a = hooks[0]()
    val b = second()
    a + b

fn main() -> i64:
    add_hook:
        counter = counter + 10
        return counter
    val total = run_both:
        counter = counter + 1
        return counter
    if counter == 11 and total == 21: 0 else: 1
"#;
    assert_eq!(eval_exit(src), 0);
}

#[test]
fn read_only_closure_does_not_clobber_updated_module_var() {
    let src = r#"
var counter = 0
var readers: [fn() -> i64] = []

fn add_reader(body: fn() -> i64):
    readers.push(body)

fn run_writer_then_reader(writer: fn()) -> i64:
    writer()
    readers[0]()

fn main() -> i64:
    add_reader:
        counter
    val seen = run_writer_then_reader:
        counter = counter + 10
    if seen == 10 and counter == 10: 0 else: 1
"#;
    assert_eq!(eval_exit(src), 0);
}

#[test]
fn captured_local_var_keeps_value_semantics_while_module_var_stays_live() {
    let src = r#"
var counter = 0
var hooks: [fn() -> i64] = []

fn add_hook(body: fn() -> i64):
    hooks.push(body)

fn run_both(second: fn() -> i64) -> i64:
    val a = hooks[0]()
    val b = second()
    a + b

fn main() -> i64:
    var local_x = 5
    add_hook:
        counter = counter + 10
        local_x = local_x + 1
        local_x
    val sum = run_both:
        counter = counter + 1
        local_x
    if counter == 11 and sum == 11 and local_x == 5: 0 else: 1
"#;
    assert_eq!(eval_exit(src), 0);
}

#[test]
fn dirty_module_var_visible_to_builtin_filter_and_map_lambdas() {
    let src = r#"
var threshold = 0

fn main() -> i64:
    threshold = 5
    val xs = [1, 3, 6, 8]
    val ys = xs.filter(\x: x > threshold)
    val zs = ys.map(\x: x + threshold)
    if ys.len() == 2 and zs[0] == 11 and zs[1] == 13: 0 else: 1
"#;
    assert_eq!(eval_exit(src), 0);
}
