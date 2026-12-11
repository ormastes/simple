// Context blocks integration tests (#1305)
// Tests DSL support with implicit receiver pattern

use simple_compiler::interpreter::evaluate_module;
use simple_parser::Parser;

fn parse_and_eval(source: &str) -> Result<i32, Box<dyn std::error::Error>> {
    let mut parser = Parser::new(source);
    let module = parser.parse()?;
    Ok(evaluate_module(&module.items)?)
}

#[test]
fn test_context_basic_method_dispatch() {
    let source = r#"
class Builder:
    count: int

    fn __init__(self):
        self.count = 0

    me increment():
        self.count = self.count + 1
        return self

    fn get_count(self):
        return self.count

let builder = Builder()
context builder:
    increment()
    increment()
    increment()

main = builder.get_count()
"#;

    let result = parse_and_eval(source);
    assert_eq!(result.unwrap(), 3, "Context should have called increment 3 times");
}

#[test]
fn test_context_with_parameters() {
    let source = r#"
class ConfigDSL:
    port: int

    fn __init__(self):
        self.port = 0

    me set_port(p):
        self.port = p
        return self

    fn get_port(self):
        return self.port

let cfg = ConfigDSL()
context cfg:
    set_port(8080)

main = cfg.get_port()
"#;

    let result = parse_and_eval(source);
    assert_eq!(result.unwrap(), 8080, "Context should set port to 8080");
}

#[test]
fn test_context_fluent_chaining() {
    let source = r#"
class Calculator:
    value: int

    fn __init__(self):
        self.value = 0

    me add(n):
        self.value = self.value + n
        return self

    me multiply(n):
        self.value = self.value * n
        return self

    fn get(self):
        return self.value

let calc = Calculator()
context calc:
    add(5)
    multiply(2)

main = calc.get()
"#;

    let result = parse_and_eval(source);
    // (0 + 5) * 2 = 10
    assert_eq!(result.unwrap(), 10, "Context should chain operations");
}

#[test]
fn test_context_scope_isolation() {
    let source = r#"
class Counter:
    value: int

    fn __init__(self):
        self.value = 0

    me set(v):
        self.value = v
        return self

    fn get(self):
        return self.value

let obj1 = Counter()
let obj2 = Counter()

context obj1:
    set(10)

context obj2:
    set(20)

main = obj1.get() + obj2.get()
"#;

    let result = parse_and_eval(source);
    // 10 + 20 = 30
    assert_eq!(result.unwrap(), 30, "Context should isolate scopes");
}

#[test]
fn test_context_class_instance_mutates_fields_and_reads_self() {
    let source = r#"
class CounterContext:
    count: i64

    me add(n: i64):
        self.count = self.count + n

    fn current(self) -> i64:
        return self.count

var ctx = CounterContext(count: 0)
var seen = 0
context ctx:
    add(2)
    add(3)
    seen = current()
main = ctx.count * 10 + seen
"#;

    assert_eq!(
        parse_and_eval(source).unwrap(),
        55,
        "ClassInstance context should persist me-mutations and bind self for field reads"
    );
}

#[test]
fn test_class_instance_method_missing_receives_name_and_args() {
    let source = r#"
class EchoProxy:
    tag: text

    fn method_missing(name: text, args: [text]) -> text:
        "handled:{name}:{args.len()}"

    fn real() -> text:
        "real:{self.tag}"

val proxy = EchoProxy(tag: "p")
var failures = 0
if proxy.lookup_user() != "handled:lookup_user:0":
    failures = failures + 1
if proxy.greet("Bob", "Ann") != "handled:greet:2":
    failures = failures + 2
if proxy.real() != "real:p":
    failures = failures + 4
main = failures
"#;

    assert_eq!(
        parse_and_eval(source).unwrap(),
        0,
        "ClassInstance method_missing should receive the method name and forwarded arguments"
    );
}

#[test]
fn test_class_instance_method_missing_with_block_param_receives_nil() {
    let source = r#"
class Flexible:
    fn method_missing(self, name, args, block):
        if block == nil:
            return 42
        return 0

val f = Flexible {}
var got = 0
if f.anything() == 42:
    got = 1
main = got
"#;

    assert_eq!(
        parse_and_eval(source).unwrap(),
        1,
        "Four-parameter method_missing(self, name, args, block) should still receive block = nil"
    );
}

#[test]
fn test_context_class_instance_dispatches_method_missing() {
    let source = r#"
class EchoProxy:
    tag: text

    fn method_missing(name: text, args: [text]) -> text:
        "handled:{name}:{args.len()}"

val proxy = EchoProxy(tag: "p")
var out = ""
context proxy:
    out = greet("Ann")
var rc = 0
if out != "handled:greet:1":
    rc = 1
main = rc
"#;

    assert_eq!(
        parse_and_eval(source).unwrap(),
        0,
        "context block on a ClassInstance should dispatch undefined methods through method_missing"
    );
}

#[test]
fn test_context_value_struct_persists_mutations() {
    let source = r#"
struct ValCounter:
    count: i64

impl ValCounter:
    me add(n: i64):
        self.count = self.count + n

fn run() -> i64:
    var c = ValCounter(count: 1)
    context c:
        add(4)
    c.count

main = run()
"#;

    assert_eq!(
        parse_and_eval(source).unwrap(),
        5,
        "Value-struct (Value::Object) context should still write updated self back to the binding"
    );
}
