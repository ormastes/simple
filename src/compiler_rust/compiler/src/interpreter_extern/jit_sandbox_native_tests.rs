use super::*;
use simple_parser::ast::Node;

const FIB: &str = "fn fib(n: i64) -> i64:\n    if n < 2:\n        return n\n    fib(n - 1) + fib(n - 2)\n";

/// Interpreter state holding the host functions of a test.
struct Host {
    env: Env,
    functions: HashMap<String, Arc<FunctionDef>>,
    classes: HashMap<String, Arc<ClassDef>>,
    enums: Enums,
    impl_methods: ImplMethods,
}

impl Host {
    fn new(source: &str) -> Self {
        let mut functions = HashMap::new();
        if !source.is_empty() {
            let module = Parser::new(source).parse().expect("host source parses");
            for item in module.items {
                if let Node::Function(f) = item {
                    functions.insert(f.name.clone(), Arc::new(f));
                }
            }
        }
        Self {
            env: Env::new(),
            functions,
            classes: HashMap::new(),
            enums: HashMap::new(),
            impl_methods: HashMap::new(),
        }
    }

    fn invoke(&mut self, handle: i64, name: &str) -> i64 {
        let result = rt_jit_sandbox_invoke(
            &[Value::Int(handle), Value::text(name)],
            &mut self.env,
            &mut self.functions,
            &mut self.classes,
            &self.enums,
            &self.impl_methods,
        )
        .expect("invoke");
        match result {
            Value::Int(status) => status,
            other => panic!("status must be an integer, got {other:?}"),
        }
    }
}

fn create(imports: &str) -> i64 {
    match rt_jit_sandbox_create(&[Value::text(imports)]).expect("create") {
        Value::Int(handle) => handle,
        other => panic!("handle must be an integer, got {other:?}"),
    }
}

fn compile(handle: i64, source: &str) -> String {
    match rt_jit_sandbox_compile(&[
        Value::Int(handle),
        Value::text(source),
        Value::text(TRUST_TRUSTED_BUNDLE),
    ])
    .expect("compile")
    {
        Value::Str(text) => text.as_str().to_string(),
        other => panic!("compile must return text, got {other:?}"),
    }
}

fn compiled(imports: &str, source: &str) -> i64 {
    let handle = create(imports);
    assert!(handle > 0, "sandbox creation failed for imports '{imports}'");
    let error = compile(handle, source);
    assert_eq!(error, "", "source must compile:\n{source}");
    handle
}

fn set_budget(handle: i64, steps: i64, micros: i64) {
    rt_jit_sandbox_set_budget(&[Value::Int(handle), Value::Int(steps), Value::Int(micros), Value::Int(0)])
        .expect("set_budget");
}

fn arg_i64(handle: i64, value: i64) {
    rt_jit_sandbox_arg_i64(&[Value::Int(handle), Value::Int(value)]).expect("arg_i64");
}

fn arg_bool(handle: i64, value: bool) {
    rt_jit_sandbox_arg_bool(&[Value::Int(handle), Value::Bool(value)]).expect("arg_bool");
}

fn arg_text(handle: i64, value: &str) {
    rt_jit_sandbox_arg_text(&[Value::Int(handle), Value::text(value)]).expect("arg_text");
}

fn arg_any(handle: i64, value: Value) {
    rt_jit_sandbox_arg_any(&[Value::Int(handle), value]).expect("arg_any");
}

fn result_i64(handle: i64) -> i64 {
    match rt_jit_sandbox_result_i64(&[Value::Int(handle)]).expect("result_i64") {
        Value::Int(v) => v,
        other => panic!("{other:?}"),
    }
}

fn result_bool(handle: i64) -> bool {
    match rt_jit_sandbox_result_bool(&[Value::Int(handle)]).expect("result_bool") {
        Value::Bool(v) => v,
        other => panic!("{other:?}"),
    }
}

fn result_text(handle: i64) -> String {
    match rt_jit_sandbox_result_text(&[Value::Int(handle)]).expect("result_text") {
        Value::Str(text) => text.as_str().to_string(),
        other => panic!("{other:?}"),
    }
}

fn result_any(handle: i64) -> Value {
    rt_jit_sandbox_result_any(&[Value::Int(handle)]).expect("result_any")
}

fn error_text(handle: i64) -> String {
    match rt_jit_sandbox_error(&[Value::Int(handle)]).expect("error") {
        Value::Str(text) => text.as_str().to_string(),
        other => panic!("{other:?}"),
    }
}

fn steps_used(handle: i64) -> i64 {
    match rt_jit_sandbox_steps_used(&[Value::Int(handle)]).expect("steps_used") {
        Value::Int(v) => v,
        other => panic!("{other:?}"),
    }
}

/// Call `name(arg)` with no host functions; returns (status, i64 result).
fn call1(handle: i64, name: &str, arg: i64) -> (i64, i64) {
    arg_i64(handle, arg);
    let status = Host::new("").invoke(handle, name);
    (status, result_i64(handle))
}

fn cleanup(handle: i64) {
    assert_eq!(
        rt_jit_sandbox_cleanup(&[Value::Int(handle)]).expect("cleanup"),
        Value::Int(0)
    );
}

#[test]
fn compiles_and_runs_and_counts_steps() {
    let h = compiled("", FIB);
    assert_eq!(call1(h, "fib", 20), (0, 6765));
    // One tick per function entry: fib(20) makes 21891 calls.
    assert_eq!(steps_used(h), 21891);
    assert_eq!(error_text(h), "");
    cleanup(h);
}

#[test]
fn extern_outside_the_allow_list_is_a_compile_error() {
    let evil = "extern fn rt_env_get(name: text) -> text\nfn leak(n: i64) -> i64:\n    val v = rt_env_get(\"HOME\")\n    v.len()\n";
    let h = create("");
    let error = compile(h, evil);
    assert_eq!(error, "sandbox: extern 'rt_env_get' is not in the import allow-list");
    assert_eq!(
        rt_jit_sandbox_has_function(&[Value::Int(h), Value::text("leak")]).unwrap(),
        Value::Bool(false)
    );
    arg_i64(h, 0);
    assert_eq!(Host::new("").invoke(h, "leak"), STATUS_CALL_ERROR);
    cleanup(h);

    // An unused extern declaration is refused as well.
    let h = create("");
    let error = compile(
        h,
        "extern fn rt_env_get(name: text) -> text\nfn ok(n: i64) -> i64:\n    n\n",
    );
    assert_eq!(error, "sandbox: extern 'rt_env_get' is not in the import allow-list");
    cleanup(h);
}

#[test]
fn allow_list_rejects_names_the_seed_runtime_does_not_have() {
    assert_eq!(create("definitely_not_a_runtime_symbol"), -1);
    assert_eq!(create("system"), -1, "a libc name is not a seed runtime symbol");
    assert_eq!(create("bad-name"), -1);
    assert_eq!(create("host:"), -1);
}

#[test]
fn runaway_loop_stops_at_the_step_limit() {
    let h = compiled(
        "",
        "fn spin(n: i64) -> i64:\n    var i = 0\n    while true:\n        i = i + 1\n    i\n",
    );
    set_budget(h, 100_000, 0);
    let (status, _) = call1(h, "spin", 0);
    assert_eq!(status, TRAP_STEPS);
    assert_eq!(error_text(h), "script execution step limit reached");
    assert_eq!(steps_used(h), 100_000);
    // The instance stays usable and the next task gets a full budget.
    let (status, _) = call1(h, "spin", 0);
    assert_eq!(status, TRAP_STEPS);
    cleanup(h);
}

#[test]
fn step_limit_is_exact() {
    let source = "fn count(n: i64) -> i64:\n    var i = 0\n    while i < n:\n        i = i + 1\n    i\n";
    let h = compiled("", source);
    // One tick for the entry and one per back-edge.
    set_budget(h, 11, 0);
    assert_eq!(call1(h, "count", 10), (0, 10));
    assert_eq!(steps_used(h), 11);
    set_budget(h, 10, 0);
    assert_eq!(call1(h, "count", 10).0, TRAP_STEPS);
    set_budget(h, 0, 0);
    assert_eq!(call1(h, "count", 0).0, TRAP_STEPS);
    cleanup(h);
}

#[test]
fn runaway_loop_stops_at_the_deadline() {
    let h = compiled(
        "",
        "fn spin(n: i64) -> i64:\n    var i = 0\n    while true:\n        i = i + 1\n    i\n",
    );
    set_budget(h, i64::MAX, 50_000);
    let start = std::time::Instant::now();
    let (status, _) = call1(h, "spin", 0);
    assert_eq!(status, TRAP_DEADLINE);
    assert_eq!(error_text(h), "script execution deadline reached");
    assert!(start.elapsed() < std::time::Duration::from_secs(5));
    cleanup(h);
}

#[test]
fn integer_division_by_zero_is_a_trap_code() {
    let h = compiled(
        "",
        "fn div(n: i64) -> i64:\n    10 / n\n\nfn rem(n: i64) -> i64:\n    10 % n\n",
    );
    assert_eq!(call1(h, "div", 0).0, TRAP_DIV_ZERO);
    assert_eq!(error_text(h), "integer division by zero");
    assert_eq!(call1(h, "rem", 0).0, TRAP_DIV_ZERO);
    assert_eq!(call1(h, "div", 5), (0, 2));
    assert_eq!(call1(h, "rem", 3), (0, 1));
    cleanup(h);
}

#[test]
fn integer_overflow_wraps_without_a_signal() {
    let h = compiled(
        "",
        "fn neg_div(n: i64) -> i64:\n    n / (0 - 1)\n\nfn neg_rem(n: i64) -> i64:\n    n % (0 - 1)\n\nfn twice(n: i64) -> i64:\n    n * 2\n",
    );
    assert_eq!(call1(h, "neg_div", i64::MIN), (0, i64::MIN));
    assert_eq!(call1(h, "neg_rem", i64::MIN), (0, 0));
    assert_eq!(call1(h, "twice", i64::MAX), (0, -2));
    cleanup(h);
}

#[test]
fn unbounded_recursion_is_a_stack_trap() {
    let h = compiled("", "fn down(n: i64) -> i64:\n    down(n + 1) + 1\n");
    set_budget(h, i64::MAX, 0);
    let (status, _) = call1(h, "down", 0);
    assert_eq!(status, TRAP_STACK);
    assert_eq!(error_text(h), "stack overflow");
    // With a small step budget the same source stops on steps first.
    set_budget(h, 1000, 0);
    assert_eq!(call1(h, "down", 0).0, TRAP_STEPS);
    cleanup(h);
}

#[test]
fn text_crosses_the_boundary_both_ways() {
    let h = compiled(
        "",
        "fn greet(name: text) -> text:\n    \"hi \" + name\n\nfn size(name: text, extra: i64) -> i64:\n    name.len() + extra\n",
    );
    arg_text(h, "page");
    assert_eq!(Host::new("").invoke(h, "greet"), 0);
    assert_eq!(result_text(h), "hi page");
    arg_text(h, "abc");
    arg_i64(h, 4);
    assert_eq!(Host::new("").invoke(h, "size"), 0);
    assert_eq!(result_i64(h), 7);
    cleanup(h);
}

#[test]
fn argument_mismatch_is_a_call_error() {
    let h = compiled("", FIB);
    assert_eq!(Host::new("").invoke(h, "fib"), STATUS_CALL_ERROR);
    arg_text(h, "x");
    assert_eq!(Host::new("").invoke(h, "fib"), STATUS_CALL_ERROR);
    arg_i64(h, 1);
    assert_eq!(Host::new("").invoke(h, "no_such"), STATUS_CALL_ERROR);
    // Staged arguments never leak into the next call.
    assert_eq!(call1(h, "fib", 10), (0, 55));
    cleanup(h);
}

#[test]
fn compiled_code_calls_host_functions() {
    let host_source = "fn host_add(a: i64, b: i64) -> i64:\n    a + b\n\nfn host_tag(s: text, id: i64) -> text:\n    \"<\" + s + \">\"\n\nfn host_flag(n: i64) -> bool:\n    n > 3\n";
    let page = "extern fn host_add(a: i64, b: i64) -> i64\nextern fn host_tag(s: text, id: i64) -> text\nextern fn host_flag(n: i64) -> bool\n\nfn run(n: i64) -> i64:\n    host_add(n, 40)\n\nfn tag(s: text) -> text:\n    host_tag(s + \"!\", 7)\n\nfn flag(n: i64) -> i64:\n    if host_flag(n):\n        return 1\n    0\n";
    let h = compiled("host:host_add, host:host_tag host:host_flag", page);
    let mut host = Host::new(host_source);
    arg_i64(h, 2);
    assert_eq!(host.invoke(h, "run"), 0);
    assert_eq!(result_i64(h), 42);
    arg_text(h, "div");
    assert_eq!(host.invoke(h, "tag"), 0);
    assert_eq!(result_text(h), "<div!>");
    arg_i64(h, 9);
    assert_eq!(host.invoke(h, "flag"), 0);
    assert_eq!(result_i64(h), 1);
    arg_i64(h, 1);
    assert_eq!(host.invoke(h, "flag"), 0);
    assert_eq!(result_i64(h), 0);
    cleanup(h);
}

#[test]
fn host_function_failure_is_a_trap_code() {
    let page = "extern fn host_missing(a: i64) -> i64\nfn run(n: i64) -> i64:\n    host_missing(n)\n";
    let h = compiled("host:host_missing", page);
    arg_i64(h, 1);
    assert_eq!(Host::new("").invoke(h, "run"), TRAP_HOST);
    assert_eq!(error_text(h), "host function 'host_missing' failed: runtime: host function 'host_missing' is not defined in the calling interpreter");

    // A host function that returns the wrong type is refused too.
    let page = "extern fn host_text(a: i64) -> i64\nfn run(n: i64) -> i64:\n    host_text(n)\n";
    let h2 = compiled("host:host_text", page);
    arg_i64(h2, 1);
    assert_eq!(
        Host::new("fn host_text(a: i64) -> text:\n    \"x\"\n").invoke(h2, "run"),
        TRAP_HOST
    );
    cleanup(h);
    cleanup(h2);
}

#[test]
fn module_level_initializer_runs_inside_the_budget() {
    let source = "fn spin() -> i64:\n    var i = 0\n    while true:\n        i = i + 1\n    i\n\nvar seed: i64 = spin()\n\nfn get(n: i64) -> i64:\n    seed + n\n";
    let h = compiled("", source);
    set_budget(h, 50_000, 0);
    assert_eq!(call1(h, "get", 1).0, TRAP_STEPS);
    assert_eq!(
        error_text(h),
        "module initializer failed: script execution step limit reached"
    );
    // The instance is poisoned: its globals were never initialised.
    assert_eq!(call1(h, "get", 1).0, STATUS_CALL_ERROR);
    cleanup(h);
}

#[test]
fn language_runtime_symbols_cannot_be_declared_by_the_module() {
    // These link for codegen's own calls, but source may not name them: it
    // could pass its own arguments to an allocator or a raw-pointer reader.
    for (name, decl) in [
        ("rt_alloc", "extern fn rt_alloc(size: i64) -> i64"),
        ("rt_string_free", "extern fn rt_string_free(s: text) -> i64"),
        ("rt_cstring_to_text", "extern fn rt_cstring_to_text(p: i64) -> text"),
        ("rt_panic", "extern fn rt_panic(p: i64, n: i64) -> i64"),
    ] {
        let h = create("");
        let error = compile(h, &format!("{decl}\nfn f(n: i64) -> i64:\n    n\n"));
        assert_eq!(
            error,
            format!("sandbox: extern '{name}' is not in the import allow-list")
        );
        cleanup(h);
    }
    // The host can still grant one by name.
    let h = create("rt_string_len");
    assert!(h > 0);
    cleanup(h);
}

#[test]
fn step_limit_is_exact_across_calls() {
    // Mutual recursion cannot be inlined, so every call is one entry tick
    // charged to the fuel cell: even(10) enters 11 functions.
    let source = "fn even(n: i64) -> i64:\n    if n == 0:\n        return 1\n    odd(n - 1)\n\nfn odd(n: i64) -> i64:\n    if n == 0:\n        return 0\n    even(n - 1)\n";
    let h = compiled("", source);
    set_budget(h, 11, 0);
    assert_eq!(call1(h, "even", 10), (0, 1));
    assert_eq!(steps_used(h), 11);
    set_budget(h, 10, 0);
    assert_eq!(call1(h, "even", 10).0, TRAP_STEPS);
    cleanup(h);
}

#[test]
fn register_fuel_survives_a_slice_refill() {
    // More iterations than one fuel slice, in a call-free loop.
    let source = "fn count(n: i64) -> i64:\n    var i = 0\n    while i < n:\n        i = i + 1\n    i\n";
    let h = compiled("", source);
    set_budget(h, 100_001, 0);
    assert_eq!(call1(h, "count", 100_000), (0, 100_000));
    assert_eq!(steps_used(h), 100_001);
    set_budget(h, 100_000, 0);
    assert_eq!(call1(h, "count", 100_000).0, TRAP_STEPS);
    assert_eq!(steps_used(h), 100_000);
    cleanup(h);
}

#[test]
fn print_is_not_linked_unless_the_host_allows_it() {
    // `print` lowers to runtime symbols codegen declares itself, so the MIR
    // does not name them: the module links, and the call lands on the denied
    // stub instead of the process stdout.
    let source = "fn shout(n: i64) -> i64:\n    print(\"page\")\n    n\n";
    let h = create("");
    let error = compile(h, source);
    if error.is_empty() {
        assert_eq!(call1(h, "shout", 1).0, TRAP_DENIED_IMPORT);
        assert_eq!(error_text(h), "call to an import outside the allow-list");
    } else {
        assert!(error.ends_with("is not in the import allow-list"), "{error}");
    }
    cleanup(h);

    // The host can grant it by naming the native symbols.
    let h = compiled("rt_print_str rt_print_value rt_println_str rt_println_value", source);
    assert_eq!(call1(h, "shout", 1), (0, 1));
    cleanup(h);
}

#[test]
fn banned_constructs_are_compile_errors() {
    let h = create("");
    let error = compile(h, "fn f(n: i64) -> i64:\n    n +\n");
    assert!(error.starts_with("parse: "), "{error}");
    cleanup(h);
    let h = create("");
    let error = compile(h, "fn f(n: i64) -> i64:\n    no_such_function(n)\n");
    assert!(!error.is_empty());
    cleanup(h);
    let h = compiled("", FIB);
    assert_eq!(
        compile(h, FIB),
        "sandbox: a module is already compiled in this instance"
    );
    cleanup(h);
}

/// Which of the three measured type holes the strict checker closes. A hole
/// that still compiles is a named checker gap, not a sandbox pass.
#[test]
fn type_checker_runs_and_its_known_gaps_are_pinned() {
    let wrong_return = "fn f(n: i64) -> i64:\n    \"text\"\n";
    let h = create("");
    assert_ne!(
        compile(h, wrong_return),
        "",
        "a text body for an i64 function must be refused"
    );
    cleanup(h);

    let cases = [
        (
            "val reassignment",
            "fn f(n: i64) -> i64:\n    val a: i64 = 1\n    a = n\n    a\n",
        ),
        (
            "i64 == text",
            "fn f(n: i64) -> i64:\n    if n == \"1\":\n        return 1\n    0\n",
        ),
        (
            "i64 condition",
            "fn f(n: i64) -> i64:\n    if n:\n        return 1\n    0\n",
        ),
        ("text + i64", "fn f(n: i64) -> i64:\n    val s: text = n\n    s.len()\n"),
    ];
    let mut report = Vec::new();
    for (label, source) in cases {
        let h = create("");
        let error = compile(h, source);
        assert_ne!(error, "", "type check must refuse '{label}'");
        report.push(format!(
            "{label}: {}",
            if error.is_empty() { "ACCEPTED" } else { "refused" }
        ));
        cleanup(h);
    }
    eprintln!("sandbox type-check coverage: {}", report.join("; "));

    let leak = "class Q:\n    y: i64\n\nfn id(x: any) -> any:\n    x\n\nfn f(n: i64) -> i64:\n    val a: i64 = id(Q(y: n))\n    a\n";
    let h = create("");
    assert_ne!(compile(h, leak), "", "any-to-scalar address leak must be refused");
    cleanup(h);
}

/// The benign corpus the language runtime subset is derived from. Every
/// program must compile and run with an EMPTY allow-list.
const CORPUS: &[(&str, &str, i64, i64)] = &[
    ("fib", FIB, 15, 610),
    (
        "sp",
        "struct P:\n    x: i64\n    y: i64\n\nfn inc(a: i64) -> i64:\n    a + 1\n\nfn rd(p: P) -> i64:\n    inc(p.x) + p.y\n\nfn sp(n: i64) -> i64:\n    rd(P(x: n, y: 2))\n",
        5,
        8,
    ),
    ("cpush", "fn cpush(n: i64) -> i64:\n    val g: fn(i64) -> i64 = \\x: x + 1\n    var xs: [i64] = []\n    xs.push(g(n))\n    xs[0]\n", 4, 5),
    ("cjoin", "fn cjoin(n: i64) -> i64:\n    val s = [\"1\", \"2\", \"{n}\"].join(\",\")\n    s.len()\n", 3, 5),
    ("cmap", "fn cmap(n: i64) -> i64:\n    val g: fn(i64) -> i64 = \\x: x * 2\n    val ys = [1, 2, n].map(g)\n    ys[2]\n", 4, 8),
    (
        "ep",
        "struct P:\n    x: i64\n\nenum E:\n    A\n\nimpl E:\n    fn peek(self, p: P) -> i64:\n        p.x\n\nfn ep(n: i64) -> i64:\n    E.A.peek(P(x: n))\n",
        9,
        9,
    ),
    (
        "t",
        "struct P:\n    x: i64\n    y: i64\n\nfn t(n: i64) -> i64:\n    val p: P = P(x: n, y: 2)\n    match p.x:\n        7: p.x * p.y\n        _: 0\n",
        7,
        14,
    ),
    (
        "sum",
        "fn sum(n: i64) -> i64:\n    var xs: [i64] = []\n    var i = 0\n    while i < n:\n        xs.push(i)\n        i = i + 1\n    var s = 0\n    for x in xs:\n        s = s + x\n    s + xs.len()\n",
        10,
        55,
    ),
    (
        "words",
        "fn words(n: i64) -> i64:\n    val s = \"a,b,c\"\n    val parts = s.split(\",\")\n    val joined = \"n={n} parts={parts.len()}\"\n    joined.len() + parts.len()\n",
        3,
        14,
    ),
    (
        "lookup",
        "fn lookup(n: i64) -> i64:\n    var d: Dict<text, i64> = {}\n    d[\"a\"] = n\n    d[\"b\"] = n * 2\n    d[\"a\"] + d[\"b\"]\n",
        4,
        12,
    ),
    (
        "apply",
        "fn apply(n: i64) -> i64:\n    val k = 3\n    val f: fn(i64) -> i64 = \\x: x * k\n    f(n)\n",
        5,
        15,
    ),
    (
        "pick",
        "enum Shape:\n    Circle(r: i64)\n    Square(s: i64)\n\nfn area(sh: Shape) -> i64:\n    match sh:\n        case Shape.Circle(r): r * r * 3\n        case Shape.Square(s): s * s\n\nfn pick(n: i64) -> i64:\n    area(Shape.Square(n)) + area(Shape.Circle(1))\n",
        4,
        19,
    ),
    (
        "opt",
        "fn half(n: i64) -> i64?:\n    if n % 2 == 0:\n        return Some(n / 2)\n    None\n\nfn opt(n: i64) -> i64:\n    val h = half(n)\n    if h.is_some():\n        return h.unwrap()\n    0 - 1\n",
        8,
        4,
    ),
    (
        "upper",
        "fn upper(n: i64) -> i64:\n    val s = \"Hello\"\n    val u = s.to_upper()\n    if u == \"HELLO\" and s.contains(\"ell\") and s.starts_with(\"He\"):\n        return s.substring(1, 3).len() + n\n    0\n",
        1,
        3,
    ),
    (
        "cls",
        "class Counter:\n    count: i64\n\n    me bump(by: i64):\n        self.count = self.count + by\n\n    fn value() -> i64:\n        self.count\n\nfn cls(n: i64) -> i64:\n    var c = Counter(count: 1)\n    c.bump(n)\n    c.value()\n",
        4,
        5,
    ),
];

/// Prints the imports the corpus references. Run with
/// `cargo test -p simple-compiler --lib corpus_import_dump -- --ignored --nocapture`
/// and review every name before adding it to `LANGUAGE_RUNTIME`.
#[test]
#[ignore]
fn corpus_import_dump() {
    let mut all: Vec<String> = Vec::new();
    for (entry, source, arg, expected) in CORPUS {
        let handle = create_sandbox("", true).expect("create");
        let sandbox = SANDBOXES.lock().unwrap().get(&handle).cloned().unwrap();
        match compile_in_sandbox(&sandbox, source, true) {
            Ok(imports) => {
                for name in imports {
                    if !all.contains(&name) {
                        all.push(name);
                    }
                }
            }
            Err(error) => {
                eprintln!("CORPUS-BROKEN '{entry}' does not compile: {error}");
                continue;
            }
        }
        let got = call1(handle, entry, *arg);
        if got != (0, *expected) {
            eprintln!(
                "CORPUS-BROKEN '{entry}' returned {got:?}, expected (0, {expected}): {}",
                error_text(handle)
            );
        }
    }
    all.sort();
    eprintln!("CORPUS-IMPORTS {}", all.join(" "));
}

#[test]
fn benign_corpus_runs_with_an_empty_allow_list() {
    for (entry, source, arg, expected) in CORPUS {
        let h = create("");
        let error = compile(h, source);
        assert_eq!(error, "", "corpus '{entry}' must compile with no allow-list");
        assert_eq!(call1(h, entry, *arg), (0, *expected), "corpus '{entry}'");
        cleanup(h);
    }
}

#[test]
fn field_access_on_nil_is_a_trap_code() {
    let source =
        "struct P:\n    x: i64\n\nfn g(n: i64) -> P?:\n    None\n\nfn f(n: i64) -> i64:\n    val p = g(n)\n    p.x\n";
    let h = compiled("", source);
    assert_eq!(call1(h, "f", 1).0, TRAP_CODE);
    assert_eq!(error_text(h), "runtime trap in compiled code");
    cleanup(h);
}

#[test]
fn loops_run_without_the_pool_safepoint_import() {
    let source = "fn count(n: i64) -> i64:\n    var i = 0\n    while i < n:\n        i = i + 1\n    i\n";
    let handle = create_sandbox("", false).expect("create");
    let sandbox = SANDBOXES.lock().unwrap().get(&handle).cloned().unwrap();
    let imports = compile_in_sandbox(&sandbox, source, false).expect("compile");
    assert!(
        !imports.iter().any(|name| name.starts_with("rt_pool_safepoint")),
        "{imports:?}"
    );
    assert_eq!(call1(handle, "count", 1000), (0, 1000));
    cleanup(handle);
}

#[test]
fn hostile_or_unknown_trust_is_refused_before_compiling() {
    let h = create("");
    for (trust, expected) in [
        (
            TRUST_HOSTILE_PAGE,
            "sandbox: hostile page source is refused: compiled code is not memory-safe for ill-typed source yet (TODO 588, 589)",
        ),
        ("", "sandbox: unknown trust level ''"),
        ("HostilePage", "sandbox: unknown trust level 'HostilePage'"),
    ] {
        let result = rt_jit_sandbox_compile(&[Value::Int(h), Value::text(FIB), Value::text(trust)]).expect("compile");
        assert_eq!(result, Value::text(expected));
    }
    assert_eq!(
        rt_jit_sandbox_has_function(&[Value::Int(h), Value::text("fib")]).unwrap(),
        Value::Bool(false)
    );
    // The trust argument is required.
    assert!(rt_jit_sandbox_compile(&[Value::Int(h), Value::text(FIB)]).is_err());
    cleanup(h);
}

#[test]
fn oversized_source_is_refused_before_parsing() {
    let mut source = String::from("fn f(n: i64) -> i64:\n    n\n");
    while source.len() <= 256 * 1024 {
        source.push_str("# padding padding padding padding padding padding padding\n");
    }
    let h = create("");
    let error = compile(h, &source);
    assert!(
        error.starts_with("sandbox: source is ") && error.ends_with("more than the 262144 byte limit"),
        "{error}"
    );
    cleanup(h);
}

#[test]
fn a_long_operator_chain_is_an_error_not_a_host_stack_overflow() {
    // 60,000 terms: just under the source limit. Either it compiles or the
    // compiler runs out of host stack and reports it; the test process lives.
    let mut source = String::from("fn f(n: i64) -> i64:\n    n");
    for _ in 0..60_000 {
        source.push_str(" + 1");
    }
    source.push('\n');
    let h = create("");
    let error = compile(h, &source);
    if error.is_empty() {
        set_budget(h, 1000, 0);
        assert_eq!(call1(h, "f", 1), (0, 60_001));
    } else {
        assert_eq!(
            error,
            "sandbox: source nests too deeply for the compiler (host stack exhausted)"
        );
    }
    cleanup(h);
}

#[test]
fn a_failed_compile_leaves_no_half_built_module() {
    let h = create("");
    assert!(compile(h, "fn f(n: i64) -> i64:\n    n +\n").starts_with("parse: "));
    // A source error before code generation keeps the instance usable.
    assert_eq!(compile(h, FIB), "");
    assert_eq!(call1(h, "fib", 10), (0, 55));
    cleanup(h);
}

/// Sources that try to put a value of one representation into a slot of
/// another. Every one must be refused by `rt_jit_sandbox_compile`.
const FORGES: &[(&str, &str)] = &[
    ("let", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    val p: P = n\n    p.x\n"),
    ("assign", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    var p: P = P(x: 1)\n    p = n\n    p.x\n"),
    ("parameter", "struct P:\n    x: i64\n\nfn g(p: P) -> i64:\n    p.x\n\nfn f(n: i64) -> i64:\n    g(n)\n"),
    ("any", "struct P:\n    x: i64\n\nfn id(x: any) -> any:\n    x\n\nfn f(n: i64) -> i64:\n    val p: P = id(n)\n    p.x\n"),
    ("return", "struct P:\n    x: i64\n\nfn mk(n: i64) -> P:\n    return n\n\nfn f(n: i64) -> i64:\n    mk(n).x\n"),
    ("tail return", "struct P:\n    x: i64\n\nfn mk(n: i64) -> P:\n    n\n\nfn f(n: i64) -> i64:\n    mk(n).x\n"),
    ("struct field", "struct P:\n    x: i64\n\nstruct Q:\n    p: P\n\nfn f(n: i64) -> i64:\n    val q = Q(p: n)\n    q.p.x\n"),
    ("field assign", "struct P:\n    x: i64\n\nstruct Q:\n    p: P\n\nfn f(n: i64) -> i64:\n    var q = Q(p: P(x: 1))\n    q.p = n\n    q.p.x\n"),
    ("array literal", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    val xs: [P] = [n]\n    xs[0].x\n"),
    ("array push", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    var xs: [P] = []\n    xs.push(n)\n    xs[0].x\n"),
    ("dict store", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    var d: Dict<text, P> = {}\n    d[\"a\"] = n\n    d[\"a\"].x\n"),
    ("option payload", "struct P:\n    x: i64\n\nfn g(n: i64) -> P?:\n    Some(n)\n\nfn f(n: i64) -> i64:\n    g(n).unwrap().x\n"),
    ("closure capture", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    val p: P = n\n    val g = \\k: p.x + k\n    g(1)\n"),
    ("function slot", "fn f(n: i64) -> i64:\n    val g: fn(i64) -> i64 = n\n    g(1)\n"),
    ("cast", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    val p = n as P\n    p.x\n"),
    ("global", "struct P:\n    x: i64\n\nvar keep: P = 4096\n\nfn f(n: i64) -> i64:\n    keep.x\n"),
    ("text slot", "fn f(n: i64) -> i64:\n    val s: text = n\n    s.len()\n"),
    ("array slot", "fn f(n: i64) -> i64:\n    val xs: [i64] = n\n    xs[0]\n"),
    ("struct to struct", "struct P:\n    x: i64\n\nstruct Big:\n    a: i64\n    b: i64\n    c: i64\n\nfn f(n: i64) -> i64:\n    val p: P = P(x: n)\n    val b: Big = p\n    b.c\n"),
    ("field on any", "fn id(x: any) -> any:\n    x\n\nfn f(n: i64) -> i64:\n    id(n).x\n"),
    ("enum payload", "struct P:\n    x: i64\n\nenum E:\n    A(p: P)\n    B(k: i64)\n\nfn f(n: i64) -> i64:\n    val e = E.A(n)\n    match e:\n        case E.A(p): p.x\n        case E.B(k): k\n"),
    ("dict insert", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    var d: Dict<text, P> = {}\n    d.insert(\"a\", n)\n    d[\"a\"].x\n"),
    ("array insert", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    var xs: [P] = []\n    xs.insert(0, n)\n    xs[0].x\n"),
    ("text array push", "fn f(n: i64) -> i64:\n    var xs: [text] = []\n    xs.push(n)\n    xs[0].len()\n"),
    ("function laundering", "struct P:\n    x: i64\n\nfn takes(p: P) -> i64:\n    p.x\n\nfn id(x: any) -> any:\n    x\n\nfn f(n: i64) -> i64:\n    val g = id(takes)\n    g(n)\n"),
    ("function to any slot", "struct P:\n    x: i64\n\nfn takes(p: P) -> i64:\n    p.x\n\nfn f(n: i64) -> i64:\n    val g: any = takes\n    g(n)\n"),
    ("method argument", "struct P:\n    x: i64\n\nclass Box:\n    p: P\n\n    me put(q: P):\n        self.p = q\n\nfn f(n: i64) -> i64:\n    var b = Box(p: P(x: 1))\n    b.put(n)\n    b.p.x\n"),
    ("nested array", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    val xs: [[P]] = [[n]]\n    xs[0][0].x\n"),
    ("tuple element", "struct P:\n    x: i64\n\nfn f(n: i64) -> i64:\n    val t: (P, i64) = (n, 1)\n    t.0.x\n"),
    // A heap value read as an integer is its address.
    ("heap to scalar", "struct Q:\n    y: i64\n\nfn f(n: i64) -> i64:\n    val a: i64 = Q(y: n)\n    a\n"),
    // Methods of an enum take arguments like any other function.
    ("enum method read", "struct P:\n    x: i64\n\nenum E:\n    A\n\nimpl E:\n    fn peek(self, p: P) -> i64:\n        p.x\n\nfn f(n: i64) -> i64:\n    E.A.peek(n)\n"),
    ("enum method write", "class P:\n    x: i64\n\n    me set(v: i64):\n        self.x = v\n\nenum E:\n    A\n\nimpl E:\n    fn poke(self, p: P, v: i64):\n        p.set(v)\n\nfn f(n: i64) -> i64:\n    E.A.poke(n, 4242)\n    0\n"),
    ("heap into a scalar array", "struct Q:\n    y: i64\n\nfn f(n: i64) -> i64:\n    var xs: [i64] = []\n    xs.push(Q(y: n))\n    xs[0]\n"),
    ("heap cast to scalar", "struct Q:\n    y: i64\n\nfn f(n: i64) -> i64:\n    Q(y: n) as i64\n"),
    ("method through any", "struct P:\n    x: i64\n\nenum E:\n    A\n\nimpl E:\n    fn peek(self, p: P) -> i64:\n        p.x\n\nfn f(n: i64) -> i64:\n    val e: any = E.A\n    e.peek(n)\n"),
    ("method on i64", "struct P:\n    x: i64\n\nimpl i64:\n    fn peek(self, p: P) -> i64:\n        p.x\n\nfn f(n: i64) -> i64:\n    n.peek(n)\n"),
    ("method on text", "struct P:\n    x: i64\n\nimpl text:\n    fn peek(self, p: P) -> i64:\n        p.x\n\nfn f(n: i64) -> i64:\n    \"a\".peek(n)\n"),
    // The reviewer's chain: leak an address, then read through it.
    ("leak and peek", "struct Q:\n    y: i64\n\nstruct P:\n    x: i64\n\nenum E:\n    A\n\nimpl E:\n    fn peek(self, p: P) -> i64:\n        p.x\n\nfn f(n: i64) -> i64:\n    val a: i64 = Q(y: 1234567)\n    E.A.peek(a)\n"),
    // Passing a value struct to an `any` parameter is refused statically (`E-ANY-VALUE-STRUCT`).
    ("any value struct to scalar", "struct Q:\n    y: i64\n\nfn id(x: any) -> any:\n    x\n\nfn f(n: i64) -> i64:\n    val a: i64 = id(Q(y: n))\n    a\n"),
    ("any class to scalar", "class Q:\n    y: i64\n\nfn id(x: any) -> any:\n    x\n\nfn f(n: i64) -> i64:\n    val a: i64 = id(Q(y: n))\n    a\n"),
    ("untyped closure to scalar", "class Q:\n    y: i64\n\nfn f(n: i64) -> i64:\n    val g = \\x: Q(y: x)\n    g(n)\n"),
    ("val reassignment", "fn f(n: i64) -> i64:\n    val a: i64 = 1\n    a = n\n    a\n"),
    ("incompatible comparison", "fn f(n: i64) -> i64:\n    if n == \"1\":\n        return 1\n    0\n"),
    ("non-boolean condition", "fn f(n: i64) -> i64:\n    if n:\n        return 1\n    0\n"),
    // A match on an `any` value checked the variant index only, so a B value
    // matched an A pattern and bound B's payload as A's (re-review of 61763460b0a).
    ("enum confusion", "enum A:\n    Hold(i64)\n\nenum B:\n    Num(any)\n\nfn f(n: i64) -> i64:\n    val v: any = B.Num(5)\n    match v:\n        case A.Hold(p):\n            return 77\n        case _:\n            return -1\n    0\n"),
    ("enum confusion read", "struct Q:\n    y: i64\n\nstruct P:\n    x: i64\n\nstruct Holder:\n    raw: i64\n\nstruct Boxed:\n    inner: P\n\nenum A:\n    Hold(Boxed)\n\nenum B:\n    Num(any)\n\nfn f(n: i64) -> i64:\n    val target = Q(y: 1234567)\n    val leak: any = target\n    val addr: i64 = leak\n    val h = Holder(raw: addr + n)\n    val v: any = B.Num(h)\n    match v:\n        case A.Hold(b):\n            return b.inner.x\n        case _:\n            return -1\n    0\n"),
    ("enum confusion write", "struct Q:\n    y: i64\n\nclass P:\n    x: i64\n\n    me set(v: i64):\n        self.x = v\n\nstruct Holder:\n    raw: i64\n\nstruct Boxed:\n    inner: P\n\nenum A:\n    Hold(Boxed)\n\nenum B:\n    Num(any)\n\nfn f(n: i64) -> i64:\n    val target = Q(y: 1234567)\n    val leak: any = target\n    val addr: i64 = leak\n    val h = Holder(raw: addr + n)\n    val v: any = B.Num(h)\n    match v:\n        case A.Hold(b):\n            b.inner.set(4242)\n            return target.y\n        case _:\n            return -1\n    0\n"),
];

/// Prints what lowering holds at every flow of the forges and the corpus.
/// `cargo test -p simple-compiler --lib sandbox_flow_dump -- --ignored --nocapture`
#[test]
#[ignore]
fn sandbox_flow_dump() {
    use crate::hir::analysis::sandbox_type_guard::dump_sandbox_flows;
    let benign = CORPUS.iter().map(|(name, source, _, _)| (*name, *source));
    for (name, source) in FORGES.iter().copied().chain(benign) {
        let ast = match Parser::new(source).parse() {
            Ok(ast) => ast,
            Err(error) => {
                eprintln!("FLOW [{name}] parse error {error:?}");
                continue;
            }
        };
        if let Err(error) = simple_type::check(&ast.items) {
            eprintln!("FLOW [{name}] type error {error:?}");
            continue;
        }
        match hir::lower(&ast) {
            Ok(module) => {
                let violations = crate::hir::analysis::sandbox_type_guard::check_sandbox_types(&module);
                eprintln!("VERDICT [{name}] {} {:?}", violations.len(), violations.first());
                for line in dump_sandbox_flows(&module) {
                    eprintln!("FLOW [{name}] {line}");
                }
            }
            Err(error) => eprintln!("FLOW [{name}] hir error {error:?}"),
        }
    }
}

#[test]
fn every_forge_is_refused_at_compile_time() {
    // Never invoked: a forge that compiled would dereference its value.
    let mut admitted = Vec::new();
    for (name, source) in FORGES {
        let h = create("");
        let error = compile(h, source);
        if error.is_empty() {
            admitted.push(*name);
        } else if !(error.starts_with("sandbox: type: ") || error.starts_with("hir: ") || error.starts_with("type: ")) {
            panic!("forge '{name}' was refused for an unrelated reason: {error}");
        }
        cleanup(h);
    }
    assert!(admitted.is_empty(), "forges that still compile: {admitted:?}");
}

#[test]
fn the_let_forge_names_the_slot_and_the_value() {
    let h = create("");
    let err = compile(h, FORGES[0].1);
    assert!(
        err == "sandbox: type: let: a value of type int64 cannot be bound to struct P (function 'f')"
            || (err.contains("E-SCALAR-FOR-CLASS-ARG")
                && err.contains("`p`")
                && err.contains("struct `P`")
                && err.contains("`i64`")),
        "unexpected error: {err}"
    );
    cleanup(h);
}

#[test]
fn guest_sized_allocations_that_cannot_exist_are_memory_traps() {
    // 1 << 62 elements or repetitions: the size overflows. It used to end the
    // process (`str.repeat`) or wrap to a short buffer and write past it
    // (`[0; n]`, SIGSEGV after corrupting the heap).
    for (name, source) in [
        ("text repeat", "fn f(n: i64) -> i64:\n    val s = \"ab\".repeat(n)\n    s.len()\n"),
        ("array repeat", "fn f(n: i64) -> i64:\n    val xs = [0; n]\n    xs.len()\n"),
    ] {
        let h = compiled("", source);
        set_budget(h, 1_000_000, 0);
        assert_eq!(call1(h, "f", 1 << 62).0, 3, "{name}: {}", error_text(h));
        assert_eq!(error_text(h), "script execution memory limit reached", "{name}");
        cleanup(h);
    }
}

#[test]
fn a_long_runtime_call_stops_at_the_deadline() {
    // One `contains` over 65,536 elements of 4 MiB that differ in the last
    // byte: about 256 GB of comparison inside a single runtime call, which
    // the deadline check after the call cannot stop.
    let source = "fn f(n: i64) -> i64:\n    val s = \"a\".repeat(4194304)\n    val t = \"a\".repeat(4194303) + \"b\"\n    val xs = [s; n]\n    if xs.contains(t):\n        return 1\n    0\n";
    let h = compiled("", source);
    set_budget(h, 20_000_000, 50_000);
    let started = std::time::Instant::now();
    assert_eq!(call1(h, "f", 65_536).0, 2, "{}", error_text(h));
    assert!(started.elapsed() < std::time::Duration::from_secs(1), "{:?}", started.elapsed());
    cleanup(h);
}

#[test]
fn a_long_sort_stops_at_the_deadline() {
    // Sorting four million texts is seconds inside one runtime call.
    let source = "fn build(n: i64) -> [text]:\n    var xs: [text] = []\n    var i = 0\n    while i < n:\n        xs.push(\"k{(i * 7919) % n}\")\n        i = i + 1\n    xs\n\nfn unsorted(n: i64) -> i64:\n    build(n).len()\n\nfn sorted(n: i64) -> i64:\n    build(n).sorted().len()\n";
    assert_sort_stops_at_the_deadline(source, 4_000_000);
}

#[test]
fn a_long_packed_f64_sort_stops_at_the_deadline() {
    // Packed [f64] arrays sort on their own branch of rt_array_sort.
    let source = "fn build(n: i64) -> [f64]:\n    var xs: [f64] = []\n    var i = 0\n    while i < n:\n        xs.push(((i * 7919) % n) * 1.5)\n        i = i + 1\n    xs\n\nfn unsorted(n: i64) -> i64:\n    build(n).len()\n\nfn sorted(n: i64) -> i64:\n    build(n).sorted().len()\n";
    assert_sort_stops_at_the_deadline(source, 16_000_000);
}

/// `sorted(n)` in `source` must stop at a deadline set a tenth of the way
/// into its sort; `unsorted(n)` measures the build alone.
fn assert_sort_stops_at_the_deadline(source: &str, n: i64) {
    let timed = |name: &str, micros: i64| -> (i64, std::time::Duration) {
        let h = compiled("", source);
        set_budget(h, 200_000_000, micros);
        let started = std::time::Instant::now();
        let status = call1(h, name, n).0;
        let elapsed = started.elapsed();
        assert!(status == 0 || status == 2, "{name}: {status} {}", error_text(h));
        cleanup(h);
        (status, elapsed)
    };
    let (status, build) = timed("unsorted", 0);
    assert_eq!(status, 0);
    let (status, full) = timed("sorted", 0);
    assert_eq!(status, 0);
    let sort = full.saturating_sub(build);
    assert!(sort > std::time::Duration::from_millis(200), "sort too quick to measure: {sort:?}");
    // The deadline falls a tenth of the way into the sort.
    let (status, stopped) = timed("sorted", (build + sort / 10).as_micros() as i64);
    assert_eq!(status, 2);
    assert!(stopped < build + sort / 2, "stopped after {stopped:?}; build {build:?}, sort {sort:?}");
}

#[test]
fn a_deeply_nested_result_is_refused_not_a_host_stack_overflow() {
    let source = "fn f(n: i64) -> any:\n    var x: any = [1]\n    var i = 0\n    while i < n:\n        x = [x]\n        i = i + 1\n    x\n";
    let h = compiled("", source);
    set_budget(h, 20_000_000, 0);
    assert_eq!(call1(h, "f", 400_000).0, 5);
    assert_eq!(error_text(h), "result nests deeper than 1024 levels");
    // A shallow result still crosses.
    assert_eq!(call1(h, "f", 3).0, 0);
    cleanup(h);
}

#[test]
fn cleanup_frees_what_the_module_allocated() {
    let source = "var keep: text = \"\"\n\nfn f(n: i64) -> i64:\n    var s = \"abcdefgh\"\n    var i = 0\n    while i < 22:\n        s = s + s\n        i = i + 1\n    keep = s\n    s.len()\n";
    let h = compiled("", source);
    assert_eq!(call1(h, "f", 0), (0, 32 * 1024 * 1024));
    extern "C" {
        fn rt_heap_live_bytes() -> i64;
    }
    // SAFETY: a counter read.
    let before = unsafe { rt_heap_live_bytes() };
    cleanup(h);
    let freed = before - unsafe { rt_heap_live_bytes() };
    // `keep` alone is 32 MiB; other tests allocate concurrently.
    assert!(freed >= 24 * 1024 * 1024, "freed {freed} bytes");
}

#[test]
fn many_mid_sized_comparisons_stop_at_the_deadline() {
    // Each comparison is short (60,000 bytes, or a 100,000-element array),
    // but one `contains` makes millions of them: comparison work is charged
    // and polled, not only a single long compare.
    for (name, source, n) in [
        (
            "texts",
            "fn f(n: i64) -> i64:\n    val s = \"a\".repeat(60000)\n    val t = \"a\".repeat(59999) + \"b\"\n    val xs = [s; n]\n    if xs.contains(t):\n        return 1\n    0\n",
            4_000_000,
        ),
        (
            "arrays",
            "fn f(n: i64) -> i64:\n    var a: [i64] = []\n    var i = 0\n    while i < 100000:\n        a.push(0)\n        i = i + 1\n    var b: [i64] = []\n    i = 0\n    while i < 99999:\n        b.push(0)\n        i = i + 1\n    b.push(1)\n    val xs = [a; n]\n    if xs.contains(b):\n        return 1\n    0\n",
            100_000,
        ),
    ] {
        let h = compiled("", source);
        set_budget(h, 20_000_000, 50_000);
        let started = std::time::Instant::now();
        assert_eq!(call1(h, "f", n).0, 2, "{name}: {}", error_text(h));
        assert!(started.elapsed() < std::time::Duration::from_secs(1), "{name}: {:?}", started.elapsed());
        cleanup(h);
    }
}

#[test]
fn runtime_functions_linked_without_the_deadline_thunk() {
    // Every language-runtime function is linked through `runtime_thunk`
    // except these, whose ABI it cannot carry (float or more than six
    // parameters, or no signature on record). Their deadline is read at the
    // next fuel slice instead; the ones that loop over guest data either
    // poll (sorted, unique, comparisons inside count/last_index_of) or are
    // one pass over memory the budget bounds. A new name here needs that
    // review.
    const REVIEWED: &[&str] = &[
        "rt_array_all", "rt_array_all_truthy", "rt_array_any", "rt_array_any_truthy", "rt_array_concat",
        "rt_array_count", "rt_array_enumerate", "rt_array_fill", "rt_array_flatten", "rt_array_join",
        "rt_array_last_index_of", "rt_array_max", "rt_array_min", "rt_array_new_with_cap",
        "rt_array_new_with_cap_bool", "rt_array_new_with_cap_i64", "rt_array_new_with_cap_text",
        "rt_array_push_grow", "rt_array_range", "rt_array_sort_desc", "rt_array_sorted", "rt_array_sum",
        "rt_array_take", "rt_array_unique", "rt_array_zip", "rt_dict_entries", "rt_dict_free",
        "rt_dict_get_i64_raw", "rt_dict_set_i64_raw", "rt_for_iterable", "rt_option_float_pack",
        "rt_range_inclusive", "rt_string_parse_int", "rt_text_to_bytes", "rt_tuple_free",
        // Packed [f64] element access: float ABI, constant time.
        "rt_typed_f64_at", "rt_typed_f64_push", "rt_typed_f64_set", "rt_value_as_float",
        "rt_value_float",
        // Float-ABI scalar conversions: constant time, no guest-data loop.
        "rt_float_array_numeric_input", "rt_raw_f32_to_string",
    ];
    let unreviewed: Vec<&str> = LANGUAGE_RUNTIME
        .iter()
        .copied()
        .filter(|name| !name.starts_with("rt_math_") && !REVIEWED.contains(name))
        .filter(|name| !crate::codegen::jit_sandbox::runtime_thunk_supported(name))
        .collect();
    assert!(unreviewed.is_empty(), "{unreviewed:?}");
}

#[test]
fn the_stack_limit_fails_closed_near_the_stack_floor() {
    let low = thread_stack_low().expect("Linux reports the thread's stack floor");
    // Too close to the floor for the reserve: no limit, so invoke refuses.
    assert_eq!(stack_limit_for(low + STACK_RESERVE_BYTES), None);
    // Far above it: a limit at most SANDBOX_STACK_BYTES below `here`.
    let here = low + STACK_RESERVE_BYTES + 4 * SANDBOX_STACK_BYTES;
    assert_eq!(stack_limit_for(here), Some(here - SANDBOX_STACK_BYTES));
}

/// Stands in for a runtime function with a panicking bug: the panic reaches
/// an `extern "C"` edge, where Rust aborts the process unless the sandbox's
/// panic hook leaves the sandbox first.
extern "C" fn panicking_runtime_call(_n: i64) -> i64 {
    panic!("runtime bug reached from guest data")
}

#[test]
fn a_runtime_panic_is_a_code_trap_and_the_host_survives() {
    // Its own thread: the panic leaves that thread's panic count raised.
    std::thread::spawn(|| {
        let panic_once = || {
            let h = compiled("", "fn f(n: i64) -> i64:\n    n\n");
            let sandbox = SANDBOXES.lock().unwrap().get(&h).cloned().expect("live handle");
            sandbox.inner.lock().unwrap().functions.get_mut("f").expect("f").ptr = panicking_runtime_call as usize;
            let (status, _) = call1(h, "f", 1);
            assert_eq!(status, TRAP_CODE);
            let error = error_text(h);
            assert!(error.contains("runtime bug reached from guest data"), "error: {error}");
            // The module may be half way through any state change: poisoned.
            assert_ne!(call1(h, "f", 1).0, 0);
            cleanup(h);
        };
        panic_once();
        // A second panic on the same thread is contained the same way.
        panic_once();
        // The host's own panics still unwind and are caught.
        assert!(std::panic::catch_unwind(|| panic!("host panic")).is_err());
        // And the thread still runs sandboxed code.
        let h = compiled("", "fn f(n: i64) -> i64:\n    n + 1\n");
        assert_eq!(call1(h, "f", 41), (0, 42));
        cleanup(h);
    })
    .join()
    .expect("the host thread survives");
}

#[test]
fn a_compiler_panic_is_an_error_and_the_host_survives() {
    std::thread::spawn(|| {
        crate::codegen::jit_sandbox::install_process_hooks();
        let outcome: Result<i64, i64> = run_guarded(|| panic!("compiler bug reached from guest source"));
        assert_eq!(outcome, Err(TRAP_CODE));
        let message = crate::codegen::jit_sandbox::take_panic_message();
        assert_eq!(message.as_deref(), Some("compiler bug reached from guest source"));
    })
    .join()
    .expect("the host thread survives");
}

/// A dense integer `match` lowers to a MIR `Switch`; a negative arm used to
/// panic Cranelift's switch builder (an `i64` key sign-extended past the
/// discriminant's range), refusing the module as a compiler panic.
#[test]
fn a_dense_match_with_negative_arms_compiles_and_dispatches() {
    let source = "fn pick(x: i64) -> i64:\n    val r = match x:\n        case -2: 20\n        case -1: 10\n        case 0: 30\n        case 1: 40\n        case 2: 50\n        case _: 7\n    r\n";
    let handle = compiled("", source);
    for (input, want) in [
        (-2, 20),
        (-1, 10),
        (0, 30),
        (1, 40),
        (2, 50),
        (3, 7),
        (-3, 7),
        (i64::MIN, 7),
        (i64::MAX, 7),
    ] {
        assert_eq!(call1(handle, "pick", input), (0, want), "pick({input})");
    }
    cleanup(handle);
}

/// A dense integer `match` with a duplicate arm (`case 1:` twice) used to make
/// Cranelift's switch builder panic ("set the same entry twice"), which aborts
/// the host under `panic = "abort"`. Match arms are tried in order, so the
/// first `case 1:` wins and the duplicate is unreachable.
#[test]
fn a_dense_match_with_a_duplicate_arm_compiles_and_first_arm_wins() {
    let source = "fn pick(x: i64) -> i64:\n    val r = match x:\n        case 0: 30\n        case 1: 40\n        case 1: 99\n        case 2: 50\n        case 3: 60\n        case _: 7\n    r\n";
    let handle = compiled("", source);
    for (input, want) in [(0, 30), (1, 40), (2, 50), (3, 60), (4, 7), (-1, 7)] {
        assert_eq!(call1(handle, "pick", input), (0, want), "pick({input})");
    }
    cleanup(handle);
}

#[test]
fn bool_and_any_cross_the_boundary_both_ways() {
    let host_source = concat!(
        "fn host_flip(flag: bool) -> bool:\n    not flag\n\n",
        "fn host_wrap(x: any) -> any:\n    [x, true, \"ok\"]\n"
    );
    let page = concat!(
        "extern fn host_flip(flag: bool) -> bool\n",
        "extern fn host_wrap(x: any) -> any\n\n",
        "fn flip_and_check(flag: bool) -> bool:\n    host_flip(flag)\n\n",
        "fn id_any(x: any) -> any:\n    x\n\n",
        "fn wrap_any(x: any) -> any:\n    host_wrap(x)\n"
    );
    let h = compiled("host:host_flip host:host_wrap", page);
    let mut host = Host::new(host_source);

    arg_bool(h, true);
    assert_eq!(host.invoke(h, "flip_and_check"), 0);
    assert!(!result_bool(h));
    assert_eq!(result_i64(h), 0);
    assert_eq!(result_any(h), Value::Bool(false));

    arg_bool(h, false);
    assert_eq!(host.invoke(h, "flip_and_check"), 0);
    assert!(result_bool(h));
    assert_eq!(result_i64(h), 1);

    // Bidirectional `any` round-trip for scalar, bool, text, nil, and nested arrays/dicts.
    let mut dict = crate::value::DictMap::new();
    dict.insert("k".to_string(), Value::Int(99));
    let nested = Value::array(vec![
        Value::Int(42),
        Value::Bool(true),
        Value::text("hello"),
        Value::Nil,
        Value::Dict(Arc::new(dict)),
    ]);
    for sample in [
        Value::Int(i64::MAX),
        Value::Bool(true),
        Value::text("page-script"),
        Value::Nil,
        nested.clone(),
    ] {
        arg_any(h, sample.clone());
        assert_eq!(host.invoke(h, "id_any"), 0, "id_any({sample:?}): {}", error_text(h));
        assert_eq!(result_any(h), sample);
    }

    // Host callback receiving and returning `any` composite values.
    arg_any(h, Value::text("seed"));
    assert_eq!(host.invoke(h, "wrap_any"), 0, "wrap_any: {}", error_text(h));
    assert_eq!(
        result_any(h),
        Value::array(vec![Value::text("seed"), Value::Bool(true), Value::text("ok")])
    );

    // Unmarshallable host value (struct object) into `any` is rejected as a call error, not a crash.
    arg_any(
        h,
        Value::Object {
            class: "Q".to_string(),
            fields: Arc::new(HashMap::new()),
        },
    );
    assert_eq!(host.invoke(h, "id_any"), STATUS_CALL_ERROR);
    cleanup(h);
}

#[test]
fn step_limit_is_exact_across_slice_refill_with_calls() {
    // Non-tail-call recursion repeated in a calling loop: neither function
    // can use `fuel_in_register`, crosses `FUEL_SLICE`, and fits comfortably
    // within Windows' smaller Win64 stack frame budget.
    let source = concat!(
        "fn step(n: i64) -> i64:\n",
        "    if n <= 0:\n        return 0\n",
        "    step(n - 1) + 1\n",
        "\n",
        "fn run(reps: i64) -> i64:\n",
        "    var i = 0\n",
        "    var acc = 0\n",
        "    while i < reps:\n",
        "        acc = acc + step(100)\n",
        "        i = i + 1\n",
        "    acc\n"
    );
    let h = compiled("", source);
    let reps = 200;
    // run(200) pays: 1 entry tick + 200 * (101 `step` entry ticks + 1 loop back-edge tick)
    // = 20,401 ticks (> FUEL_SLICE = 16,384).
    let exact = 1 + reps * (101 + 1);
    assert!(exact > crate::codegen::jit_sandbox::FUEL_SLICE);
    set_budget(h, exact, 0);
    assert_eq!(call1(h, "run", reps), (0, reps * 100));
    assert_eq!(steps_used(h), exact);
    set_budget(h, exact - 1, 0);
    assert_eq!(call1(h, "run", reps).0, TRAP_STEPS);
    assert_eq!(steps_used(h), exact - 1);
    cleanup(h);
}

#[test]
fn any_division_by_zero_and_runtime_div_trap_return_trap_code_without_crashing_host() {
    let source = concat!(
        "fn any_div(n: i64) -> any:\n    val a: any = 10\n    val b: any = n\n    a / b\n\n",
        "fn any_mod(n: i64) -> any:\n    val a: any = 10\n    val b: any = n\n    a % b\n"
    );
    let h = compiled("", source);
    assert_eq!(call1(h, "any_div", 0).0, TRAP_DIV_ZERO);
    assert_eq!(error_text(h), "integer division by zero");
    assert_eq!(call1(h, "any_mod", 0).0, TRAP_DIV_ZERO);
    assert_eq!(call1(h, "any_div", 2).0, 0);
    assert_eq!(result_any(h), Value::Int(5));
    cleanup(h);

    extern "C" {
        fn rt_trap_div_zero(is_modulo: i64);
    }
    extern "C" fn call_rt_trap_div_zero(is_modulo: i64) -> i64 {
        unsafe { rt_trap_div_zero(is_modulo) };
        0
    }
    let h2 = compiled("", "fn f(n: i64) -> i64:\n    n\n");
    let sandbox = SANDBOXES.lock().unwrap().get(&h2).cloned().expect("live handle");
    sandbox.inner.lock().unwrap().functions.get_mut("f").expect("f").ptr = call_rt_trap_div_zero as usize;
    assert_eq!(call1(h2, "f", 0).0, TRAP_DIV_ZERO);
    assert_eq!(call1(h2, "f", 1).0, TRAP_DIV_ZERO);
    cleanup(h2);
}

#[test]
fn eight_arguments_cross_both_ways() {
    let host_source = "fn host_sum8(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64) -> i64:\n    a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7 + h * 8\n";
    let page = "extern fn host_sum8(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64) -> i64\n\nfn run(a: i64, b: i64, c: i64, d: i64, e: i64, f: i64, g: i64, h: i64) -> i64:\n    host_sum8(a, b, c, d, e, f, g, h) + h\n";
    let h = compiled("host:host_sum8", page);
    let mut host = Host::new(host_source);
    for v in 1..=8 {
        arg_i64(h, v);
    }
    assert_eq!(host.invoke(h, "run"), 0, "{}", error_text(h));
    // 1+4+9+16+25+36+49+64 = 204, plus h = 8
    assert_eq!(result_i64(h), 212);
    let seventeen = "extern fn host_seventeen(a0: i64, a1: i64, a2: i64, a3: i64, a4: i64, a5: i64, a6: i64, a7: i64, a8: i64, a9: i64, a10: i64, a11: i64, a12: i64, a13: i64, a14: i64, a15: i64, a16: i64) -> i64\nfn run(n: i64) -> i64:\n    host_seventeen(n, n, n, n, n, n, n, n, n, n, n, n, n, n, n, n, n)\n";
    let h2 = create("host:host_seventeen");
    assert!(compile(h2, seventeen).contains("more than 16 arguments"));
    cleanup(h);
    cleanup(h2);
}

#[test]
fn twelve_arguments_cross_both_ways() {
    let host_source = "fn host_sum12(a0: i64, a1: i64, a2: i64, a3: i64, a4: i64, a5: i64, a6: i64, a7: i64, a8: i64, a9: i64, a10: i64, a11: i64) -> i64:\n    a0 + a1 * 2 + a2 * 3 + a3 * 4 + a4 * 5 + a5 * 6 + a6 * 7 + a7 * 8 + a8 * 9 + a9 * 10 + a10 * 11 + a11 * 12\n";
    let page = "extern fn host_sum12(a0: i64, a1: i64, a2: i64, a3: i64, a4: i64, a5: i64, a6: i64, a7: i64, a8: i64, a9: i64, a10: i64, a11: i64) -> i64\n\nfn run(a0: i64, a1: i64, a2: i64, a3: i64, a4: i64, a5: i64, a6: i64, a7: i64, a8: i64, a9: i64, a10: i64, a11: i64) -> i64:\n    host_sum12(a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11) + a11\n";
    let h = compiled("host:host_sum12", page);
    let mut host = Host::new(host_source);
    for v in 1..=12 {
        arg_i64(h, v);
    }
    assert_eq!(host.invoke(h, "run"), 0, "{}", error_text(h));
    // sum_{k=1..12} k^2 = 12*13*25/6 = 650, plus a11 = 12
    assert_eq!(result_i64(h), 662);
    cleanup(h);
}

#[test]
fn more_than_sixty_four_host_functions_link() {
    let mut host_source = String::new();
    let mut page = String::new();
    let mut imports = Vec::new();
    for i in 0..100 {
        host_source.push_str(&format!("fn host_f{i}(n: i64) -> i64:\n    n + {i}\n\n"));
        page.push_str(&format!("extern fn host_f{i}(n: i64) -> i64\n"));
        imports.push(format!("host:host_f{i}"));
    }
    page.push_str("\nfn run(n: i64) -> i64:\n    host_f0(n) + host_f63(n) + host_f64(n) + host_f99(n)\n");
    let h = compiled(&imports.join(" "), &page);
    let mut host = Host::new(&host_source);
    arg_i64(h, 1);
    assert_eq!(host.invoke(h, "run"), 0, "{}", error_text(h));
    assert_eq!(result_i64(h), 4 + 63 + 64 + 99);
    cleanup(h);
    let too_many: Vec<String> = (0..257).map(|i| format!("host:host_g{i}")).collect();
    let refused = rt_jit_sandbox_create(&[Value::text(&too_many.join(" "))]);
    assert!(!matches!(refused, Ok(Value::Int(handle)) if handle > 0));
}

#[test]
fn more_than_one_twenty_eight_host_functions_link() {
    let mut host_source = String::new();
    let mut page = String::new();
    let mut imports = Vec::new();
    for i in 0..140 {
        host_source.push_str(&format!("fn host_h{i}(n: i64) -> i64:\n    n + {i}\n\n"));
        page.push_str(&format!("extern fn host_h{i}(n: i64) -> i64\n"));
        imports.push(format!("host:host_h{i}"));
    }
    page.push_str("\nfn run(n: i64) -> i64:\n    host_h0(n) + host_h127(n) + host_h128(n) + host_h139(n)\n");
    let h = compiled(&imports.join(" "), &page);
    let mut host = Host::new(&host_source);
    arg_i64(h, 2);
    assert_eq!(host.invoke(h, "run"), 0, "{}", error_text(h));
    assert_eq!(result_i64(h), 8 + 127 + 128 + 139);
    cleanup(h);
}

fn arg_f64(handle: i64, value: f64) {
    rt_jit_sandbox_arg_f64(&[Value::Int(handle), Value::Float(value)]).expect("arg_f64");
}

fn result_f64(handle: i64) -> f64 {
    match rt_jit_sandbox_result_f64(&[Value::Int(handle)]).expect("result_f64") {
        Value::Float(v) => v,
        other => panic!("{other:?}"),
    }
}

#[test]
fn f64_crosses_the_boundary_both_ways_including_special_values() {
    // Host-side diagnostics for add_f64 / second_f64.
    let source = concat!(
        "fn id_f64(x: f64) -> f64:\n    x\n\n",
        "fn second_f64(a: f64, b: f64) -> f64:\n    b\n\n",
        "fn add_f64(a: f64, b: f64) -> f64:\n    a + b\n\n",
        "fn is_pos(x: f64) -> bool:\n    x > 0.0\n\n",
        "fn from_int(n: i64) -> f64:\n    n * 0.5\n\n",
        "fn mixed8(a: i64, b: f64, c: f64, d: i64, e: f64, f: i64, g: f64, h: i64) -> f64:\n",
        "    b + c + e + g + (a + d + f + h) * 1.0\n"
    );
    let h = compiled("", source);
    let mut host = Host::new("");

    for sample in [
        0.0_f64,
        -0.0_f64,
        1.5_f64,
        -42.25_f64,
        f64::MAX,
        f64::MIN,
        f64::MIN_POSITIVE,
        f64::MIN_POSITIVE / 2.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ] {
        arg_f64(h, sample);
        assert_eq!(host.invoke(h, "id_f64"), 0, "id_f64({sample:?}): {}", error_text(h));
        let got = result_f64(h);
        assert_eq!(got.to_bits(), sample.to_bits(), "bit mismatch for {sample:?}");
        assert_eq!(result_any(h), Value::Float(sample));
    }

    // NaN round-trip preserves NaN and exact quiet payload bits.
    let quiet_nan = f64::from_bits(0x7ff8_0000_0000_1234);
    arg_f64(h, quiet_nan);
    assert_eq!(host.invoke(h, "id_f64"), 0);
    let got_nan = result_f64(h);
    assert!(got_nan.is_nan());
    assert_eq!(got_nan.to_bits(), quiet_nan.to_bits());

    arg_f64(h, 1.25);
    arg_f64(h, 2.5);
    assert_eq!(host.invoke(h, "second_f64"), 0);
    assert_eq!(result_f64(h), 2.5, "second_f64 failed");

    arg_f64(h, 1.25);
    arg_f64(h, 2.5);
    assert_eq!(host.invoke(h, "add_f64"), 0);
    assert_eq!(result_f64(h), 3.75);

    arg_f64(h, -0.5);
    assert_eq!(host.invoke(h, "is_pos"), 0);
    assert!(!result_bool(h));
    arg_f64(h, 0.5);
    assert_eq!(host.invoke(h, "is_pos"), 0);
    assert!(result_bool(h));

    arg_i64(h, 7);
    assert_eq!(host.invoke(h, "from_int"), 0);
    assert_eq!(result_f64(h), 3.5);

    // Exercise all 8 mixed i64/f64 argument slots (including Win64 stack slots).
    arg_i64(h, 1);
    arg_f64(h, 0.5);
    arg_f64(h, 1.5);
    arg_i64(h, 2);
    arg_f64(h, 2.25);
    arg_i64(h, 3);
    arg_f64(h, 3.75);
    arg_i64(h, 4);
    assert_eq!(host.invoke(h, "mixed8"), 0, "mixed8: {}", error_text(h));
    assert_eq!(result_f64(h), 18.0);

    cleanup(h);
}

#[test]
fn compiled_code_calls_f64_host_functions() {
    let host_source = concat!(
        "fn host_scale(x: f64) -> f64:\n    x * 2.5\n\n",
        "fn host_mix(n: i64, x: f64) -> f64:\n    n * 1.0 + x\n\n",
        "fn host_gt(a: f64, b: f64) -> bool:\n    a > b\n\n",
        "fn host_pi() -> f64:\n    3.14159\n"
    );
    let page = concat!(
        "extern fn host_scale(x: f64) -> f64\n",
        "extern fn host_mix(n: i64, x: f64) -> f64\n",
        "extern fn host_gt(a: f64, b: f64) -> bool\n",
        "extern fn host_pi() -> f64\n\n",
        "fn run_scale(x: f64) -> f64:\n    host_scale(x)\n\n",
        "fn run_mix(n: i64, x: f64) -> f64:\n    host_mix(n, x)\n\n",
        "fn run_gt(a: f64, b: f64) -> bool:\n    host_gt(a, b)\n\n",
        "fn run_pi() -> f64:\n    host_pi()\n"
    );
    let h = compiled("host:host_scale host:host_mix host:host_gt host:host_pi", page);
    let mut host = Host::new(host_source);

    arg_f64(h, 3.0);
    assert_eq!(host.invoke(h, "run_scale"), 0, "{}", error_text(h));
    assert_eq!(result_f64(h), 7.5);

    arg_i64(h, 4);
    arg_f64(h, 0.25);
    assert_eq!(host.invoke(h, "run_mix"), 0, "{}", error_text(h));
    assert_eq!(result_f64(h), 4.25);

    arg_f64(h, 2.0);
    arg_f64(h, 1.0);
    assert_eq!(host.invoke(h, "run_gt"), 0, "{}", error_text(h));
    assert!(result_bool(h));

    arg_f64(h, 1.0);
    arg_f64(h, 2.0);
    assert_eq!(host.invoke(h, "run_gt"), 0, "{}", error_text(h));
    assert!(!result_bool(h));

    assert_eq!(host.invoke(h, "run_pi"), 0, "{}", error_text(h));
    assert_eq!(result_f64(h), 3.14159);

    cleanup(h);
}

#[test]
fn f64_type_mismatches_and_function_values_are_rejected() {
    let h = compiled(
        "",
        "fn take_f64(x: f64) -> f64:\n    x\n\nfn take_i64(x: i64) -> i64:\n    x\n\nfn id_any(x: any) -> any:\n    x\n",
    );
    let mut host = Host::new("");

    // rt_jit_sandbox_arg_f64 rejects non-float values strictly.
    assert!(rt_jit_sandbox_arg_f64(&[Value::Int(h), Value::Int(1)]).is_err());
    assert!(rt_jit_sandbox_arg_f64(&[Value::Int(h), Value::text("1.0")]).is_err());
    assert!(rt_jit_sandbox_arg_f64(&[Value::Int(h), Value::Bool(true)]).is_err());

    // Staging wrong types for f64/i64 params returns STATUS_CALL_ERROR.
    arg_i64(h, 1);
    assert_eq!(host.invoke(h, "take_f64"), STATUS_CALL_ERROR);
    arg_text(h, "1.0");
    assert_eq!(host.invoke(h, "take_f64"), STATUS_CALL_ERROR);
    arg_f64(h, 1.0);
    assert_eq!(host.invoke(h, "take_i64"), STATUS_CALL_ERROR);

    // Function/closure objects cannot cross via `any` (callbacks use i64 ids).
    arg_any(
        h,
        Value::Function {
            name: "cb".to_string(),
            def: Arc::new(
                Parser::new("fn cb() -> i64:\n    1\n")
                    .parse()
                    .unwrap()
                    .items
                    .into_iter()
                    .find_map(|n| match n {
                        Node::Function(f) => Some(f),
                        _ => None,
                    })
                    .unwrap(),
            ),
            captured_env: Arc::new(Env::new()),
        },
    );
    assert_eq!(host.invoke(h, "id_any"), STATUS_CALL_ERROR);

    // Function-typed extern signature is refused at compile time.
    let h2 = create("host:host_cb");
    let err = compile(
        h2,
        "extern fn host_cb(cb: fn(i64) -> i64) -> i64\nfn run(n: i64) -> i64:\n    n\n",
    );
    assert!(err.contains("may only use i64, f64, bool, text and any"), "{err}");
    cleanup(h2);

    // 3-arg f64 host callbacks work across all slots via the uniform i64-bit ABI.
    let h3 = compiled(
        "host:host_f3",
        "extern fn host_f3(a: f64, b: f64, c: f64) -> f64\nfn run(a: f64, b: f64, c: f64) -> f64:\n    host_f3(a, b, c)\n",
    );
    let mut host3 = Host::new("fn host_f3(a: f64, b: f64, c: f64) -> f64:\n    a + b + c\n");
    arg_f64(h3, 1.25);
    arg_f64(h3, 2.5);
    arg_f64(h3, 4.75);
    assert_eq!(host3.invoke(h3, "run"), 0, "{}", error_text(h3));
    assert_eq!(result_f64(h3), 8.5);
    cleanup(h3);

    cleanup(h);
}

#[test]
fn invalid_utf8_text_is_rejected_at_sandbox_boundary() {
    // Valid multi-byte UTF-8 round-trips cleanly.
    let valid = "caf\u{00e9}\u{1f980}";
    let valid_rv = simple_runtime::value::rt_string_new(valid.as_ptr(), valid.len() as u64);
    assert_eq!(raw_text_to_value(valid_rv.to_raw() as i64), Ok(Value::text(valid)));

    // Invalid UTF-8 bytes are rejected instead of silently turning into Value::Nil / "".
    let bad_bytes: &[u8] = &[b'a', 0xff, 0xfe, b'b'];
    let bad_rv = simple_runtime::value::rt_string_new(bad_bytes.as_ptr(), bad_bytes.len() as u64);
    assert_eq!(
        raw_text_to_value(bad_rv.to_raw() as i64),
        Err("invalid UTF-8 in text value".to_string())
    );
    assert_eq!(raw_to_value(bad_rv.to_raw() as i64, Kind::Text), None);

    // Non-text RuntimeValue rejected explicitly.
    assert_eq!(
        raw_text_to_value(RuntimeValue::from_int(42).to_raw() as i64),
        Err("value is not a text object".to_string())
    );

    // End-to-end: a compiled function returning invalid UTF-8 bytes yields TRAP_CODE.
    extern "C" fn return_bad_utf8() -> i64 {
        let bad: &[u8] = &[0xc3, 0x28];
        simple_runtime::value::rt_string_new(bad.as_ptr(), bad.len() as u64).to_raw() as i64
    }
    let h = compiled("", "fn bad_text() -> text:\n    \"ok\"\n");
    let sandbox = lock_unpoisoned(&SANDBOXES).get(&h).cloned().expect("live handle");
    lock_unpoisoned(&sandbox.inner).functions.get_mut("bad_text").expect("bad_text").ptr = return_bad_utf8 as usize;
    assert_eq!(Host::new("").invoke(h, "bad_text"), TRAP_CODE);
    assert_eq!(error_text(h), "invalid UTF-8 in text value");
    assert_eq!(result_text(h), "");
    cleanup(h);
}

#[test]
fn poisoned_mutex_and_hostile_page_refusal_leave_no_stuck_lock() {
    let h = create("");
    // Hostile page refusal does not leak a lock or compile anything.
    let refused = rt_jit_sandbox_compile(&[Value::Int(h), Value::text(FIB), Value::text(TRUST_HOSTILE_PAGE)])
        .expect("compile call succeeds with refusal message");
    assert!(
        matches!(refused, Value::Str(ref s) if s.as_str().contains("hostile page source is refused")),
        "{refused:?}"
    );
    assert_eq!(
        rt_jit_sandbox_has_function(&[Value::Int(h), Value::text("fib")]).unwrap(),
        Value::Bool(false)
    );

    // Poison sandbox.inner on a separate thread and confirm recovery without cascade panic.
    let sandbox = lock_unpoisoned(&SANDBOXES).get(&h).cloned().expect("live handle");
    let poisoned_arc = sandbox.clone();
    let _ = std::thread::spawn(move || {
        let _guard = poisoned_arc.inner.lock().unwrap();
        panic!("simulated panic while holding inner lock");
    })
    .join();
    assert!(sandbox.inner.is_poisoned());
    assert_eq!(error_text(h), "");
    assert_eq!(steps_used(h), 0);
    cleanup(h);
}

#[test]
fn non_text_array_join_returns_code_trap_under_decision_39() {
    let h = compiled(
        "",
        "fn bad_join(n: i64) -> i64:\n    val s = [1, 2, n].join(\",\")\n    s.len()\n",
    );
    assert_eq!(call1(h, "bad_join", 3), (TRAP_CODE, 0));
    assert_eq!(error_text(h), "runtime trap in compiled code");
    // Scratch buffer must be empty after the trap unwind.
    assert_eq!(SANDBOX_SCRATCH.with(|s| s.borrow().capacity()), 0);
    cleanup(h);
}

#[test]
fn unbounded_struct_allocation_stops_at_the_memory_limit_and_cleanup_reclaims_it() {
    let source = concat!(
        "struct Block:\n    a: i64\n    b: i64\n    c: i64\n    d: i64\n\n",
        "fn spin_structs(n: i64) -> i64:\n",
        "    var acc = 0\n",
        "    var i = 0\n",
        "    while i < n:\n",
        "        val blk = Block(a: i, b: i + 1, c: i + 2, d: i + 3)\n",
        "        acc = acc + blk.a\n",
        "        i = i + 1\n",
        "    acc\n"
    );
    let before_process = PROCESS_MEMORY_CHARGED.load(std::sync::atomic::Ordering::Relaxed);
    let h = compiled("", source);
    // 8 MiB memory budget: 500,000 * 32-byte structs (16 MiB) must hit TRAP_MEMORY.
    rt_jit_sandbox_set_budget(&[
        Value::Int(h),
        Value::Int(50_000_000),
        Value::Int(0),
        Value::Int(8 * 1024 * 1024),
    ])
    .expect("set_budget");
    assert_eq!(call1(h, "spin_structs", 500_000).0, TRAP_MEMORY);
    assert_eq!(error_text(h), "script execution memory limit reached");
    let sandbox = lock_unpoisoned(&SANDBOXES).get(&h).cloned().expect("live handle");
    assert!(
        lock_unpoisoned(&sandbox.inner).raw_bytes_live > 0,
        "non-transient C struct allocations must be tracked on the instance"
    );
    cleanup(h);
    let after_process = PROCESS_MEMORY_CHARGED.load(std::sync::atomic::Ordering::Relaxed);
    // Cleanup must return the C-heap charge back to the process budget.
    assert!(
        after_process <= before_process + 256 * 1024,
        "process charge leaked across struct cleanup: before={before_process}, after={after_process}"
    );
}

#[test]
fn cleanup_frees_abandoned_string_builders_and_rejects_stale_jir_entries() {
    let source = concat!(
        "extern fn rt_string_builder_new() -> i64\n",
        "extern fn rt_string_builder_push(sb: i64, chunk: text) -> i64\n\n",
        "fn abandon_On_trap(n: i64) -> i64:\n",
        "    val sb = rt_string_builder_new()\n",
        "    val chunk = \"x\".repeat(65536)\n",
        "    var i = 0\n",
        "    while i < n:\n",
        "        rt_string_builder_push(sb, chunk)\n",
        "        i = i + 1\n",
        "    10 / (n - n)\n"
    );
    let h = compiled("rt_string_builder_new rt_string_builder_push", source);
    assert_eq!(call1(h, "abandon_On_trap", 16).0, TRAP_DIV_ZERO);
    let sandbox = lock_unpoisoned(&SANDBOXES).get(&h).cloned().expect("live handle");
    let leaked_sb = {
        let inner = lock_unpoisoned(&sandbox.inner);
        assert_eq!(inner.string_builders.len(), 1);
        *inner.string_builders.iter().next().unwrap()
    };
    cleanup(h);
    // After cleanup, the builder's magic tag was poisoned & freed, so len returns -1.
    assert_eq!(
        unsafe { simple_runtime::value::string_builder::rt_string_builder_len(leaked_sb) },
        -1
    );
    // Stale JIR call / entry-reader attempts on a cleaned-up handle fail closed.
    assert!(sandbox_call_jir(h, 0x1000, &[], 0x1000).is_err());
    assert!(sandbox_call_entry_reader(h, 0x1000).is_err());
}

#[test]
fn linear_64mib_string_replace_stops_at_20ms_deadline_without_leaking_scratch() {
    // Build a 64 MiB text inside the sandbox heap once (`16 * 2^22 = 67,108,864` bytes),
    // then measure `replace` and `contains` directly under a 20 ms deadline (#583 / #588)
    // without confounding `invoke` wall-clock with 64 MiB input staging page faults.
    let source = concat!(
        "var big: text = \"\"\n\n",
        "fn build_big(doublings: i64) -> i64:\n",
        "    var s = \"aaaaaaaaaaaaaaaa\"\n",
        "    var i = 0\n",
        "    while i < doublings:\n",
        "        s = s + s\n",
        "        i = i + 1\n",
        "    big = s\n",
        "    big.len()\n\n",
        "fn replace_all(n: i64) -> i64:\n",
        "    val out = big.replace(\"a\", \"b\")\n",
        "    out.len() + n\n\n",
        "fn contains_many(n: i64) -> i64:\n",
        "    var hits = 0\n",
        "    var i = 0\n",
        "    while i < 32:\n",
        "        if big.contains(\"zq\"):\n",
        "            hits = hits + 1\n",
        "        i = i + 1\n",
        "    hits + n\n"
    );
    let h = compiled("", source);
    rt_jit_sandbox_set_budget(&[
        Value::Int(h),
        Value::Int(50_000_000),
        Value::Int(0),
        Value::Int(512 * 1024 * 1024),
    ])
    .expect("set_budget init");
    assert_eq!(call1(h, "build_big", 22), (0, 64 * 1024 * 1024));

    // 20 ms deadline (20,000 us): previously `replace` on 64 MiB text overran to ~129 ms.
    rt_jit_sandbox_set_budget(&[
        Value::Int(h),
        Value::Int(50_000_000),
        Value::Int(20_000),
        Value::Int(512 * 1024 * 1024),
    ])
    .expect("set_budget");
    arg_i64(h, 0);
    let start = std::time::Instant::now();
    let status = Host::new("").invoke(h, "replace_all");
    let elapsed = start.elapsed();
    eprintln!(
        "[perf][replace_64mib_20ms_deadline] elapsed={:.2}ms status={status}",
        elapsed.as_secs_f64() * 1000.0
    );
    assert_eq!(status, TRAP_DEADLINE, "64 MiB replace must trap at 20 ms deadline");
    assert!(
        elapsed < std::time::Duration::from_millis(60),
        "64 MiB replace overran 20 ms deadline too far: {elapsed:?}"
    );
    assert_eq!(
        SANDBOX_SCRATCH.with(|s| s.borrow().capacity()),
        0,
        "trapped linear replace must reclaim SANDBOX_SCRATCH capacity"
    );

    arg_i64(h, 0);
    let start_c = std::time::Instant::now();
    let status_c = Host::new("").invoke(h, "contains_many");
    let elapsed_c = start_c.elapsed();
    eprintln!(
        "[perf][contains_64mib_20ms_deadline] elapsed={:.2}ms status={status_c}",
        elapsed_c.as_secs_f64() * 1000.0
    );
    assert_eq!(status_c, TRAP_DEADLINE, "64 MiB contains loop must trap at 20 ms deadline");
    assert!(
        elapsed_c < std::time::Duration::from_millis(60),
        "64 MiB contains overran 20 ms deadline too far: {elapsed_c:?}"
    );
    cleanup(h);
}

#[test]
fn fib35_step_budget_overhead_and_exact_steps_used() {
    // Unsandboxed Cranelift JIT baseline for fib(35).
    let ast = Parser::new(FIB).parse().expect("parse fib");
    let hir_mod = hir::lower(&ast).expect("hir fib");
    let mir_mod = lower_to_mir_sandbox(&hir_mod).expect("mir fib");
    let mut plain_jit = JitCompiler::new().expect("plain jit");
    plain_jit.compile_module(&mir_mod).expect("compile plain fib");
    // Warm up both engines, then take best-of-3 interleaved runs to avoid
    // heterogeneous core-migration skew on big.LITTLE hosts.
    assert_eq!(unsafe { plain_jit.call_i64_i64("fib", 20).unwrap() }, 6765);
    let h = compiled("", FIB);
    set_budget(h, 50_000_000, 0);
    assert_eq!(call1(h, "fib", 20), (0, 6765));
    assert_eq!(steps_used(h), 21_891);

    let mut plain_elapsed = std::time::Duration::MAX;
    let mut sandbox_elapsed = std::time::Duration::MAX;
    for _ in 0..3 {
        let t_plain = std::time::Instant::now();
        let plain_res = unsafe { plain_jit.call_i64_i64("fib", 35).unwrap() };
        plain_elapsed = plain_elapsed.min(t_plain.elapsed());
        assert_eq!(plain_res, 9_227_465);

        let t_sandbox = std::time::Instant::now();
        let (status, sandbox_res) = call1(h, "fib", 35);
        sandbox_elapsed = sandbox_elapsed.min(t_sandbox.elapsed());
        assert_eq!((status, sandbox_res), (0, 9_227_465));
        assert_eq!(steps_used(h), 29_860_703);
    }

    let plain_ms = plain_elapsed.as_secs_f64() * 1000.0;
    let sandbox_ms = sandbox_elapsed.as_secs_f64() * 1000.0;
    let overhead_pct = ((sandbox_ms - plain_ms) / plain_ms.max(0.001)) * 100.0;
    eprintln!(
        "[perf][fib35] plain_jit={plain_ms:.2}ms sandbox_jit={sandbox_ms:.2}ms overhead={overhead_pct:+.2}%"
    );
    cleanup(h);
    unsafe { plain_jit.free_memory() };
}

#[test]
fn hybrid_host_jit_callbacks_resolve_and_jit_import_resolves_never_shadows_sandbox() {
    use crate::codegen::local_execution::{JitBackend, LocalExecutionManager};
    use crate::codegen::ExecutionManager;

    let provider = default_runtime_provider();
    for sym in [
        "rt_jit_sandbox_create",
        "rt_jit_sandbox_compile",
        "rt_jit_sandbox_invoke",
        "rt_jit_sandbox_cleanup",
        "rt_jit_compile_ir",
        "rt_jit_ir_function_count",
        "rt_jit_call_desc",
        "rt_jit_entry_count",
    ] {
        assert!(
            !crate::codegen::jit::jit_import_resolves(provider.as_ref(), sym),
            "{sym} must never resolve directly to jit_sandbox_twins via dlsym"
        );
    }

    // Compile host functions into a live Cranelift LocalExecutionManager (as
    // `simple run` does), with an EMPTY interpreter function table, and prove
    // sandboxed code invokes them with status 0 (not status 8!).
    let host_src = concat!(
        "var host_acc: i64 = 100\n\n",
        "fn host_bump(delta: i64) -> i64:\n",
        "    host_acc = host_acc + delta\n",
        "    host_acc\n\n",
        "fn host_mix_text(prefix: text, n: i64) -> text:\n",
        "    \"{prefix}:{n}\"\n\n",
        "fn main() -> i32:\n",
        "    0\n"
    );
    let host_ast = Parser::new(host_src).parse().expect("parse host");
    let host_hir = hir::lower(&host_ast).expect("hir host");
    let host_mir = crate::mir::lower_to_mir(&host_hir).expect("mir host");
    let mut em = LocalExecutionManager::new(JitBackend::Cranelift).expect("host em");
    em.compile_module(&host_mir).expect("compile host");
    assert_eq!(em.execute("main", &[]).expect("run host main"), 0);

    let page = concat!(
        "extern fn host_bump(delta: i64) -> i64\n",
        "extern fn host_mix_text(prefix: text, n: i64) -> text\n\n",
        "fn run(n: i64) -> text:\n",
        "    val v = host_bump(n)\n",
        "    host_mix_text(\"acc\", v)\n"
    );
    let h = compiled("host:host_bump host:host_mix_text", page);

    // Enter active host JIT scope with an EMPTY interpreter Host table,
    // reproducing `simple run` where `INTERP_FUNCTIONS` is empty.
    let jit_fns = match () {
        _ => {
            // Re-run via active scope helper using a standalone JitCompiler to verify
            // both global mutation and text marshaling across host/sandbox heaps.
            let mut host_jit = JitCompiler::new().expect("host_jit");
            host_jit.compile_module(&host_mir).expect("compile host_jit");
            unsafe { host_jit.call_i64_void("main").expect("init globals") };
            let _scope = crate::codegen::jit_sandbox::enter_active_host_jit(host_jit.host_callable_fns());
            let mut empty_interp = Host::new("");
            arg_i64(h, 23);
            assert_eq!(empty_interp.invoke(h, "run"), 0, "{}", error_text(h));
            assert_eq!(result_text(h), "acc:123");
            arg_i64(h, 7);
            assert_eq!(empty_interp.invoke(h, "run"), 0, "{}", error_text(h));
            assert_eq!(result_text(h), "acc:130");
            drop(_scope);
            unsafe { host_jit.free_memory() };
        }
    };
    let _ = jit_fns;
    cleanup(h);
}

#[test]
fn hybrid_host_jit_reentrant_rt_interp_call_does_not_double_borrow_interp_env() {
    use crate::codegen::local_execution::{JitBackend, LocalExecutionManager};
    use crate::codegen::ExecutionManager;

    crate::interpreter_sffi::init_interpreter_handlers();

    // Exact end-to-end hybrid-JIT flow (`simple run`): outer compiled `main`
    // calls `rt_jit_sandbox_*` via `rt_interp_call`, sandbox calls compiled
    // `host_twice`, and `host_twice` re-enters `rt_jit_sandbox_*` via nested
    // `rt_interp_call` without tripping `INTERP_ENV` RefCell double-borrow.
    let host_src = concat!(
        "extern fn rt_jit_sandbox_create(imports: text) -> i64\n",
        "extern fn rt_jit_sandbox_compile(handle: i64, source: text, trust: text) -> text\n",
        "extern fn rt_jit_sandbox_arg_i64(handle: i64, value: i64) -> i64\n",
        "extern fn rt_jit_sandbox_invoke(handle: i64, name: text) -> i64\n",
        "extern fn rt_jit_sandbox_result_i64(handle: i64) -> i64\n",
        "extern fn rt_jit_sandbox_cleanup(handle: i64) -> i64\n\n",
        "fn host_twice(h: i64, n: i64) -> i64:\n",
        "    rt_jit_sandbox_arg_i64(h, n * 2)\n",
        "    val st = rt_jit_sandbox_invoke(h, \"inner\")\n",
        "    rt_jit_sandbox_result_i64(h) + st * 1000\n\n",
        "fn main() -> i64:\n",
        "    val h = rt_jit_sandbox_create(\"host:host_twice\")\n",
        "    val src = \"extern fn host_twice(h: i64, n: i64) -> i64\\nfn inner(n: i64) -> i64:\\n    n + 50\\nfn outer(h: i64) -> i64:\\n    host_twice(h, 50)\\n\"\n",
        "    val err = rt_jit_sandbox_compile(h, src, \"trusted_bundle\")\n",
        "    if err != \"\":\n",
        "        rt_jit_sandbox_cleanup(h)\n",
        "        return -1\n",
        "    rt_jit_sandbox_arg_i64(h, h)\n",
        "    val st = rt_jit_sandbox_invoke(h, \"outer\")\n",
        "    val res = rt_jit_sandbox_result_i64(h)\n",
        "    val cl = rt_jit_sandbox_cleanup(h)\n",
        "    if st != 0 or cl != 0:\n",
        "        return -2 - st * 10\n",
        "    res\n"
    );
    let host_ast = Parser::new(host_src).parse().expect("parse reentrant host");
    let host_hir = hir::lower(&host_ast).expect("hir reentrant host");
    let mut host_mir = crate::mir::lower_to_mir(&host_hir).expect("mir reentrant host");
    let non_compilable: HashSet<String> = [
        "rt_jit_sandbox_create",
        "rt_jit_sandbox_compile",
        "rt_jit_sandbox_arg_i64",
        "rt_jit_sandbox_invoke",
        "rt_jit_sandbox_result_i64",
        "rt_jit_sandbox_cleanup",
    ]
    .into_iter()
    .map(str::to_string)
    .collect();
    let boxed_returns: HashSet<String> = ["rt_jit_sandbox_compile"]
        .into_iter()
        .map(str::to_string)
        .collect();
    crate::mir::hybrid::apply_hybrid_transform(&mut host_mir, &non_compilable, &boxed_returns);

    let mut em = LocalExecutionManager::new(JitBackend::Cranelift).expect("host em");
    em.compile_module(&host_mir).expect("compile hybrid host");
    let out = em.execute("main", &[]).expect("execute hybrid main");
    assert_eq!(out, 150);
}

#[test]
fn self_recursive_function_with_internal_loop_cannot_double_fuel_or_bypass_budgets() {
    // Regression for PR #22427 P0 review finding: a self-recursive function
    // satisfying all scalar size bounds (`<= 6` params, `<= 16` locals, `<= 32`
    // MIR instructions) that ALSO contains an internal `while` loop (`> FUEL_SLICE`
    // iterations) previously got rewritten as `__sandbox_regfuel__*`, causing its
    // loop back-edge to overwrite `state.fuel` and double fuel on return.
    let source = concat!(
        "fn loopy_rec(n: i64) -> i64:\n",
        "    var acc = 0\n",
        "    var i = 0\n",
        "    while i < 20000:\n",
        "        acc = acc + 1\n",
        "        i = i + 1\n",
        "    if n <= 0:\n",
        "        return acc\n",
        "    acc + loopy_rec(n - 1)\n\n",
        "fn exploit_outer(rounds: i64) -> i64:\n",
        "    var total = 0\n",
        "    var r = 0\n",
        "    while r < rounds:\n",
        "        total = total + loopy_rec(1)\n",
        "        r = r + 1\n",
        "    total\n"
    );
    let h = compiled("", source);

    // 1. Tight step limit (50,000) must trap on the second `loopy_rec` call
    //    instead of doubling fuel exponentially across `exploit_outer(1000)`.
    set_budget(h, 50_000, 0);
    assert_eq!(call1(h, "exploit_outer", 1_000), (TRAP_STEPS, 0));
    assert_eq!(steps_used(h), 50_000);

    // 2. Exact step accounting when budget suffices:
    //    `loopy_rec(1)` = 2 entries * (1 entry tick + 20,000 back-edge ticks) = 40,002 ticks.
    //    `exploit_outer(2)` = 1 entry tick + 2 * (1 outer back-edge tick + 40,002) = 80,007 ticks.
    let exact = 1 + 2 * (1 + 2 * (1 + 20_000));
    set_budget(h, exact, 0);
    assert_eq!(call1(h, "exploit_outer", 2), (0, 80_000));
    assert_eq!(steps_used(h), exact);
    set_budget(h, exact - 1, 0);
    assert_eq!(call1(h, "exploit_outer", 2).0, TRAP_STEPS);
    assert_eq!(steps_used(h), exact - 1);

    // 3. Deadline budget (15 ms) also stops `exploit_outer` promptly under large step budget.
    set_budget(h, 500_000_000, 15_000);
    let started = std::time::Instant::now();
    assert_eq!(call1(h, "exploit_outer", 1_000_000).0, TRAP_DEADLINE);
    assert!(
        started.elapsed() < std::time::Duration::from_millis(200),
        "loopy_rec bypassed 15ms deadline: {:?}",
        started.elapsed()
    );
    cleanup(h);
}

#[test]
fn repeated_compile_invoke_cleanup_never_returns_stale_interned_literals() {
    // Regression for PR #22427 review finding: `JITModule::free_memory()` frees
    // the module's `readonly` data segment, so if sandbox literals entered the
    // process-global `STRING_LITERAL_INTERN` cache (keyed by `(rodata_ptr, len)`),
    // a later module receiving a recycled readonly segment address for an
    // equal-length literal would return stale text from the earlier module.
    let before_charged = PROCESS_MEMORY_CHARGED.load(std::sync::atomic::Ordering::Relaxed);
    let mut host = Host::new("");
    for iter in 0..96usize {
        // Every iteration compiles a distinct literal of identical 28-byte length.
        let expected_lit = format!("sandbox_literal_payload_{iter:04}");
        assert_eq!(expected_lit.len(), 28);
        let source = format!(
            concat!(
                "fn read_twice(reps: i64) -> text:\n",
                "    var out = \"\"\n",
                "    var i = 0\n",
                "    while i < reps:\n",
                "        out = \"{lit}\"\n",
                "        i = i + 1\n",
                "    out + \"|\" + \"{lit}\"\n"
            ),
            lit = expected_lit
        );
        let h = compiled("", &source);
        arg_i64(h, 8);
        assert_eq!(host.invoke(h, "read_twice"), 0, "iter {iter}: {}", error_text(h));
        let expected_out = format!("{expected_lit}|{expected_lit}");
        assert_eq!(
            result_text(h),
            expected_out,
            "stale interned literal observed at iteration {iter}"
        );
        cleanup(h);
    }
    let after_charged = PROCESS_MEMORY_CHARGED.load(std::sync::atomic::Ordering::Relaxed);
    assert!(
        after_charged <= before_charged + 512 * 1024,
        "per-instance literal cache leaked across 96 cleanups: before={before_charged}, after={after_charged}"
    );
}

#[test]
fn forged_double_freed_and_foreign_string_builder_handles_are_rejected_safely() {
    // Regression for PR #22427 P1 review finding: `sandbox_rt_string_builder_*`
    // must validate ownership against `frame.string_builders` BEFORE dereferencing
    // any raw pointer handle, preventing arbitrary pointer dereference, double-free,
    // or cross-boundary hijacking of host / sibling-sandbox StringBuilders.
    let host_sb = simple_runtime::value::string_builder::rt_string_builder_new();
    assert_ne!(host_sb, 0);
    let host_piece = simple_runtime::value::rt_string_new(b"host-secret".as_ptr(), 11);
    assert_eq!(
        unsafe { simple_runtime::value::string_builder::rt_string_builder_push(host_sb, host_piece) },
        1
    );

    let sibling_src = concat!(
        "extern fn rt_string_builder_new() -> i64\n",
        "extern fn rt_string_builder_push(sb: i64, chunk: text) -> i64\n\n",
        "fn make_sb(n: i64) -> i64:\n",
        "    val sb = rt_string_builder_new()\n",
        "    rt_string_builder_push(sb, \"sibling-data\")\n",
        "    sb + n * 0\n"
    );
    let sibling_h = compiled("rt_string_builder_new rt_string_builder_push", sibling_src);
    let (sib_status, sibling_sb) = call1(sibling_h, "make_sb", 0);
    assert_eq!(sib_status, 0);
    assert_ne!(sibling_sb, 0);

    let guest_src = concat!(
        "extern fn rt_string_builder_new() -> i64\n",
        "extern fn rt_string_builder_push(sb: i64, chunk: text) -> i64\n",
        "extern fn rt_string_builder_len(sb: i64) -> i64\n",
        "extern fn rt_string_builder_finish(sb: i64) -> any\n",
        "extern fn rt_string_builder_free(sb: i64)\n\n",
        "fn probe_foreign_or_forged(target: i64) -> any:\n",
        "    val l = rt_string_builder_len(target)\n",
        "    val p = rt_string_builder_push(target, \"hijack\")\n",
        "    val f = rt_string_builder_finish(target)\n",
        "    rt_string_builder_free(target)\n",
        "    [f, l, p]\n\n",
        "fn exercise_double_finish_and_free(n: i64) -> any:\n",
        "    val sb = rt_string_builder_new()\n",
        "    rt_string_builder_push(sb, \"hello\")\n",
        "    rt_string_builder_push(sb, \" world\")\n",
        "    val first = rt_string_builder_finish(sb)\n",
        "    val second = rt_string_builder_finish(sb)\n",
        "    rt_string_builder_free(sb)\n",
        "    val after_len = rt_string_builder_len(sb)\n",
        "    val after_push = rt_string_builder_push(sb, \"stale\")\n",
        "    val sb2 = rt_string_builder_new()\n",
        "    rt_string_builder_push(sb2, \"temp\")\n",
        "    rt_string_builder_free(sb2)\n",
        "    rt_string_builder_free(sb2)\n",
        "    val after_free_finish = rt_string_builder_finish(sb2)\n",
        "    [first, second, after_free_finish, after_len, after_push, n]\n"
    );
    let h = compiled(
        "rt_string_builder_new rt_string_builder_push rt_string_builder_len rt_string_builder_finish rt_string_builder_free",
        guest_src,
    );

    let mut host = Host::new("");
    // Forged addresses (`0`, `0xdead_beef`, `-1`), host builder, and sibling-sandbox builder:
    // all must report finish=nil, len=-1, push=0.
    for target in [0i64, 0xdead_beefi64, -1i64, host_sb, sibling_sb] {
        arg_i64(h, target);
        assert_eq!(
            host.invoke(h, "probe_foreign_or_forged"),
            0,
            "target handle {target:#x}: {}",
            error_text(h)
        );
        assert_eq!(
            result_any(h),
            Value::array(vec![Value::Nil, Value::Int(-1), Value::Int(0)]),
            "target handle {target:#x} was not rejected"
        );
    }

    // Double-finish and double-free on guest-owned handles are safe no-ops / nil.
    arg_i64(h, 7);
    assert_eq!(host.invoke(h, "exercise_double_finish_and_free"), 0, "{}", error_text(h));
    assert_eq!(
        result_any(h),
        Value::array(vec![
            Value::text("hello world"),
            Value::Nil,
            Value::Nil,
            Value::Int(-1),
            Value::Int(0),
            Value::Int(7),
        ])
    );

    // Verify neither the host builder nor the sibling builder was touched or freed!
    assert_eq!(
        unsafe { simple_runtime::value::string_builder::rt_string_builder_len(host_sb) },
        11
    );
    assert_eq!(
        unsafe { simple_runtime::value::string_builder::rt_string_builder_len(sibling_sb) },
        12
    );
    let host_finished = unsafe { simple_runtime::value::string_builder::rt_string_builder_finish(host_sb) };
    assert_eq!(
        raw_text_to_value(host_finished.to_raw() as i64),
        Ok(Value::text("host-secret"))
    );

    cleanup(h);
    cleanup(sibling_h);
}

#[test]
fn linear_string_allocating_loops_enforce_tight_memory_limit_inside_single_call() {
    // Regression for PR #22427 P1 review finding: `find_all`, `split`,
    // `split_limit`, and `lines` allocate in loops and must check `memory_limit`
    // alongside `poll_active_deadline()` so a single call with a generous deadline
    // and tight memory budget traps with `TRAP_MEMORY`.
    let source = concat!(
        "extern fn rt_string_split_limit(s: text, delim: text, limit: i64) -> [text]\n\n",
        "var corpus: text = \"\"\n\n",
        "fn build_corpus(doublings: i64) -> i64:\n",
        "    var s = \"aaaa\\n\"\n",
        "    var i = 0\n",
        "    while i < doublings:\n",
        "        s = s + s\n",
        "        i = i + 1\n",
        "    corpus = s\n",
        "    corpus.len()\n\n",
        "fn run_find_all(n: i64) -> i64:\n",
        "    corpus.find_all(\"a\").len() + n\n\n",
        "fn run_split(n: i64) -> i64:\n",
        "    corpus.split(\"\\n\").len() + n\n\n",
        "fn run_split_limit(lim: i64) -> i64:\n",
        "    rt_string_split_limit(corpus, \"\\n\", lim).len()\n\n",
        "fn run_lines(n: i64) -> i64:\n",
        "    corpus.lines().len() + n\n"
    );
    for (entry, arg) in [
        ("run_find_all", 0i64),
        ("run_split", 0i64),
        ("run_split_limit", 450_000i64),
        ("run_lines", 0i64),
    ] {
        let h = compiled("rt_string_split_limit", source);
        // Build `5 * 2^19 = 2,621,440` byte corpus (524,288 lines, 2,097,152 'a's).
        rt_jit_sandbox_set_budget(&[
            Value::Int(h),
            Value::Int(50_000_000),
            Value::Int(10_000_000),
            Value::Int(64 * 1024 * 1024),
        ])
        .expect("setup budget");
        assert_eq!(call1(h, "build_corpus", 19), (0, 5 * (1 << 19)));

        // Leave only 1 MiB of remaining instance memory headroom (charged + 1 MiB)
        // with a generous 10 s deadline; each operation needs >= 16..30 MiB and
        // MUST trap with TRAP_MEMORY inside the single runtime call.
        let charged = {
            let sb = lock_unpoisoned(&SANDBOXES).get(&h).cloned().expect("live handle");
            let c = lock_unpoisoned(&sb.inner).memory_charged;
            c
        };
        rt_jit_sandbox_set_budget(&[
            Value::Int(h),
            Value::Int(50_000_000),
            Value::Int(10_000_000),
            Value::Int(charged + 1024 * 1024),
        ])
        .expect("tight memory budget");

        let (status, _) = call1(h, entry, arg);
        assert_eq!(
            status,
            TRAP_MEMORY,
            "{entry} failed to enforce tight memory_limit inside single call: {}",
            error_text(h)
        );
        assert_eq!(error_text(h), "script execution memory limit reached", "{entry}");
        cleanup(h);
    }
}

#[test]
fn interpreted_host_callback_clears_host_context_preventing_jit_reentry_aliasing() {
    // Regression for PR #22427 P1 review finding: while `host_dispatch` is
    // running an interpreted host callback (`exec_function_with_value_args`
    // holding live `&mut Env` / `&mut HashMap` borrows), `HOST_CONTEXT` must
    // be cleared so any nested JIT -> `rt_jit_sandbox_invoke_from_jit` call
    // cannot alias those mutable borrows, and restored on return so subsequent
    // interpreted host callbacks in the same outer `invoke` continue working.
    use crate::codegen::local_execution::{JitBackend, LocalExecutionManager};
    use crate::codegen::ExecutionManager;

    crate::interpreter_sffi::init_interpreter_handlers();

    // Inner sandbox: `pure_add` needs no host context; `needs_interp_host` tries
    // to call `interp_only_cb`, which exists ONLY in the outer `Host` interpreter.
    let inner_h = compiled(
        "host:interp_only_cb",
        concat!(
            "extern fn interp_only_cb(x: i64) -> i64\n\n",
            "fn pure_add(x: i64) -> i64:\n    x + 7\n\n",
            "fn needs_interp_host(x: i64) -> i64:\n    interp_only_cb(x)\n"
        ),
    );

    // Hybrid-JIT helper function that invokes `inner_h` via `rt_interp_call`
    // (`rt_jit_sandbox_invoke_from_jit`).
    let jit_bridge_src = format!(
        concat!(
            "extern fn rt_jit_sandbox_arg_i64(handle: i64, value: i64) -> i64\n",
            "extern fn rt_jit_sandbox_invoke(handle: i64, name: text) -> i64\n",
            "extern fn rt_jit_sandbox_result_i64(handle: i64) -> i64\n\n",
            "fn jit_reenter_pure(x: i64) -> i64:\n",
            "    rt_jit_sandbox_arg_i64({h}, x)\n",
            "    val st = rt_jit_sandbox_invoke({h}, \"pure_add\")\n",
            "    st * 1000 + rt_jit_sandbox_result_i64({h})\n\n",
            "fn jit_reenter_interp_cb(x: i64) -> i64:\n",
            "    rt_jit_sandbox_arg_i64({h}, x)\n",
            "    rt_jit_sandbox_invoke({h}, \"needs_interp_host\")\n"
        ),
        h = inner_h
    );
    let bridge_ast = Parser::new(&jit_bridge_src).parse().expect("parse bridge");
    let bridge_hir = hir::lower(&bridge_ast).expect("hir bridge");
    let mut bridge_mir = crate::mir::lower_to_mir(&bridge_hir).expect("mir bridge");
    let non_compilable: HashSet<String> = [
        "rt_jit_sandbox_arg_i64",
        "rt_jit_sandbox_invoke",
        "rt_jit_sandbox_result_i64",
    ]
    .into_iter()
    .map(str::to_string)
    .collect();
    crate::mir::hybrid::apply_hybrid_transform(&mut bridge_mir, &non_compilable, &HashSet::new());
    let mut bridge_em = LocalExecutionManager::new(JitBackend::Cranelift).expect("bridge em");
    bridge_em.compile_module(&bridge_mir).expect("compile bridge");

    // Verify directly under a simulated interpreted callback scope (`ClearHostContextGuard`):
    // 1. Before guard: simulate outer interpreter `HOST_CONTEXT` active.
    let mut outer_host = Host::new(concat!(
        "fn interp_only_cb(x: i64) -> i64:\n    x * 3\n\n",
        "fn outer_cb(x: i64) -> i64:\n    x + 10\n"
    ));
    let fake_ctx = HostContext {
        env: &mut outer_host.env,
        functions: &mut outer_host.functions,
        classes: &mut outer_host.classes,
        enums: &outer_host.enums,
        impl_methods: &outer_host.impl_methods,
    };
    HOST_CONTEXT.with(|c| c.set(&fake_ctx));
    {
        let _clear = ClearHostContextGuard::new();
        assert!(
            HOST_CONTEXT.with(|c| c.get().is_null()),
            "ClearHostContextGuard must null HOST_CONTEXT during interpreted callback"
        );
        // Pure inner sandbox invocation via JIT `rt_jit_sandbox_invoke_from_jit` succeeds (0 * 1000 + 42).
        assert_eq!(bridge_em.execute("jit_reenter_pure", &[35]).unwrap(), 42);
        // Attempting to reach `interp_only_cb` through `HOST_CONTEXT` fails closed with TRAP_HOST
        // instead of aliasing `outer_host`'s `&mut` fields!
        assert_eq!(
            bridge_em.execute("jit_reenter_interp_cb", &[5]).unwrap(),
            TRAP_HOST
        );
    }
    assert_eq!(
        HOST_CONTEXT.with(|c| c.get()),
        &fake_ctx as *const HostContext,
        "ClearHostContextGuard must restore HOST_CONTEXT on drop"
    );
    HOST_CONTEXT.with(|c| c.set(std::ptr::null()));

    // End-to-end outer sandbox calling `outer_cb` twice in one invoke works cleanly.
    let outer_h = compiled(
        "host:outer_cb",
        "extern fn outer_cb(x: i64) -> i64\nfn two_calls(x: i64) -> i64:\n    outer_cb(x) + outer_cb(x + 1)\n",
    );
    arg_i64(outer_h, 5);
    assert_eq!(outer_host.invoke(outer_h, "two_calls"), 0, "{}", error_text(outer_h));
    assert_eq!(result_i64(outer_h), 15 + 16);

    cleanup(outer_h);
    cleanup(inner_h);
}

#[test]
fn scratch_finish_to_string_leaves_scratch_unborrowed_across_memory_trap() {
    // Regression for PR #22427 review finding: `scratch_finish_to_string` must
    // detach the `Vec<u8>` from `SANDBOX_SCRATCH` BEFORE calling `rt_string_new`
    // or tripping a peak-memory trap, so `SANDBOX_SCRATCH` is never left borrowed
    // across `_longjmp` and subsequent linear string calls on the same thread succeed.
    let source = concat!(
        "var base: text = \"\"\n\n",
        "fn init_base(doublings: i64) -> i64:\n",
        "    var s = \"aaaaaaaaaaaaaaaa\"\n",
        "    var i = 0\n",
        "    while i < doublings:\n",
        "        s = s + s\n",
        "        i = i + 1\n",
        "    base = s\n",
        "    base.len()\n\n",
        "fn run_replace(n: i64) -> i64:\n",
        "    base.replace(\"a\", \"b\").len() + n\n"
    );
    let h = compiled("", source);
    rt_jit_sandbox_set_budget(&[
        Value::Int(h),
        Value::Int(50_000_000),
        Value::Int(0),
        Value::Int(64 * 1024 * 1024),
    ])
    .expect("init budget");
    // `16 * 2^19 = 8 MiB` (> LINEAR_POLL_BYTES = 256 KiB so `replace` uses `SANDBOX_SCRATCH`).
    assert_eq!(call1(h, "init_base", 19), (0, 8 * 1024 * 1024));

    // Set remaining headroom to 12 MiB: `SANDBOX_SCRATCH` can accumulate the 8 MiB
    // replacement buffer, and peak `8 MiB scratch + 8 MiB RuntimeString = 16 MiB > 12 MiB`
    // traps right inside `scratch_finish_to_string`!
    let charged = {
        let sb = lock_unpoisoned(&SANDBOXES).get(&h).cloned().expect("live handle");
        let c = lock_unpoisoned(&sb.inner).memory_charged;
        c
    };
    rt_jit_sandbox_set_budget(&[
        Value::Int(h),
        Value::Int(50_000_000),
        Value::Int(0),
        Value::Int(charged + 12 * 1024 * 1024),
    ])
    .expect("finish-trap budget");
    assert_eq!(call1(h, "run_replace", 0), (TRAP_MEMORY, 0));

    // `SANDBOX_SCRATCH` must NOT be left borrowed and must have zero retained capacity.
    SANDBOX_SCRATCH.with(|s| {
        let guard = s.try_borrow_mut().expect("SANDBOX_SCRATCH left borrowed after finish trap!");
        assert_eq!(guard.capacity(), 0, "SANDBOX_SCRATCH leaked capacity after finish trap");
    });

    // Raising the budget on the same thread runs `run_replace` cleanly without panicking.
    rt_jit_sandbox_set_budget(&[
        Value::Int(h),
        Value::Int(50_000_000),
        Value::Int(0),
        Value::Int(charged + 32 * 1024 * 1024),
    ])
    .expect("generous budget");
    assert_eq!(call1(h, "run_replace", 5), (0, 8 * 1024 * 1024 + 5));
    cleanup(h);
}

fn has_jit_symbol(handle: i64, sym: &str) -> bool {
    let sb = lock_unpoisoned(&SANDBOXES).get(&handle).cloned().expect("live handle");
    let inner = lock_unpoisoned(&sb.inner);
    inner.jit.as_ref().and_then(|j| j.get_function_ptr(sym)).is_some()
}

#[test]
fn regfuel_exact_step_count_and_boundary_trap_across_slices() {
    let h = compiled("", FIB);
    // Verify the sandbox JIT compiled `__sandbox_regfuel__fib` while keeping it
    // hidden from public `rt_jit_sandbox_has_function` / `rt_jit_sandbox_invoke`.
    assert!(has_jit_symbol(h, "__sandbox_regfuel__fib"));
    assert_eq!(
        rt_jit_sandbox_has_function(&[Value::Int(h), Value::text("__sandbox_regfuel__fib")]).unwrap(),
        Value::Bool(false)
    );

    // fib(15) = 610, exact steps = 2 * F(16) - 1 = 2 * 987 - 1 = 1,973 (> 3 * REGFUEL_SLICE).
    for (n, expected_val, exact_steps) in [(15i64, 610i64, 1_973i64), (20i64, 6_765i64, 21_891i64)] {
        set_budget(h, exact_steps, 0);
        assert_eq!(call1(h, "fib", n), (0, expected_val));
        assert_eq!(steps_used(h), exact_steps);

        set_budget(h, exact_steps - 1, 0);
        assert_eq!(call1(h, "fib", n).0, TRAP_STEPS);
        assert_eq!(steps_used(h), exact_steps - 1);
    }

    // Exact REGFUEL_SLICE (512) and FUEL_SLICE (16,384) boundary traps.
    for boundary in [0i64, 1, 511, 512, 513, 16_383, 16_384, 16_385] {
        set_budget(h, boundary, 0);
        assert_eq!(call1(h, "fib", 20).0, TRAP_STEPS, "boundary={boundary}");
        assert_eq!(steps_used(h), boundary, "boundary={boundary}");
    }
    cleanup(h);
}

#[test]
fn regfuel_unbounded_if_recursion_traps_with_stack_overflow() {
    let source = concat!(
        "fn deep_if(n: i64) -> i64:\n",
        "    if n < 0:\n",
        "        return 0\n",
        "    deep_if(n + 1) + 1\n"
    );
    let h = compiled("", source);
    assert!(has_jit_symbol(h, "__sandbox_regfuel__deep_if"));
    assert_eq!(
        rt_jit_sandbox_has_function(&[Value::Int(h), Value::text("__sandbox_regfuel__deep_if")]).unwrap(),
        Value::Bool(false)
    );
    set_budget(h, 100_000_000, 0);
    assert_eq!(call1(h, "deep_if", 0), (TRAP_STACK, 0));
    assert_eq!(error_text(h), "stack overflow");
    // Base-case invocation on the same instance after stack trap recovers cleanly.
    assert_eq!(call1(h, "deep_if", -1), (0, 0));
    assert_eq!(steps_used(h), 1);
    cleanup(h);
}

#[test]
fn regfuel_self_recursion_stops_promptly_at_deadline() {
    let h = compiled("", FIB);
    set_budget(h, 9_000_000_000_000_000_000, 15_000);
    let start = std::time::Instant::now();
    assert_eq!(call1(h, "fib", 45).0, TRAP_DEADLINE);
    let elapsed = start.elapsed();
    assert_eq!(error_text(h), "script execution deadline reached");
    assert!(
        elapsed < std::time::Duration::from_millis(150),
        "regfuel fib(45) overran 15ms deadline: {elapsed:?}"
    );
    cleanup(h);
}

#[test]
fn regfuel_rejects_text_and_pow_self_recursion_preserving_traps() {
    let source = concat!(
        "fn pow_neg(n: i64) -> i64:\n",
        "    if n <= 0:\n",
        "        return 2 ** (n - 1)\n",
        "    pow_neg(n - 1)\n\n",
        "fn text_rec(n: i64, a: text, b: text) -> i64:\n",
        "    if n <= 0:\n",
        "        if a == b:\n",
        "            return 1\n",
        "        return 0\n",
        "    text_rec(n - 1, a, b)\n"
    );
    let h = compiled("", source);
    assert!(!has_jit_symbol(h, "__sandbox_regfuel__pow_neg"));
    assert!(!has_jit_symbol(h, "__sandbox_regfuel__text_rec"));
    set_budget(h, 100, 0);
    assert_eq!(call1(h, "pow_neg", 3), (TRAP_CODE, 0));
    assert_eq!(steps_used(h), 4);

    let mut host = Host::new("");
    arg_i64(h, 5);
    arg_text(h, "same");
    arg_text(h, "same");
    assert_eq!(host.invoke(h, "text_rec"), 0);
    assert_eq!(result_i64(h), 1);
    assert_eq!(steps_used(h), 6);
    cleanup(h);
}
