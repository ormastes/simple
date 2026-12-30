use simple_compiler::hir;
use simple_parser::Parser;

fn lower(body: &str, slot: &str) -> Result<(), String> {
    let source = format!(
        r#"
struct Item:
    id: i64
enum Span:
    Range(start: Item?, finish: Item?)
    Empty
fn consume(item: {slot}) -> i64:
    7
fn probe(span: Span) -> i64:
    match span:
        case Span.Range(start, finish):
            {body}
        case _: return 0
"#
    );
    let ast = Parser::new(&source).parse().expect("parse");
    hir::lower(&ast).map(|_| ()).map_err(|e| e.to_string())
}

#[test]
fn unguarded_payload_is_rejected_at_required_parameter() {
    for body in ["return consume(start)", "return consume(item: finish)"] {
        let err = lower(body, "Item").expect_err("must reject an absent Item");
        assert!(
            err.contains("E1003") && err.contains("Item?") && err.contains("consume"),
            "{err}"
        );
    }
}

#[test]
fn optional_slot_and_guarded_payload_are_accepted() {
    lower("return consume(start)", "Item?").unwrap();
    lower(
        "if start != nil:\n                return consume(start)\n            return 0",
        "Item",
    )
    .unwrap();
    lower("return consume(finish.unwrap())", "Item").unwrap();
}

#[test]
fn guarding_one_binding_does_not_prove_the_other_present() {
    let err = lower(
        "if start != nil:\n                return consume(finish)\n            return 0",
        "Item",
    )
    .expect_err("finish may still be absent");
    assert!(err.contains("E-OPTION-ARG"), "{err}");
}

#[test]
fn named_guard_and_optional_slot_keep_valid_bindings() {
    lower(
        "if finish != nil:\n                return consume(item: finish)\n            return 0",
        "Item",
    )
    .unwrap();
    lower("return consume(item: finish)", "Item?").unwrap();
}

#[test]
fn required_slot_reports_the_parameter_and_argument_type() {
    let err = lower("return consume(finish)", "Item").expect_err("missing presence proof");
    assert!(err.contains("E1003") && err.contains("E-OPTION-ARG"), "{err}");
    assert!(
        err.contains("argument 1 of `consume` expected `Item`, found `Item?`"),
        "{err}"
    );
}

#[test]
fn reordered_arguments_check_the_required_enum_slot() {
    let source = r#"
enum Color:
    Red
    Blue
enum Paint:
    Colors(first: Color?, second: Color?)
fn choose(primary: Color, fallback: Color?) -> i64:
    1
fn draw(paint: Paint) -> i64:
    match paint:
        case Paint.Colors(a, b): return choose(fallback: b, primary: a)
        case _: return 0
"#;
    let ast = Parser::new(source).parse().expect("parse");
    let err = hir::lower(&ast).expect_err("primary needs a Color").to_string();
    assert!(
        err.contains("argument 1 of `choose` expected `Color`, found `Color?`"),
        "{err}"
    );
}

/// Lower `source` as if its functions were spliced in from an imported module
/// (`module_loader::tag_node_function_owners` tags each one with its owner).
/// A flatten-owned callee declared after its caller has no HIR function type
/// yet, so its slots come from the declared parameter type-name row.
fn lower_flattened(source: &str) -> Result<(), String> {
    let mut ast = Parser::new(source).parse().expect("parse");
    for item in &mut ast.items {
        if let simple_parser::ast::Node::Function(f) = item {
            f.attributes.push(simple_parser::ast::Attribute {
                span: f.span,
                name: "__simple_flatten_module_owner__=dep/m.spl".to_string(),
                value: None,
                args: None,
                named_args: None,
            });
        }
    }
    hir::lower(&ast).map(|_| ()).map_err(|e| e.to_string())
}

// doc/08_tracking/bug/seed_option_arg_false_positive_on_optional_param_2026-12-15.md
#[test]
fn forward_flattened_optional_slot_accepts_optional_binding() {
    lower_flattened(
        r#"
struct ReadV1:
    id: i64
fn caller(
    root: text, prior_read: ReadV1?
) -> i64:
    publish_read_base(
        root, 1, prior_read)
fn publish_read_base(
    root: text, n: i64, prior_read: ReadV1?
) -> i64:
    n
"#,
    )
    .unwrap();
}

#[test]
fn forward_flattened_required_slot_still_rejects_optional_binding() {
    let err = lower_flattened(
        r#"
struct ReadV1:
    id: i64
fn caller(prior_read: ReadV1?) -> i64:
    take(prior_read)
fn take(read: ReadV1) -> i64:
    read.id
"#,
    )
    .expect_err("an unguarded ReadV1? must not reach a ReadV1 slot");
    assert!(
        err.contains("argument 1 of `take` expected `ReadV1`, found `ReadV1?`"),
        "{err}"
    );
}

// doc/08_tracking/bug/db/option_arg_guard_sites_access_ui_2026-12-16.sdn
// Sound presence guards the E-OPTION-ARG check used to ignore.

/// Lower `body` as the body of `fn probe(a: Item?, b: Item?, c: Color?, d: Color?) -> i64`.
/// `take_item` / `take_color` are declared BEFORE `probe`; `later_item` /
/// `later_color` AFTER it (a forward callee is typed from its name row).
fn lower_probe(body: &str) -> Result<(), String> {
    lower_probe_with(body, false)?;
    lower_probe_with(body, true)
}

/// `flattened`: as if every function was spliced in from an imported module
/// (see `lower_flattened`), which is how a real program closure lowers.
fn lower_probe_with(body: &str, flattened: bool) -> Result<(), String> {
    let source = format!(
        r#"
struct Item:
    id: i64
enum Color:
    Red
    Blue
fn take_item(item: Item) -> i64:
    item.id
fn take_color(color: Color) -> i64:
    1
fn probe(a: Item?, b: Item?, c: Color?, d: Color?) -> i64:
{body}
fn later_item(item: Item) -> i64:
    item.id
fn later_color(color: Color) -> i64:
    2
"#
    );
    if flattened {
        return lower_flattened(&source).map_err(|e| format!("[flattened] {e}"));
    }
    let ast = Parser::new(&source).parse().expect("parse");
    hir::lower(&ast).map(|_| ()).map_err(|e| e.to_string())
}

fn assert_option_arg(body: &str) {
    for flattened in [false, true] {
        let err = lower_probe_with(body, flattened)
            .expect_err(&format!("must reject unguarded pass (flattened={flattened}):\n{body}"));
        assert!(err.contains("E-OPTION-ARG"), "{body}\n=> {err}");
    }
}

#[test]
fn if_expression_condition_guards_its_arms() {
    for body in [
        "    val r = if a == nil: 0 else: take_item(a)\n    r",
        "    val r = if a.is_none(): 0 else: take_item(a)\n    r",
        "    val r = if a != nil: take_item(a) else: 0\n    r",
        "    val r = if a.is_some(): take_item(a) else: 0\n    r",
        "    val r = if a.?: take_item(a) else: 0\n    r",
        "    val r = if c == nil: 0 else: take_color(c)\n    r",
        "    val r = if a != nil and c != nil: take_item(a) + take_color(c) else: 0\n    r",
        "    val r = if a.is_none() or c.is_none(): 0 else: take_item(a) + take_color(c)\n    r",
        "    val r = if a == nil: 0 elif c == nil: 1 else: take_item(a) + take_color(c)\n    r",
    ] {
        lower_probe(body).unwrap_or_else(|e| panic!("{body}\n=> {e}"));
    }
}

#[test]
fn if_expression_wrong_arm_or_other_subject_is_rejected() {
    for body in [
        "    val r = if a == nil: take_item(a) else: 0\n    r",
        "    val r = if a.is_some(): 0 else: take_item(a)\n    r",
        "    val r = if b != nil: take_item(a) else: 0\n    r",
        "    val r = if a != nil or b != nil: take_item(a) else: 0\n    r",
        "    val r = if a.is_none() and c.is_none(): 0 else: take_item(a)\n    r",
    ] {
        assert_option_arg(body);
    }
}

#[test]
fn or_of_absence_tests_guards_every_subject_after_a_diverging_if() {
    for body in [
        "    if a.is_none() or b.is_none():\n        return 0\n    take_item(a) + take_item(b)",
        "    if a == nil or c == nil:\n        return 0\n    take_item(a) + take_color(c)",
        "    if a.is_none() or (b.is_none() or c.is_none()):\n        return 0\n    take_item(a) + take_item(b) + take_color(c)",
        "    if a.is_none() or a.id < 0:\n        return 0\n    take_item(a)",
    ] {
        lower_probe(body).unwrap_or_else(|e| panic!("{body}\n=> {e}"));
    }
}

#[test]
fn and_of_absence_tests_or_a_non_diverging_if_guards_nothing() {
    for body in [
        "    if a.is_none() and b.is_none():\n        return 0\n    take_item(a)",
        "    if a.is_none() or b.is_none():\n        print(\"x\")\n    take_item(a)",
        "    if a.is_some() or b.is_none():\n        return 0\n    take_item(a)",
    ] {
        assert_option_arg(body);
    }
}

#[test]
fn coalesce_with_a_present_default_is_present() {
    for body in [
        "    val v = c ?? Color.Blue\n    take_color(v)",
        "    val v = a ?? Item(id: 0)\n    take_item(v)",
        "    val v = c ?? Color.Blue\n    later_color(v)",
    ] {
        lower_probe(body).unwrap_or_else(|e| panic!("{body}\n=> {e}"));
    }
}

#[test]
fn coalesce_with_an_optional_default_and_dotq_value_stay_optional() {
    for body in [
        "    val v = c ?? d\n    take_color(v)",
        "    val v = a ?? b\n    take_item(v)",
        // `.?` in value position yields the value itself (`T?`), not a proof.
        "    val v = c.?\n    take_color(v)",
        "    val v = a.?\n    take_item(v)",
    ] {
        assert_option_arg(body);
    }
}

#[test]
fn statement_guard_before_a_forward_declared_callee_is_honoured() {
    for body in [
        "    if a.is_none():\n        return 0\n    later_item(a)",
        "    if a == nil:\n        return 0\n    later_item(a)",
        "    if a.?:\n        return later_item(a)\n    0",
        "    if c.is_none():\n        return 0\n    later_color(c)",
        "    if a.is_none():\n        return 0\n    val r = if a.id > 0: later_item(a) else: 0\n    r",
    ] {
        lower_probe(body).unwrap_or_else(|e| panic!("{body}\n=> {e}"));
    }
}

#[test]
fn forward_declared_callee_still_rejects_unguarded_optional() {
    for body in [
        "    later_item(a)",
        "    if b.is_none():\n        return 0\n    later_item(a)",
        "    later_color(c)",
    ] {
        assert_option_arg(body);
    }
}

#[test]
fn scalar_optional_payload_is_rejected_without_guard_and_accepted_with_guard() {
    let bad_sources = [
        r#"
enum Input:
    Number(value: i64?)
    Empty
fn take(n: i64) -> i64:
    n
fn probe(x: Input) -> i64:
    match x:
        case Input.Number(value): return take(value)
        case _: return 0
"#,
        r#"
enum Input:
    Label(name: text?)
    Empty
fn take(s: text) -> i64:
    0
fn probe(x: Input) -> i64:
    match x:
        case Input.Label(name): return take(name)
        case _: return 0
"#,
    ];
    for source in bad_sources {
        let ast = Parser::new(source).parse().expect("parse");
        let err = hir::lower(&ast).expect_err("must reject unguarded scalar optional").to_string();
        assert!(err.contains("E1003") && err.contains("E-OPTION-ARG"), "{err}");
    }

    let good_source = r#"
enum Input:
    Number(value: i64?)
    Label(name: text?)
    Empty
fn take_num(n: i64) -> i64:
    n
fn take_text(s: text) -> i64:
    0
fn safe(x: Input) -> i64:
    match x:
        case Input.Number(value):
            if val v = value:
                return take_num(v)
            return 0
        case Input.Label(name):
            if not name.?:
                return 0
            return take_text(name)
        case _: return 0
"#;
    let ast = Parser::new(good_source).parse().expect("parse");
    hir::lower(&ast).expect("guarded scalar optional must be accepted");
}

fn lower_cross_module_coalesce(main_src: &str) -> Result<(), String> {
    use simple_compiler::hir::Lowerer;
    use simple_compiler::module_resolver::ModuleResolver;

    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path().to_path_buf();
    let src = root.join("src");
    std::fs::create_dir_all(&src).expect("create src dir");

    let table_src = r#"
struct Table:
    rows: Dict<text, i64>
    order: [text]

    static fn empty() -> Table:
        Table(rows: {}, order: [])
"#;
    let context_src = r#"
use table.{Table}

struct Context:
    table: Table?

fn row_count(label: text, table: Table) -> i64:
    table.order.len()
"#;
    std::fs::write(src.join("table.spl"), table_src).expect("write table.spl");
    std::fs::write(src.join("context.spl"), context_src).expect("write context.spl");
    let main_path = src.join("main.spl");
    std::fs::write(&main_path, main_src).expect("write main.spl");

    let ast = Parser::new(main_src).parse().expect("parse main");
    let mut lowerer = Lowerer::with_module_resolver(ModuleResolver::new(root, src), main_path);
    lowerer.set_strict_mode(false);
    lowerer.lower_module(&ast).map(|_| ()).map_err(|e| e.to_string())
}

// doc/08_tracking/bug/db/seed_coalesce_local_optional_type_context_2026-12-23.sdn
// doc/08_tracking/bug/db/seed_coalesce_static_default_stays_optional_2026-12-23.sdn
#[test]
fn cross_module_coalesce_static_default_to_required_argument_is_accepted() {
    let main_src = r#"
use context.{Context, row_count}
use table.{Table}

fn total(ctx: Context) -> i64:
    val surfaces = ctx.table ?? Table.empty()
    row_count("rows", surfaces)
"#;
    lower_cross_module_coalesce(main_src)
        .unwrap_or_else(|e| panic!("cross-module `??` static default must be non-optional: {e}"));
}

#[test]
fn cross_module_coalesce_optional_default_to_required_argument_is_rejected() {
    let main_src = r#"
use context.{Context, row_count}
use table.{Table}

fn total(ctx: Context, other: Context) -> i64:
    val surfaces = ctx.table ?? other.table
    row_count("rows", surfaces)
"#;
    let err = lower_cross_module_coalesce(main_src)
        .expect_err("optional fallback can still be absent");
    assert!(
        err.contains("E1003")
            && err.contains("E-OPTION-ARG")
            && err.contains("argument 2 of `row_count` expected `Table`, found `Table?`"),
        "{err}"
    );
}

#[test]
fn cross_module_coalesce_optional_default_to_duplicate_typeid_local_callee_is_rejected() {
    let main_src = r#"
use context.{Context, row_count}
use table.{Table}

fn local_take(table: Table) -> i64:
    table.order.len()

fn total(ctx: Context, other: Context) -> i64:
    val surfaces = ctx.table ?? other.table
    local_take(surfaces)
"#;
    let err = lower_cross_module_coalesce(main_src)
        .expect_err("optional fallback must be rejected even when callee has a duplicate TypeId");
    assert!(
        err.contains("E1003")
            && err.contains("E-OPTION-ARG")
            && err.contains("argument 1 of `local_take` expected `Table`, found `Table?`"),
        "{err}"
    );
}
