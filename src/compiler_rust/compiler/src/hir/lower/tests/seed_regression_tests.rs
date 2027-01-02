//! Regression tests for seed compiler bugs fixed 2026-07-16:
//!
//! - 86e56ca7867 (hir/lower/expr/mod.rs:574-586): qualified `Result.Ok(x)` /
//!   `Option.Some(x)` receivers must lower to static-member/enum construction
//!   (`Global("Result::Ok")` etc.) even when `module.types.lookup("Result")`
//!   misses (builtin generic instantiations are registered unnamed, so
//!   freestanding/entry-closure modules that never lower the enum
//!   declaration never see them in the type registry).
//! - 6b59a8c4bf7 (hir/lower/expr/collections.rs + calls.rs
//!   `lower_struct_init_fields`): struct-init fields must be assigned by
//!   DECLARED field order regardless of source-written order, with missing
//!   fields nil-filled; paren-call and brace-literal forms must agree.

use super::super::super::types::*;
use super::super::*;
use super::parse_and_lower;

#[test]
fn stage2_result_projection_map_filter_preserves_checked_result_and_output_owner() {
    let source = concat!(
        "struct Decoy:\n    filler: i64\n    kind: text\n\n",
        "struct Input:\n    kind: i64\n\n",
        "struct Output:\n    kind: i64\n\n",
        "fn make() -> Result<[Input], text>:\n    Ok([Input(kind: 7)])\n\n",
        "fn probe() -> i64:\n",
        "    make().ok().unwrap().filter(\\item: item.kind > 0).map(\\item: Output(kind: item.kind))[0].kind\n",
    );
    let module = parse_and_lower(source).expect("combined Result and collection lowering");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", function.body);
    assert_eq!(body.matches("rt_enum_payload").count(), 1, "{body}");
    assert!(body.contains("rt_enum_check_variant"), "{body}");
    assert!(body.contains("rt_unwrap_or_trap"), "wrong Result variant must trap: {body}");
    assert!(!body.contains("field_index: 1"), "Decoy cannot provide a field: {body}");
    let HirStmt::Expr(result) = function.body.last().unwrap() else { panic!("expected expression") };
    assert_eq!(result.ty, TypeId::I64);
}

#[test]
fn stage2_nullable_unwrap_evaluates_receiver_once_and_traps_canonical_none() {
    let source = "enum UserKind:\n    Ok(value: i64)\n    Err(value: text)\n    None\n\nfn make() -> UserKind?:\n    nil\n\nfn probe() -> UserKind:\n    make().unwrap()\n";
    let module = parse_and_lower(source).expect("nullable enum lowering");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let HirStmt::Expr(result) = function.body.last().unwrap() else { panic!("expected expression") };
    assert_eq!(module.types.get_type_name(result.ty), Some("UserKind"));
    let HirExprKind::LetIn { local_idx, value, body } = &result.kind else { panic!("receiver once") };
    assert!(format!("{value:?}").contains("Global(\"make\")"));
    let HirExprKind::If { condition, then_branch, else_branch: Some(present) } = &body.kind else { panic!("absence guard") };
    for (expr, expected) in [(condition.as_ref(), "rt_is_none"), (present.as_ref(), "rt_unwrap_or_self")] {
        let HirExprKind::BuiltinCall { name, args } = &expr.kind else { panic!("expected builtin") };
        assert_eq!(name, expected);
        assert_eq!(args.len(), 1);
        assert!(matches!(args[0].kind, HirExprKind::Local(index) if index == *local_idx));
    }
    let HirExprKind::BuiltinCall { name, args } = &then_branch.kind else { panic!("checked absence") };
    assert_eq!(name, "rt_unwrap_or_trap");
    let HirExprKind::BuiltinCall { name, args } = &args[0].kind else { panic!("canonical None constructor") };
    assert_eq!(name, "rt_enum_new");
    assert!(matches!(args[0].kind, HirExprKind::Integer(1)));
    assert!(matches!(args[1].kind, HirExprKind::Integer(tag) if tag == simple_runtime::value::hash_variant_discriminant("None") as i64));
    assert!(matches!(args[2].kind, HirExprKind::Nil));
    assert_eq!(present.ty, result.ty);
    assert!(!format!("{result:?}").contains("rt_enum_payload"));
}

#[test]
fn stage2_indexed_struct_field_keeps_declared_element_owner() {
    let source = "struct Decoy:\n    filler: i64\n    action_id: i64\n\nstruct Runtime:\n    action_id: text\n    state: i64\n\nstruct Coordinator:\n    runtime: [Runtime]\n\nfn probe(coordinator: Coordinator, index: i64) -> text:\n    coordinator.runtime[index].action_id\n";
    let module = parse_and_lower(source).expect("indexed field must use array element owner");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", function.body);
    assert!(
        body.contains("field_index: 0"),
        "Runtime.action_id is slot zero: {body}"
    );
    assert!(
        !body.contains("field_index: 1"),
        "Decoy.action_id must not supply the slot: {body}"
    );
}

#[test]
fn stage2_array_sort_callback_uses_both_declared_element_types() {
    let source = "struct Decoy:\n    filler: i64\n    span: i64\n\nstruct Span:\n    start: i64\n\nstruct Item:\n    span: Span\n\nfn array_sort_by(items: [Item], comparator: i64) -> [Item]:\n    items\n\nfn probe(items: [Item]) -> [Item]:\n    array_sort_by(items, \\a, b: if a.span.start < b.span.start: -1 else: 1)\n";
    let module = parse_and_lower(source).expect("two-parameter sort callback must lower");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", function.body);
    assert!(body.contains("field_index: 0"), "Item.span is slot zero: {body}");
    assert!(
        !body.contains("field_index: 1"),
        "Decoy.span must not supply a slot: {body}"
    );
}

#[test]
fn stage2_nullable_unwrap_field_uses_pointee_owner() {
    let source = "struct Decoy:\n    filler: i64\n    kind: text\n\nstruct Payload:\n    kind: i64\n\nfn probe(value: Payload?) -> i64:\n    val unwrapped = value.unwrap()\n    unwrapped.kind\n";
    let module = parse_and_lower(source).expect("nullable unwrap must retain payload type");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", function.body);
    assert!(body.contains("field_index: 0"), "Payload.kind is slot zero: {body}");
    assert!(
        !body.contains("field_index: 1"),
        "Decoy.kind must not supply a slot: {body}"
    );
}

#[test]
fn stage2_nullable_user_enum_unwrap_keeps_enum_not_first_variant_payload() {
    let source = "enum UserKind:\n    First(value: i64)\n    Second\n\nfn probe(value: UserKind?) -> UserKind:\n    value.unwrap()\n";
    let module = parse_and_lower(source).expect("nullable user enum unwrap must lower");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", function.body);
    assert!(
        body.contains("rt_unwrap_or_self") && body.contains("rt_is_none") && body.contains("rt_unwrap_or_trap"),
        "nullable user enum must unwrap only its outer envelope: {body}"
    );
    assert!(!body.contains("rt_enum_payload"), "must not project First payload: {body}");
}

#[test]
fn stage2_named_map_callback_uses_function_return_not_function_value() {
    let source = "struct Decoy:\n    filler: i64\n    priority: text\n\nstruct Rule:\n    priority: i64\n\nstruct Selected:\n    priority: i64\n\nfn select(rule: Rule) -> Selected:\n    Selected(priority: rule.priority)\n\nfn probe(rules: [Rule]) -> i64:\n    rules.map(select)[0].priority\n";
    let module = parse_and_lower(source).expect("named map callback must lower");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", function.body);
    assert!(body.contains("field_index: 0"), "Selected.priority is slot zero: {body}");
    assert!(!body.contains("field_index: 1"), "Decoy.priority must not supply a slot: {body}");
}

#[test]
fn stage2_nested_numbered_map_placeholder_keeps_input_owner() {
    let source = "struct Decoy:\n    filler: i64\n    priority: text\n\nstruct Rule:\n    priority: i64\n\nstruct Selected:\n    priority: i64\n\nfn probe(rules: [Rule]) -> [Selected]:\n    rules.map(Selected(priority: _1.priority))\n";
    let module = parse_and_lower(source).expect("nested numbered placeholder must lower");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", function.body);
    assert!(body.contains("field_index: 0"), "Rule.priority is slot zero: {body}");
    assert!(!body.contains("field_index: 1"), "Decoy.priority must not supply a slot: {body}");
}

#[test]
fn stage2_map_placeholder_type_field_keeps_input_owner() {
    let source = "struct Decoy:\n    filler: i64\n    type_: text\n\nstruct Param:\n    type_: i64\n\nfn probe(params: [Param]) -> [i64]:\n    params.map(_.type_)\n";
    let module = parse_and_lower(source).expect("type_ placeholder must lower");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", function.body);
    assert!(body.contains("field_index: 0"), "Param.type_ is slot zero: {body}");
    assert!(!body.contains("field_index: 1"), "Decoy.type_ must not supply a slot: {body}");
}

#[test]
fn stage2_map_placeholder_uses_collection_element_owner() {
    let source = "struct Decoy:\n    filler: i64\n    priority: text\n\nstruct Rule:\n    priority: i64\n\nfn probe(rules: [Rule]) -> [i64]:\n    rules.map(_.priority)\n";
    let module = parse_and_lower(source).expect("map placeholder must use array element owner");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", function.body);
    assert!(body.contains("field_index: 0"), "Rule.priority is slot zero: {body}");
    assert!(
        !body.contains("field_index: 1"),
        "Decoy.priority must not supply a slot: {body}"
    );
}

#[test]
fn result_map_placeholder_uses_ok_payload_owner() {
    let source = "struct Decoy:\n    filler: i64\n    roots: [i64]\n\nstruct StorageRootResolution:\n    roots: text\n\nfn inspect() -> Result<StorageRootResolution, text>:\n    Ok(StorageRootResolution(roots: \"ok\"))\n\nfn probe():\n    inspect().map(_.roots)\n";
    let module = parse_and_lower(source).expect("Result.map(_.roots) must lower");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", function.body);
    assert!(body.contains("field_index: 0"), "StorageRootResolution.roots is slot zero: {body}");
    assert!(
        !body.contains("field_index: 1"),
        "Decoy.roots must not supply a slot: {body}"
    );
}

// ---------------------------------------------------------------------------
// jit_is_some_is_none_method_dispatch_gap_2026-08-17 (silent-wrong-value shape)
//
// `.is_some()` / `.is_none()` on a flat-nullable `T?`
// (`HirType::Pointer { inner: T }`) was typed ANY. With an ANY result MIR
// carries no boxing, and the Cranelift arm hands `rt_is_some`'s RAW C bool
// straight to `rt_println_value`: raw `1` is `0b001` = TAG_HEAP and renders
// `nil`, raw `0` collides with boxed integer zero and renders `0`. Measured on
// the JIT lane before the fix: `nil / 0 / 0 / nil` where the interpreter says
// `true / false / false / true`.
// ---------------------------------------------------------------------------

/// Type of the tail `return <recv>.<method>()` expression in `fn_name`.
fn tail_method_call_ty(module: &HirModule, fn_name: &str, method_name: &str) -> Option<TypeId> {
    let function = module.functions.iter().find(|f| f.name == fn_name)?;
    function.body.iter().find_map(|stmt| match stmt {
        HirStmt::Return(Some(expr)) => match &expr.kind {
            HirExprKind::MethodCall { method, .. } if method == method_name => Some(expr.ty),
            _ => None,
        },
        _ => None,
    })
}

#[test]
fn flat_nullable_presence_predicates_are_bool_not_any() {
    // `is_ok`/`is_err` are deliberately absent: their receivers are genuine
    // `Result` ENUMs, handled earlier by `lower_builtin_method_call`, and were
    // measured correct on both engines before and after this change.
    for method in ["is_some", "is_none"] {
        let source = format!(
            "fn produce() -> i64?:\n    return 7\n\nfn probe() -> bool:\n    val a = produce()\n    return a.{}()\n",
            method
        );
        let module = parse_and_lower(&source).expect("flat-nullable presence predicate must lower");
        assert_eq!(
            tail_method_call_ty(&module, "probe", method),
            Some(TypeId::BOOL),
            ".{}() on a flat-nullable T? must be typed BOOL; ANY leaves the JIT's raw \
             rt_is_some result unboxed and it renders as nil/0",
            method
        );
    }
}

#[test]
fn presence_predicate_bool_typing_does_not_leak_to_other_receivers() {
    // A user-declared `is_some` returning something else, on a receiver that is
    // NOT a flat-nullable pointer, must keep its own type — the rule is gated on
    // `HirType::Pointer`, which a struct receiver is not.
    let source = "class Boxy:\n    var n: i64\n\n    fn is_some() -> i64:\n        return 7\n\nfn probe() -> i64:\n    val b = Boxy(n: 1)\n    return b.is_some()\n";
    let module = parse_and_lower(source).expect("struct receiver must lower");
    let ty = tail_method_call_ty(&module, "probe", "is_some");
    assert_ne!(
        ty,
        Some(TypeId::BOOL),
        "a user-declared is_some on a non-nullable receiver must not be forced to BOOL"
    );
}

#[test]
fn unmatched_literal_brace_does_not_consume_later_function_scope() {
    let source = r#"fn open_brace(x: text) -> text:
    " { "

fn main():
    val ob = open_brace("unused")
    val rule = ".a" + ob + "color: red" + " } "
    print("RULE: [" + rule + "]")

main()
"#;
    let module = parse_and_lower(source).expect("literal braces must not leak expressions across functions");
    assert!(module.functions.iter().any(|function| function.name == "open_brace"));
    assert!(module.functions.iter().any(|function| function.name == "main"));
}

#[test]
fn path_typed_string_lowers_to_path_struct_instead_of_text() {
    let source = r#"class Path:
    path: text

fn make_path() -> Path:
    val path = "config/app.toml"_path
    path
"#;
    let module = parse_and_lower(source).expect("_path must lower through the Path constructor");
    let function = module.functions.iter().find(|f| f.name == "make_path").unwrap();
    let HirStmt::Let {
        value: Some(ref expr), ..
    } = function.body[0]
    else {
        panic!("expected let-bound Path construction, got {:?}", function.body[0]);
    };
    let HirExprKind::StructInit { fields, .. } = &expr.kind else {
        panic!("expected Path StructInit, got {:?}", expr.kind);
    };
    assert_eq!(fields.len(), 1);
    assert_eq!(fields[0].kind, HirExprKind::String("config/app.toml".to_string()));
    assert_ne!(expr.ty, TypeId::STRING, "_path suffix must not collapse to text");
}

// =============================================================================
// #1: Result.Ok / Option.Some qualified-receiver routing (86e56ca7867)
// =============================================================================

#[test]
fn result_ok_receiver_lowers_to_static_enum_construct_without_result_registration() {
    // No `Result` type ever appears in a declaration in this module -- matches
    // freestanding/entry-closure kernel modules that never lower the builtin
    // Result enum, so `module.types.lookup("Result")` misses.
    let module = parse_and_lower("fn make() -> i64:\n    val r = Result.Ok(1)\n    return 0\n").unwrap();
    let function = module.functions.iter().find(|f| f.name == "make").unwrap();
    let HirStmt::Let {
        value: Some(ref expr), ..
    } = function.body[0]
    else {
        panic!("expected let binding for Result.Ok(1), got {:?}", function.body[0]);
    };
    let HirExprKind::Call { func: callee, args } = &expr.kind else {
        panic!("expected Call (static enum construct), got {:?}", expr.kind);
    };
    assert_eq!(
        callee.kind,
        HirExprKind::Global("Result::Ok".to_string()),
        "Result.Ok(x) must route through static-member lowering to Global(\"Result::Ok\"), \
         which MIR canonicalizes to MirInst::ResultOk -- NOT a dynamic MethodCallStatic on an \
         unresolved global"
    );
    assert_eq!(args.len(), 1);

    let body = format!("{:?}", function.body);
    assert!(
        !body.contains("method: \"Ok\""),
        "must not degrade to a dynamic method call named \"Ok\" (unresolved-global dispatch): {body}"
    );
}

#[test]
fn option_some_receiver_lowers_to_static_enum_construct_without_option_registration() {
    let module = parse_and_lower("fn make() -> i64:\n    val r = Option.Some(1)\n    return 0\n").unwrap();
    let function = module.functions.iter().find(|f| f.name == "make").unwrap();
    let HirStmt::Let {
        value: Some(ref expr), ..
    } = function.body[0]
    else {
        panic!("expected let binding for Option.Some(1), got {:?}", function.body[0]);
    };
    let HirExprKind::Call { func: callee, args } = &expr.kind else {
        panic!("expected Call (static enum construct), got {:?}", expr.kind);
    };
    assert_eq!(
        callee.kind,
        HirExprKind::Global("Option::Some".to_string()),
        "Option.Some(x) must route through static-member lowering to Global(\"Option::Some\")"
    );
    assert_eq!(args.len(), 1);

    let body = format!("{:?}", function.body);
    assert!(
        !body.contains("method: \"Some\""),
        "must not degrade to a dynamic method call named \"Some\": {body}"
    );
}

/// Sibling: unit-variant `Option.None` (no call args) is FIELD ACCESS syntax,
/// not a method call, so it is NOT covered by the 86e56ca7867 method-call
/// routing fix -- `lower_field_access` (access.rs) only synthesizes an
/// unresolved-type static variant global under `lenient_types`. Documents
/// current behavior: with lenient mode on, it still resolves; this pins the
/// existing lenient-fallback contract so a future refactor of either path
/// doesn't silently regress it.
#[test]
fn option_none_unit_variant_resolves_under_lenient_mode() {
    let source = "fn make() -> i64:\n    val r = Option.None\n    return 0\n";
    let mut parser = simple_parser::Parser::new(source);
    let parsed = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    lowerer.set_lenient_types(true);
    let lowered = lowerer
        .lower_module(&parsed)
        .expect("lowering must succeed under lenient mode");

    let function = lowered.functions.iter().find(|f| f.name == "make").unwrap();
    let HirStmt::Let {
        value: Some(ref expr), ..
    } = function.body[0]
    else {
        panic!("expected let binding for Option.None, got {:?}", function.body[0]);
    };
    assert_eq!(expr.kind, HirExprKind::Global("Option::None".to_string()));
}

/// Sibling: nested generic receivers -- `Result.Ok(Option.Some(1))` -- both
/// qualified calls must route through static-member lowering independently;
/// neither should leak a MethodCallStatic dispatch anywhere in the body.
#[test]
fn nested_result_option_receivers_both_route_through_static_construct() {
    let module = parse_and_lower("fn make() -> i64:\n    val r = Result.Ok(Option.Some(1))\n    return 0\n").unwrap();
    let function = module.functions.iter().find(|f| f.name == "make").unwrap();
    let HirStmt::Let {
        value: Some(ref expr), ..
    } = function.body[0]
    else {
        panic!("expected let binding, got {:?}", function.body[0]);
    };
    let HirExprKind::Call {
        func: outer_callee,
        args: outer_args,
    } = &expr.kind
    else {
        panic!("expected outer Call, got {:?}", expr.kind);
    };
    assert_eq!(outer_callee.kind, HirExprKind::Global("Result::Ok".to_string()));
    assert_eq!(outer_args.len(), 1);

    let HirExprKind::Call {
        func: inner_callee,
        args: inner_args,
    } = &outer_args[0].kind
    else {
        panic!("expected nested Call for Option.Some(1), got {:?}", outer_args[0].kind);
    };
    assert_eq!(inner_callee.kind, HirExprKind::Global("Option::Some".to_string()));
    assert_eq!(inner_args.len(), 1);

    let body = format!("{:?}", function.body);
    assert!(
        !body.contains("method: \"Ok\"") && !body.contains("method: \"Some\""),
        "nested Result/Option receivers must not leak dynamic method-call dispatch: {body}"
    );
}

/// A declared generic `Result<T, E>` local must retain its enum identity until
/// `.ok` / `.err` projection lowering.  The Windows seed previously erased the
/// local to `i64`, then treated `.ok` as a struct property and dropped the JIT
/// module before the interpreter attempted an enum-to-int conversion.
#[test]
fn annotated_result_local_projects_ok_payload() {
    let source = "fn declared_ok(value: i64) -> Result<i64, text>:\n    Ok(value)\n\nfn main() -> i64:\n    val declared: Result<i64, text> = declared_ok(41)\n    val inferred = declared.ok\n    inferred + 1\n";
    let module = parse_and_lower(source).expect("annotated Result.ok must lower");
    let function = module.functions.iter().find(|f| f.name == "main").unwrap();
    let HirStmt::Let {
        value: Some(expr), ty, ..
    } = &function.body[1]
    else {
        panic!("expected projected Result.ok binding, got {:?}", function.body[1]);
    };
    assert_eq!(*ty, TypeId::I64, "Result.ok must retain its declared payload type");
    assert!(
        matches!(expr.kind, HirExprKind::If { .. }),
        "Result.ok must lower to discriminant-guarded payload projection, got {:?}",
        expr.kind
    );
}

#[test]
fn array_index_declared_element_keeps_field_layout() {
    let source = concat!(
        "struct Action:\n",
        "    pad: i64\n",
        "    priority: i64\n",
        "    action_id: text\n",
        "\n",
        "struct Decoy:\n",
        "    action_id: i64\n",
        "\n",
        "fn probe() -> text:\n",
        "    var ready: [Action] = [Action(pad: 0, priority: 1, action_id: \"go\")]\n",
        "    return ready[0].action_id\n",
    );
    let module = parse_and_lower(source).expect("array index must retain Action owner");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    assert!(matches!(
        function.body.last(),
        Some(HirStmt::Return(Some(HirExpr {
            kind: HirExprKind::FieldAccess { field_index: 2, .. },
            ty: TypeId::STRING,
        })))
    ));
}

#[test]
fn array_map_placeholder_uses_declared_element_field_layout() {
    let source = concat!(
        "struct Param:\n",
        "    pad: i64\n",
        "    type_: text\n",
        "\n",
        "struct Decoy:\n",
        "    type_: i64\n",
        "\n",
        "fn probe(params: [Param]):\n",
        "    params.map(_.type_)\n",
    );
    let module = parse_and_lower(source).expect("map placeholder must inherit array element type");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let Some(HirStmt::Expr(HirExpr {
        kind: HirExprKind::MethodCall { args, .. },
        ..
    })) = function.body.last()
    else {
        panic!("expected map call, got {:?}", function.body.last());
    };
    let Some(HirExpr {
        kind: HirExprKind::Lambda { params, body, .. },
        ..
    }) = args.first()
    else {
        panic!("expected placeholder lambda, got {args:?}");
    };
    assert_eq!(module.types.get_type_name(params[0].1), Some("Param"));
    assert!(matches!(body.kind, HirExprKind::FieldAccess { field_index: 1, .. }));
    assert_eq!(body.ty, TypeId::STRING);
}

#[test]
fn result_ok_call_unwrap_retains_nominal_payload_field_layout() {
    let source = concat!(
        "struct Outcome:\n",
        "    pad: i64\n",
        "    transformed: i64\n",
        "\n",
        "impl Outcome:\n",
        "    fn unwrap() -> text:\n",
        "        \"hostile\"\n",
        "\n",
        "struct Decoy:\n",
        "    transformed: bool\n",
        "\n",
        "fn make() -> Result<Outcome, text>:\n",
        "    Ok(Outcome(pad: 1, transformed: 7))\n",
        "\n",
        "fn probe() -> i64:\n",
        "    val typed_result = make()\n",
        "    val typed_outcome = typed_result.ok().unwrap()\n",
        "    typed_outcome.transformed\n",
    );
    let module = parse_and_lower(source).expect("Result.ok().unwrap() must keep Outcome owner");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let owner = function
        .locals
        .iter()
        .find(|local| local.name == "typed_outcome")
        .unwrap();
    assert_eq!(module.types.get_type_name(owner.ty), Some("Outcome"));
    let HirStmt::Let {
        value: Some(projected), ..
    } = &function.body[1]
    else {
        panic!("expected typed_outcome binding, got {:?}", function.body[1]);
    };
    let HirExprKind::LetIn { body, .. } = &projected.kind else {
        panic!("Result.ok().unwrap() must bind the Result once: {projected:?}");
    };
    let HirExprKind::If {
        condition,
        then_branch,
        else_branch: Some(else_branch),
    } = &body.kind
    else {
        panic!("Result.ok().unwrap() must check the outer variant: {body:?}");
    };
    assert!(format!("{condition:?}").contains("rt_enum_check_variant"));
    assert!(matches!(then_branch.kind, HirExprKind::BuiltinCall { ref name, .. } if name == "rt_enum_payload"));
    assert!(format!("{else_branch:?}").contains("rt_unwrap_or_trap"));
    assert!(!format!("{projected:?}").contains("method: \"unwrap\""));
    assert!(matches!(
        function.body.last(),
        Some(HirStmt::Expr(HirExpr {
            kind: HirExprKind::FieldAccess { field_index: 1, .. },
            ty: TypeId::I64,
        }))
    ));
}

#[test]
fn result_ok_err_methods_return_options_and_guard_wrong_variant() {
    let source = concat!(
        "fn good() -> Result<i64, text>:\n    Ok(7)\n\n",
        "fn bad() -> Result<i64, text>:\n    Err(\"no\")\n\n",
        "fn probe() -> bool:\n",
        "    val present = good().ok()\n",
        "    val absent = bad().ok()\n",
        "    val error = bad().err()\n",
        "    present.is_some() and absent.is_none() and error.is_some()\n",
    );
    let module = parse_and_lower(source).expect("Result methods must lower to Option projections");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    for stmt in function.body.iter().take(3) {
        let HirStmt::Let {
            value: Some(projected), ..
        } = stmt
        else {
            panic!("expected projection: {stmt:?}")
        };
        assert_eq!(module.types.get_type_name(projected.ty), Some("Option"));
        let HirExprKind::LetIn { body, .. } = &projected.kind else {
            panic!("receiver must be evaluated once: {projected:?}")
        };
        let HirExprKind::If {
            condition,
            then_branch,
            else_branch: Some(else_branch),
        } = &body.kind
        else {
            panic!("projection must guard the outer Result: {body:?}")
        };
        let check = format!("{condition:?}");
        assert!(
            check.contains("rt_enum_check_variant") && check.contains("Integer(2)"),
            "{check}"
        );
        assert!(format!("{then_branch:?}").contains("Option::Some"));
        assert!(format!("{else_branch:?}").contains("Option::None"));
    }
}

#[test]
fn nested_enum_result_projection_unwraps_only_outer_result() {
    let source = concat!(
        "fn make() -> Result<Option<i64>, text>:\n    Ok(Option.Some(11))\n\n",
        "fn probe() -> Option<i64>:\n    make().ok().unwrap()\n",
    );
    let module = parse_and_lower(source).expect("nested Option payload must remain intact");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let HirStmt::Expr(projected) = function.body.last().unwrap() else {
        panic!("expected expression")
    };
    let body = format!("{projected:?}");
    assert_eq!(
        body.matches("rt_enum_payload").count(),
        1,
        "nested payload must not be extracted twice: {body}"
    );
    assert_eq!(module.types.get_type_name(projected.ty), Some("Option"));
}

#[test]
fn annotated_result_local_projects_err_payload() {
    let source = "fn declared_err() -> Result<i64, text>:\n    Err(\"provider-error\")\n\nfn main() -> text:\n    val declared: Result<i64, text> = declared_err()\n    return declared.err\n";
    let module = parse_and_lower(source).expect("annotated Result.err must lower");
    let function = module.functions.iter().find(|f| f.name == "main").unwrap();
    let HirStmt::Return(Some(expr)) = &function.body[1] else {
        panic!("expected projected Result.err return, got {:?}", function.body[1]);
    };
    assert_eq!(
        expr.ty,
        TypeId::STRING,
        "Result.err must retain its declared payload type"
    );
    assert!(matches!(expr.kind, HirExprKind::If { .. }));
}

// =============================================================================
// #3: struct-init fields lowered by DECLARED order + nil-fill (6b59a8c4bf7)
// =============================================================================

fn struct_init_fields<'a>(function: &'a HirFunction) -> &'a Vec<HirExpr> {
    let HirStmt::Let {
        value: Some(ref expr), ..
    } = function.body[0]
    else {
        panic!("expected let binding, got {:?}", function.body[0]);
    };
    let HirExprKind::StructInit { fields, .. } = &expr.kind else {
        panic!("expected StructInit, got {:?}", expr.kind);
    };
    fields
}

#[test]
fn struct_init_brace_form_lowers_fields_in_declared_order_regardless_of_written_order() {
    let module = parse_and_lower(
        "struct Point:\n    x: i64\n    y: i64\n    z: i64\n\nfn test() -> i64:\n    val p = Point { z: 3, x: 1, y: 2 }\n    return 0\n",
    )
    .unwrap();
    let function = module.functions.iter().find(|f| f.name == "test").unwrap();
    let fields = struct_init_fields(function);
    assert_eq!(fields.len(), 3);
    assert_eq!(
        fields[0].kind,
        HirExprKind::Integer(1),
        "declared slot 0 (x) must get the x: 1 value"
    );
    assert_eq!(
        fields[1].kind,
        HirExprKind::Integer(2),
        "declared slot 1 (y) must get the y: 2 value"
    );
    assert_eq!(
        fields[2].kind,
        HirExprKind::Integer(3),
        "declared slot 2 (z) must get the z: 3 value"
    );
}

#[test]
fn struct_init_paren_form_agrees_with_brace_form_on_declared_order() {
    let module = parse_and_lower(
        "struct Point:\n    x: i64\n    y: i64\n    z: i64\n\nfn test() -> i64:\n    val p = Point(z: 3, x: 1, y: 2)\n    return 0\n",
    )
    .unwrap();
    let function = module.functions.iter().find(|f| f.name == "test").unwrap();
    let fields = struct_init_fields(function);
    assert_eq!(fields.len(), 3);
    assert_eq!(
        fields[0].kind,
        HirExprKind::Integer(1),
        "paren form must match brace form: declared slot 0 (x)"
    );
    assert_eq!(
        fields[1].kind,
        HirExprKind::Integer(2),
        "paren form must match brace form: declared slot 1 (y)"
    );
    assert_eq!(
        fields[2].kind,
        HirExprKind::Integer(3),
        "paren form must match brace form: declared slot 2 (z)"
    );
}

#[test]
fn struct_init_partial_fields_nil_fill_missing_declared_slots() {
    let module = parse_and_lower(
        "struct Point:\n    x: i64\n    y: i64\n    z: i64\n\nfn test() -> i64:\n    val p = Point { x: 10, z: 30 }\n    return 0\n",
    )
    .unwrap();
    let function = module.functions.iter().find(|f| f.name == "test").unwrap();
    let fields = struct_init_fields(function);
    assert_eq!(fields.len(), 3);
    assert_eq!(fields[0].kind, HirExprKind::Integer(10), "x provided");
    assert_eq!(
        fields[1].kind,
        HirExprKind::Nil,
        "y omitted -- must nil-fill, not shift z into slot 1"
    );
    assert_eq!(
        fields[2].kind,
        HirExprKind::Integer(30),
        "z provided, must stay in its own declared slot"
    );
}

/// Sibling: zero explicit fields -- every declared slot must nil-fill (not
/// panic, not leave the fields vector short).
#[test]
fn struct_init_zero_fields_nil_fills_all_declared_slots() {
    let module = parse_and_lower(
        "struct Point:\n    x: i64\n    y: i64\n    z: i64\n\nfn test() -> i64:\n    val p = Point()\n    return 0\n",
    )
    .unwrap();
    let function = module.functions.iter().find(|f| f.name == "test").unwrap();
    let fields = struct_init_fields(function);
    assert_eq!(
        fields.len(),
        3,
        "all 3 declared fields must be present even with zero provided args"
    );
    for (idx, field) in fields.iter().enumerate() {
        assert_eq!(
            field.kind,
            HirExprKind::Nil,
            "slot {idx} must nil-fill when nothing is provided"
        );
    }
}

/// Sibling: all fields provided, all out of declared order (paren form).
#[test]
fn struct_init_all_fields_named_out_of_declared_order() {
    let module = parse_and_lower(
        "struct Widget:\n    a: i64\n    b: i64\n    c: i64\n    d: i64\n\nfn test() -> i64:\n    val w = Widget(d: 4, b: 2, a: 1, c: 3)\n    return 0\n",
    )
    .unwrap();
    let function = module.functions.iter().find(|f| f.name == "test").unwrap();
    let fields = struct_init_fields(function);
    assert_eq!(fields.len(), 4);
    assert_eq!(fields[0].kind, HirExprKind::Integer(1), "a");
    assert_eq!(fields[1].kind, HirExprKind::Integer(2), "b");
    assert_eq!(fields[2].kind, HirExprKind::Integer(3), "c");
    assert_eq!(fields[3].kind, HirExprKind::Integer(4), "d");
}

/// stage2 native enum-dispatch wall (2026-08-28): an `if val pl = optional:`
/// binding carries the POINTER (`T?`) type, so `match pl: case Variant(x)`
/// must still resolve the variant's payload field types through the pointee
/// enum. Pre-fix, the expected-type branch only unwrapped Pointer for `Some`,
/// so every other variant fell into the wildcard "_" search — a HashMap walk
/// returning the FIRST enum owning a same-named variant, per-process-random
/// when a decoy enum shares the name (`Tuple` has 3+ owners in the compiler
/// closure). That typed the binding ANY, downstream field access was
/// index-guessed against an unrelated struct, and the compiled stage2 binary
/// dispatched `match pat.kind` to `case _` (the `nested match pattern kind
/// not supported inside an enum payload` wall, plus the add-two-dead-externs
/// heisenbug).
#[test]
fn optional_enum_payload_binding_resolves_variant_fields_through_pointer() {
    use crate::hir::lower::lowerer::Lowerer;
    use crate::hir::{HirType, TypeId};

    let mut lowerer = Lowerer::new();
    // A decoy enum with the same bare variant name but a DIFFERENT payload
    // shape. Registered FIRST so a first-match walk that ignored the expected
    // type can plausibly land on it.
    let decoy = lowerer.module.types.register(HirType::Enum {
        name: "DecoyPayload".to_string(),
        variants: vec![
            ("Tuple".to_string(), Some(vec![TypeId::I64, TypeId::STRING])),
            ("Other".to_string(), None),
        ],
        generic_params: vec![],
        is_generic_template: false,
        type_bindings: Default::default(),
    });
    let _ = decoy;
    let pat_array = lowerer.module.types.register(HirType::Array {
        element: TypeId::ANY,
        size: None,
    });
    let payload_enum = lowerer.module.types.register(HirType::Enum {
        name: "PPayload".to_string(),
        variants: vec![("Tuple".to_string(), Some(vec![pat_array]))],
        generic_params: vec![],
        is_generic_template: false,
        type_bindings: Default::default(),
    });
    let optional_payload = lowerer.module.types.register(HirType::Pointer {
        kind: crate::hir::PointerKind::Shared,
        capability: simple_parser::ast::ReferenceCapability::Shared,
        inner: payload_enum,
    });

    // The subject is typed `PPayload?` (Pointer to the enum), exactly what an
    // `if val pl = payload:` unwrap binding carries. The variant is spelled
    // bare (`case Tuple(...)`), so enum_name is the parser's "_" placeholder.
    let fields = lowerer.get_enum_variant_field_types_with_hint("_", "Tuple", optional_payload);
    assert_eq!(
        fields,
        Some(vec![pat_array]),
        "payload field types must come from the POINTEE enum (PPayload), not \
         from a HashMap-order-dependent walk that can land on DecoyPayload"
    );
}

/// Genuine-ambiguity tie-break path in the wildcard `"_"` variant-owner
/// search: when TWO enums both own a variant of the same bare name AND their
/// payload shapes genuinely disagree, `get_enum_variant_field_types_with_hint`
/// cannot resolve the receiver's real owner from an ANY expected type alone.
/// It must not silently return whichever HashMap iteration produced first
/// (the original heisenbug); instead it must deterministically pick by
/// smallest owner name, so a wrong pick is at least stable and diagnosable.
/// This exercises the branch the accepted verify report flagged as untested
/// (`VERIFY_enum_dispatch.md` §2 / §3b): "No test covers the tie-break path".
#[test]
fn ambiguous_wildcard_variant_owner_picks_smallest_name_deterministically() {
    use crate::hir::lower::lowerer::Lowerer;
    use crate::hir::{HirType, TypeId};

    let mut lowerer = Lowerer::new();
    // Two owners of a same-named variant, genuinely different payloads, and
    // no Pointer/expected-type information to disambiguate (ANY receiver).
    let _zeta = lowerer.module.types.register(HirType::Enum {
        name: "ZetaKind".to_string(),
        variants: vec![("Shared".to_string(), Some(vec![TypeId::I64]))],
        generic_params: vec![],
        is_generic_template: false,
        type_bindings: Default::default(),
    });
    let _alpha = lowerer.module.types.register(HirType::Enum {
        name: "AlphaKind".to_string(),
        variants: vec![("Shared".to_string(), Some(vec![TypeId::STRING, TypeId::BOOL]))],
        generic_params: vec![],
        is_generic_template: false,
        type_bindings: Default::default(),
    });

    let fields = lowerer.get_enum_variant_field_types_with_hint("_", "Shared", TypeId::ANY);
    // "AlphaKind" < "ZetaKind" lexicographically -> deterministic pick must
    // be AlphaKind's payload, every run, regardless of registration order or
    // per-process HashMap RandomState.
    assert_eq!(
        fields,
        Some(vec![TypeId::STRING, TypeId::BOOL]),
        "on genuine disagreement the wildcard search must deterministically \
         pick the smallest-named owner (AlphaKind), not a random HashMap-order \
         first-match"
    );
}

/// Regression: `text?` force-unwrap must keep the STRING type.
///
/// Incident 2026-11-07 (`stage2_new3_native_build_worker_av_c01_2026-11-07`):
/// `incremental_fingerprint_digest_valid_v1(digest_opt: text?)` did
/// `val digest = digest_opt.unwrap()` and then `digest.byte_at(index)`. The
/// unwrap result was typed ANY, so MIR could not route `byte_at` to
/// `rt_string_byte_at` and left a name-dispatched method call that the LLVM
/// suffix-match fallback bound to the unrelated
/// `StrictSdnReaderV1.byte_at(offset)` (same leaf, same arity). The rebuilt
/// stage2 then AV'd (0xC0000005, read at 0x48) inside that method on every
/// native-build, before compiling a single module.
#[test]
fn stage2_text_optional_unwrap_keeps_string_type_for_byte_at() {
    let source = concat!(
        "class Decoy:\n    bytes: [u8]\n\n    fn byte_at(offset: i64) -> i64:\n        self.bytes[offset].to_i64()\n\n",
        "fn digest_valid(digest_opt: text?) -> bool:\n",
        "    if digest_opt == nil: return false\n",
        "    val digest = digest_opt.unwrap()\n",
        "    if digest.len() != 64: return false\n",
        "    for index in 0..64:\n",
        "        val byte = digest.byte_at(index) as i64\n",
        "        if not ((byte >= 48 and byte <= 57) or (byte >= 97 and byte <= 102)):\n",
        "            return false\n",
        "    true\n",
    );
    let module = parse_and_lower(source).expect("text? unwrap lowering");
    let function = module.functions.iter().find(|f| f.name == "digest_valid").unwrap();
    let digest = function
        .locals
        .iter()
        .find(|local| local.name == "digest")
        .expect("`digest` local");
    assert_eq!(
        digest.ty,
        TypeId::STRING,
        "`text?`.unwrap() must be typed STRING, got {:?}",
        module.types.get(digest.ty)
    );
    let body = format!("{:?}", function.body);
    assert!(
        !body.contains("method: \"unwrap\""),
        "unwrap on a nullable text must lower to a builtin, not a name-dispatched method: {body}"
    );
}

#[test]
fn local_named_vec_index_assignment_lowers_to_index_not_vec_literal() {
    // Bug: local_named_vec_makes_index_assignment_a_vec_literal_lvalue_2026-09-05
    // The parser reads `vec[...]` as a SIMD VecLiteral without scope
    // knowledge, so `vec[i] = x` on a local named `vec` reached MIR as a
    // VecLiteral lvalue ("complex lvalue"). The bound local must win.
    let source = concat!(
        "fn probe() -> f64:\n",
        "    var vec: [f64] = []\n",
        "    var i = 0\n",
        "    while i < 4:\n",
        "        vec.push(0.0)\n",
        "        i = i + 1\n",
        "    vec[0] = 1.0\n",
        "    1.0\n",
    );
    let module = parse_and_lower(source).expect("vec-local index assignment lowers");
    let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let assigns_index = function.body.iter().any(|stmt| match stmt {
        HirStmt::Assign { target, .. } => matches!(target.kind, HirExprKind::Index { .. }),
        _ => false,
    });
    assert!(
        assigns_index,
        "vec[0] = 1.0 on a bound local must lower to an Index assignment: {:?}",
        function.body
    );
    assert!(
        !function.body.iter().any(|stmt| match stmt {
            HirStmt::Assign { target, .. } => matches!(target.kind, HirExprKind::VecLiteral(_)),
            _ => false,
        }),
        "no VecLiteral lvalue may survive: {:?}",
        function.body
    );
}

#[test]
fn vec_literal_assignment_target_without_local_stays_rejected() {
    // Without a bound `vec` the rewrite must not mint an index: the shape
    // stays a compile error (UnknownVariable at HIR), never an Index.
    let source = "fn probe():\n    vec[0] = 1.0\n";
    let result = parse_and_lower(source);
    assert!(
        result.is_err(),
        "unbound vec[...] assignment must stay rejected, got {:?}",
        result.map(|m| format!("{:?}", m.functions.iter().map(|f| &f.name).collect::<Vec<_>>()))
    );
}

#[test]
fn imported_generic_visitor_walk_hir_expr_infers_struct_return_without_type_annotation() {
    use simple_parser::Parser;
    use crate::module_resolver::ModuleResolver;
    use tempfile::TempDir;

    let dir = TempDir::new().expect("tempdir");
    let src = dir.path().join("src");
    std::fs::create_dir_all(src.join("compiler/hir/generated")).unwrap();
    std::fs::write(
        src.join("compiler/hir/generated/hir_visitor.spl"),
        concat!(
            "struct HirExpr:\n    line: i64\n\n",
            "struct HirWalkNode:\n    line: i64\n\n",
            "fn walk_hir_expr<C>(node: HirExpr, ctx: C, f: fn(HirWalkNode, C) -> C) -> C:\n    ctx\n",
        ),
    )
    .unwrap();
    let entry_source = concat!(
        "use compiler.hir.generated.hir_visitor.{HirExpr, HirWalkNode, walk_hir_expr, walk_hir_expr as walk_aliased}\n\n",
        "struct MatchSiteScan:\n    sites: [i64]\n\n",
        "fn collect_match_site(node: HirWalkNode, acc: MatchSiteScan) -> MatchSiteScan:\n    acc\n\n",
        "fn walk_expr(e: HirExpr, acc: [i64]) -> [i64]:\n",
        "    val start = MatchSiteScan(sites: acc)\n",
        "    val done = walk_hir_expr(e, start, collect_match_site)\n",
        "    val done_aliased = walk_aliased(e, start, collect_match_site)\n",
        "    val done_explicit = walk_hir_expr<MatchSiteScan>(e, start, collect_match_site)\n",
        "    val direct_len = walk_hir_expr(e, start, collect_match_site).sites.len()\n",
        "    if done_aliased.sites.len() == done_explicit.sites.len() and direct_len >= 0:\n",
        "        return done.sites\n",
        "    done.sites\n",
    );
    let main_path = src.join("main.spl");
    std::fs::write(&main_path, entry_source).unwrap();
    let ast = Parser::new(entry_source).parse().expect("parse");
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
    let hir = Lowerer::with_module_resolver(resolver, main_path)
        .lower_module(&ast)
        .expect("imported generic visitor call must infer MatchSiteScan without annotation");
    let walk_expr = hir.functions.iter().find(|f| f.name == "walk_expr").unwrap();
    for local_name in ["done", "done_aliased", "done_explicit"] {
        let local = walk_expr.locals.iter().find(|l| l.name == local_name).unwrap();
        assert_eq!(
            hir.types.get_type_name(local.ty),
            Some("MatchSiteScan"),
            "local {local_name} must inherit MatchSiteScan instead of ANY"
        );
    }
    crate::mir::lower_to_mir(&hir).expect("MIR lowering must succeed for inferred MatchSiteScan return");
}

#[test]
fn flattened_generic_identity_return_isolates_colliding_symbols_and_infers_struct() {
    use simple_parser::ast::{Attribute, ConstStmt, Expr, Node, Visibility};
    use simple_parser::token::Span;
    use simple_parser::Parser;

    let binding_marker = |importer: &str, local: &str, source_owner: &str, source_name: &str| -> Node {
        Node::Const(ConstStmt {
            span: Span::new(0, 0, 0, 0),
            name: format!(
                "{}{}:{importer}{}:{local}{}:{source_owner}{}:{source_name}",
                crate::interpreter::FLATTEN_IMPORT_BINDING_MARKER_PREFIX,
                importer.len(),
                local.len(),
                source_owner.len(),
                source_name.len()
            ),
            ty: None,
            value: Expr::Nil,
            visibility: Visibility::Private,
            attributes: vec![],
        })
    };

    let tag_items = |source: &str, owner: &str| -> Vec<Node> {
        let parsed = Parser::new(source).parse().expect("parse");
        parsed
            .items
            .into_iter()
            .map(|mut item| {
                let make_attr = |span| Attribute {
                    span,
                    name: format!("{}{owner}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX),
                    value: None,
                    args: None,
                    named_args: None,
                };
                match &mut item {
                    Node::Function(f) => crate::interpreter::tag_function_module_owner(f, owner),
                    Node::Struct(s) => s.attributes.push(make_attr(s.span)),
                    Node::Class(c) => c.attributes.push(make_attr(c.span)),
                    _ => {}
                }
                item
            })
            .collect()
    };

    let mut nodes = tag_items(
        "struct MatchSiteScan:\n    sites: [i64]\n\nfn walk_hir_expr<C>(ctx: C) -> C:\n    ctx\n",
        "visitor_mod.spl",
    );
    nodes.extend(tag_items(
        "fn walk_hir_expr(x: i64) -> i64:\n    x + 1\n\nfn collide_caller() -> i64:\n    walk_hir_expr(41)\n",
        "plain_mod.spl",
    ));
    let mut entry = Parser::new(
        "fn walk_expr(acc: [i64]) -> [i64]:\n    val start = MatchSiteScan(sites: acc)\n    val done = walk_hir_expr(start)\n    done.sites\n",
    )
    .parse()
    .expect("parse entry");
    entry
        .items
        .push(binding_marker("<entry>", "MatchSiteScan", "visitor_mod.spl", "MatchSiteScan"));
    entry
        .items
        .push(binding_marker("<entry>", "walk_hir_expr", "visitor_mod.spl", "walk_hir_expr"));
    entry.items.extend(nodes);

    let hir = crate::hir::lower(&entry).expect("flattened colliding generic identity");
    let walk_expr = hir.functions.iter().find(|f| f.name == "walk_expr").unwrap();
    let done_local = walk_expr.locals.iter().find(|l| l.name == "done").unwrap();
    assert_eq!(hir.types.get_type_name(done_local.ty), Some("MatchSiteScan"));
}

/// Bug `seed_jit_extern_return_type_last_wins_2026-11-27`: two co-compiled
/// modules declare the same runtime extern with different return types. Each
/// call must be typed by its own module's declaration; before the fix the LAST
/// registered declaration typed every call, so the frontend's `text` payload
/// read was typed `i64`, int-boxed, and crashed `rt_text_eq_any`.
#[test]
fn flattened_extern_return_type_follows_calling_module_declaration() {
    use simple_parser::ast::{Attribute, Node};
    use simple_parser::Parser;
    let tag_items = |source: &str, owner: &str| -> Vec<Node> {
        let parsed = Parser::new(source).parse().expect("parse");
        parsed
            .items
            .into_iter()
            .map(|mut item| {
                let make_attr = |span| Attribute {
                    span,
                    name: format!("{}{owner}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX),
                    value: None,
                    args: None,
                    named_args: None,
                };
                match &mut item {
                    Node::Function(f) => crate::interpreter::tag_function_module_owner(f, owner),
                    Node::Extern(e) => e.attributes.push(make_attr(e.span)),
                    _ => {}
                }
                item
            })
            .collect()
    };

    let mut entry = Parser::new("fn main() -> i64:\n    0\n").parse().expect("parse entry");
    entry.items.extend(tag_items(
        "extern fn rt_word_get(t: i64, i: i64) -> text\n\nfn text_reader(t: i64) -> text:\n    val s = rt_word_get(t, 0)\n    s\n",
        "frontend_mod.spl",
    ));
    // Loaded LAST: under last-wins it would type the frontend's call too.
    entry.items.extend(tag_items(
        "extern fn rt_word_get(t: i64, i: i64) -> i64\n\nfn word_reader(t: i64) -> i64:\n    val w = rt_word_get(t, 0)\n    w\n",
        "enum_wire_mod.spl",
    ));

    let hir = crate::hir::lower(&entry).expect("flattened conflicting extern declarations");
    let local_ty = |func: &str, local: &str| {
        let f = hir.functions.iter().find(|f| f.name == func).unwrap();
        f.locals.iter().find(|l| l.name == local).unwrap().ty
    };
    assert_eq!(local_ty("text_reader", "s"), TypeId::STRING);
    assert_eq!(local_ty("word_reader", "w"), TypeId::I64);
}

/// Bug `seed_jit_check_refuses_every_file_with_a_type_name_2026-12-31`:
/// Co-compiled modules may declare `extern fn rt_tuple_get` with conflicting
/// parameter shapes (`(i64, i64) -> T?` in `parser_types_expr.spl` vs
/// `((i64, i64), i64) -> i64` in `rt_prims.spl`). Each call must stamp its
/// owning module's `HirType::Function` onto `func.ty` so MIR's
/// `callee_param_types` honors the caller's own parameter types rather than
/// the last-wins flat `extern_param_types`.
#[test]
fn flattened_extern_param_types_follow_calling_module_declaration() {
    use crate::hir::{HirExprKind, HirStmt, HirType};
    use simple_parser::ast::{Attribute, Node};
    use simple_parser::Parser;

    let tag_items = |source: &str, owner: &str| -> Vec<Node> {
        let parsed = Parser::new(source).parse().expect("parse");
        parsed
            .items
            .into_iter()
            .map(|mut item| {
                let make_attr = |span| Attribute {
                    span,
                    name: format!("{}{owner}", crate::interpreter::FLATTEN_MODULE_OWNER_ATTR_PREFIX),
                    value: None,
                    args: None,
                    named_args: None,
                };
                match &mut item {
                    Node::Function(f) => crate::interpreter::tag_function_module_owner(f, owner),
                    Node::Extern(e) => e.attributes.push(make_attr(e.span)),
                    _ => {}
                }
                item
            })
            .collect()
    };

    let mut entry = Parser::new("fn main() -> i64:\n    0\n").parse().expect("parse entry");
    entry.items.extend(tag_items(
        "extern fn rt_tuple_get<T>(tuple: i64, index: i64) -> T?\n\nfn raw_reader(tuple: any) -> text?:\n    rt_tuple_get<text>(tuple, 0)\n",
        "parser_types_expr.spl",
    ));
    entry.items.extend(tag_items(
        "extern fn rt_tuple_get(pair: (i64, i64), index: i64) -> i64\n\nfn pair_reader(pair: (i64, i64)) -> i64:\n    rt_tuple_get(pair, 0)\n",
        "rt_prims.spl",
    ));

    let hir = crate::hir::lower(&entry).expect("flattened conflicting extern param declarations");
    let first_param_ty = |func_name: &str| -> TypeId {
        let f = hir.functions.iter().find(|f| f.name == func_name).unwrap();
        let call_expr = f
            .body
            .iter()
            .find_map(|stmt| match stmt {
                HirStmt::Return(Some(e)) | HirStmt::Expr(e) => Some(e),
                _ => None,
            })
            .expect("call body");
        let HirExprKind::Call { func, .. } = &call_expr.kind else {
            panic!("expected HirExprKind::Call, got {:?}", call_expr.kind);
        };
        let Some(HirType::Function { params, .. }) = hir.types.get(func.ty) else {
            panic!("expected owner-scoped HirType::Function on callee.ty, got {:?}", hir.types.get(func.ty));
        };
        params[0]
    };

    assert_eq!(
        first_param_ty("raw_reader"),
        TypeId::I64,
        "parser_types_expr.spl must keep its own i64 first parameter"
    );
    assert!(
        matches!(hir.types.get(first_param_ty("pair_reader")), Some(HirType::Tuple(_))),
        "rt_prims.spl must keep its own tuple first parameter"
    );
}

/// Bug `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28`
/// (script lane): the flattened unit holds one free `fn byte_len(data: [u8])`.
/// A module that neither defines nor imports it calls `x.byte_len()` on an
/// untyped `x`; the receiver must lower as a text so the call is the builtin,
/// not a bare name codegen binds to that function. Inside the defining module
/// the function is in scope and the receiver stays erased.
#[test]
fn flattened_out_of_scope_free_byte_len_leaves_text_builtin_on_untyped_receiver() {
    use simple_parser::ast::Node;
    use simple_parser::Parser;
    let tag_items = |source: &str, owner: &str| -> Vec<Node> {
        let parsed = Parser::new(source).parse().expect("parse");
        parsed
            .items
            .into_iter()
            .map(|mut item| {
                if let Node::Function(f) = &mut item {
                    crate::interpreter::tag_function_module_owner(f, owner);
                }
                item
            })
            .collect()
    };

    let mut entry = Parser::new("fn main() -> i64:\n    0\n").parse().expect("parse entry");
    entry.items.extend(tag_items(
        "fn byte_len(data: [u8]) -> i64:\n    99\n\nfn own_len(x) -> i64:\n    x.byte_len()\n",
        "bytes_mod.spl",
    ));
    entry.items.extend(tag_items(
        "fn untyped_len(x) -> i64:\n    x.byte_len()\n\nfn untyped_count(x) -> i64:\n    x.char_count()\n",
        "other_mod.spl",
    ));

    // Untyped parameters need the lenient mode the script lane lowers with.
    let mut lowerer = Lowerer::new();
    lowerer.set_lenient_types(true);
    let hir = lowerer.lower_module(&entry).expect("flattened unit lowers");
    let body = |func: &str| {
        let f = hir.functions.iter().find(|f| f.name == func).unwrap();
        format!("{:?}", f.body)
    };
    let text_receiver = format!("ty: {:?} }}, method: \"byte_len\"", TypeId::STRING);
    let untyped = body("untyped_len");
    assert!(untyped.contains(&text_receiver), "out-of-scope free fn: receiver must be text, got {untyped}");
    let own = body("own_len");
    assert!(own.contains("method: \"byte_len\""), "own_len must still call byte_len, got {own}");
    assert!(!own.contains(&text_receiver), "in-scope free fn: receiver must stay erased, got {own}");
    // No free `char_count` exists in the unit, so nothing can capture it and
    // the receiver is left as written.
    let count = body("untyped_count");
    assert!(
        !count.contains(&format!("ty: {:?} }}, method: \"char_count\"", TypeId::STRING)),
        "no candidate to guard against, got {count}"
    );
}

#[test]
fn text_to_bytes_returns_i64_array() {
    let module = parse_and_lower("fn probe(s: text) -> [i64]:\n    s.to_bytes()\n").unwrap();
    let f = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let body = format!("{:?}", f.body);
    assert!(body.contains("to_bytes"), "expected to_bytes call, got {body}");
}

#[test]
fn array_any_all_untyped_lambda_param_infers_receiver_struct_element() {
    let decl = "struct Decl:\n    name: text\n    sources: [text]\n\n";
    for (fname, expr) in [
        ("probe_any", "decls.any(\\d: d.sources.len() > 0)"),
        ("probe_all", "decls.all(\\d: d.name.len() > 0)"),
        ("probe_placeholder", "decls.any(_.sources.len() > 0)"),
    ] {
        let source = format!("{decl}fn {fname}(decls: [Decl]) -> bool:\n    {expr}\n");
        let module = parse_and_lower(&source).unwrap_or_else(|e| panic!("{fname} must lower: {e}"));
        let f = module.functions.iter().find(|f| f.name == fname).unwrap();
        let HirStmt::Expr(result) = f.body.last().unwrap() else {
            panic!("{fname}: expected tail expr")
        };
        assert_eq!(result.ty, TypeId::BOOL, "{fname}");
        let HirExprKind::MethodCall { args, .. } = &result.kind else {
            panic!("{fname}: expected MethodCall, got {:?}", result.kind)
        };
        let Some(HirType::Function { params, ret }) = module.types.get(args[0].ty) else {
            panic!("{fname}: callback must be a function, got {:?}", module.types.get(args[0].ty))
        };
        let decl_ty = module.types.lookup("Decl").unwrap();
        assert_eq!(params.as_slice(), &[decl_ty], "{fname}: lambda param must infer Decl");
        assert_eq!(*ret, TypeId::BOOL, "{fname}");
    }
}

#[test]
fn dict_index_then_struct_field_resolves_value_type() {
    let source = concat!(
        "struct Decl:\n    name: text\n    sources: [text]\n\n",
        "fn probe(by_name: Dict<text, Decl>, name: text) -> i64:\n",
        "    by_name[name].sources.len()\n",
    );
    let module = parse_and_lower(source).expect("dict index then struct field must lower");
    let f = module.functions.iter().find(|f| f.name == "probe").unwrap();
    let HirStmt::Expr(result) = f.body.last().unwrap() else {
        panic!("expected tail expr")
    };
    assert_eq!(result.ty, TypeId::I64);
}

#[test]
fn empty_lambda_spelling_does_not_widen_captures() {
    for (spelling, expected) in [(r"\:", vec![1]), (r"\():", vec![1]), (r"\ *:", vec![0, 1])] {
        let source = format!("fn probe(unused: i64, used: i64):\n    val callback = {spelling} used\n");
        let module = parse_and_lower(&source).expect("lower lambda capture probe");
        let function = module.functions.iter().find(|f| f.name == "probe").unwrap();
        let Some(HirStmt::Let { value: Some(lambda), .. }) = function.body.first() else {
            panic!("missing closure initializer for {spelling}");
        };
        let HirExprKind::Lambda { captures, .. } = &lambda.kind else {
            panic!("expected lambda for {spelling}");
        };
        assert_eq!(captures, &expected, "{spelling}: used is parameter 1");
    }
}

#[test]
fn unwrapped_optional_dict_index_then_field_resolves_value_type() {
    let source = concat!(
        "struct Row:\n    content_digest: text\n    count: i64\n\n",
        "struct OtherRow:\n    content_digest: i64\n    extra: text\n\n",
        "fn probe_sugar(checkpoint: Dict<text, Row>?, key: text) -> text:\n",
        "    checkpoint![key].content_digest\n\n",
        "fn probe_sugar_count(checkpoint: Dict<text, Row>?, key: text) -> i64:\n",
        "    checkpoint![key].count\n\n",
        "fn probe_option(checkpoint: Option<Dict<text, Row>>, key: text) -> text:\n",
        "    checkpoint![key].content_digest\n\n",
        "fn probe_inferred(checkpoint: Dict<text, Row>?, key: text) -> [text]:\n",
        "    [checkpoint![key].content_digest]\n",
    );
    let module = parse_and_lower(source).expect("unwrapped optional dict index then struct field must lower");
    for (fname, expected_ty) in [
        ("probe_sugar", TypeId::STRING),
        ("probe_sugar_count", TypeId::I64),
        ("probe_option", TypeId::STRING),
    ] {
        let f = module.functions.iter().find(|f| f.name == fname).unwrap();
        let HirStmt::Expr(result) = f.body.last().unwrap() else {
            panic!("{fname}: expected tail expr");
        };
        assert_eq!(result.ty, expected_ty, "{fname}: field type must resolve on Row");
    }
    let f_arr = module.functions.iter().find(|f| f.name == "probe_inferred").unwrap();
    let HirStmt::Expr(arr_expr) = f_arr.body.last().unwrap() else {
        panic!("probe_inferred: expected tail expr");
    };
    let Some(HirType::Array { element, .. }) = module.types.get(arr_expr.ty) else {
        panic!("probe_inferred: expected Array, got {:?}", module.types.get(arr_expr.ty));
    };
    assert_eq!(*element, TypeId::STRING, "probe_inferred: element type must resolve to text");
}
