use super::super::super::types::*;
use super::super::*;
use super::parse_and_lower;

#[test]
fn test_lower_if_statement() {
    let module = parse_and_lower(
        "fn max(a: i64, b: i64) -> i64:\n    if a > b:\n        return a\n    else:\n        return b\n",
    )
    .unwrap();

    let func = &module.functions[0];
    assert!(matches!(func.body[0], HirStmt::If { .. }));
}

#[test]
fn match_arm_local_does_not_shadow_later_function_call() {
    let module = parse_and_lower(
        "fn mean(values: [f64]) -> f64:\n    return values[0]\n\nfn test(values: [f64]) -> f64:\n    match 1:\n        1:\n            val mean = 2.0\n        _:\n            val fallback = 0.0\n    return mean(values)\n",
    )
    .unwrap();

    let func = module.functions.iter().find(|f| f.name == "test").expect("test fn");
    let HirStmt::Return(Some(expr)) = func.body.last().expect("test return") else {
        panic!("expected return after match: {:?}", func.body)
    };
    assert!(
        matches!(
            &expr.kind,
            HirExprKind::Call { func, .. } if matches!(&func.kind, HirExprKind::Global(name) if name == "mean")
        ),
        "match-arm local leaked into later function call: {expr:?}"
    );
}

fn assert_returns_outer_local(source: &str, function_name: &str, local_name: &str) -> HirFunction {
    let module = parse_and_lower(source).unwrap();
    let func = module
        .functions
        .iter()
        .find(|f| f.name == function_name)
        .expect("test function");
    let outer_index = func.params.len()
        + func
            .locals
            .iter()
            .position(|local| local.name == local_name)
            .expect("outer local slot");
    let HirStmt::Return(Some(expr)) = func.body.last().expect("return statement") else {
        panic!("expected final return: {:?}", func.body)
    };
    assert!(
        matches!(expr.kind, HirExprKind::Local(index) if index == outer_index),
        "final reference did not resolve to outer slot {outer_index}: {expr:?}"
    );
    func.clone()
}

#[test]
fn nested_block_restores_outer_binding_but_retains_slots_and_assignments() {
    let func = assert_returns_outer_local(
        "fn probe() -> i64:\n    var value = 1\n    if true:\n        val value = 2\n    if true:\n        value = 3\n    return value\n",
        "probe",
        "value",
    );
    assert_eq!(
        func.locals.iter().filter(|local| local.name == "value").count(),
        2,
        "shadow slot must remain allocated: {:?}",
        func.locals
    );
    let repr = format!("{:?}", func.body);
    assert!(repr.contains("Assign { target: HirExpr { kind: Local(0)"), "{repr}");
}

#[test]
fn if_elif_and_while_pattern_bindings_restore_shadowed_outer_local() {
    assert_returns_outer_local(
        "fn probe(value: i64?) -> i64:\n    val item = 10\n    if val item = value:\n        pass\n    return item\n",
        "probe",
        "item",
    );
    assert_returns_outer_local(
        "fn probe(value: i64?) -> i64:\n    val item = 10\n    if false:\n        pass\n    elif val item = value:\n        pass\n    return item\n",
        "probe",
        "item",
    );
    assert_returns_outer_local(
        "fn probe(value: i64?) -> i64:\n    val item = 10\n    while val item = value:\n        break\n    return item\n",
        "probe",
        "item",
    );
}

#[test]
fn nested_block_lambda_keeps_outer_capture_slot_after_scope_restore() {
    let module = parse_and_lower(
        "fn probe() -> i64:\n    val outer = 7\n    if true:\n        val thunk = \\: outer\n        thunk()\n    return outer\n",
    )
    .unwrap();
    let func = &module.functions[0];
    let repr = format!("{:?}", func.body);
    assert!(repr.contains("captures: [0]"), "lambda lost outer capture slot: {repr}");
    assert!(
        func.locals.iter().any(|local| local.name == "thunk"),
        "block slot was truncated"
    );
    assert!(matches!(
        &func.body.last().unwrap(),
        HirStmt::Return(Some(HirExpr {
            kind: HirExprKind::Local(0),
            ..
        }))
    ));
}

#[test]
fn test_lower_while_loop() {
    let module =
        parse_and_lower("fn count() -> i64:\n    var x: i64 = 0\n    while x < 10:\n        x = x + 1\n    return x\n")
            .unwrap();

    let func = &module.functions[0];
    assert!(matches!(func.body[1], HirStmt::While { .. }));
}

/// `.?` in VALUE position must branch on the presence predicate and yield the
/// payload, never route through generic `expr != nil` equality (which selects
/// native equality for erased optionals).
///
/// The absent arm is a real `Nil` (the canonical non-zero sentinel), so this
/// no longer asserts the whole debug repr is Nil-free — only that there is no
/// `NotEq` nil-comparison. Before the value-position fix the body collapsed to
/// a bare `rt_is_some` bool, so `val u = x.?` bound `true` and a following
/// field access executed `ud2`; see
/// `doc/08_tracking/bug/seed_exists_check_lowers_to_bool_field_access_sigill_2026-07-28.md`.
#[test]
fn test_exists_check_uses_presence_predicate_without_nil_equality() {
    let module = parse_and_lower("fn present(value: i64?) -> i64?:\n    return value.?\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        repr.contains("BuiltinCall") && repr.contains("rt_is_present"),
        "existence check did not use presence predicate: {repr}"
    );
    assert!(
        !repr.contains("NotEq"),
        "existence check retained generic nil equality: {repr}"
    );
    assert!(
        repr.contains("rt_unwrap_or_self"),
        "existence check discarded the payload instead of unwrapping it: {repr}"
    );
    assert!(
        repr.contains("Nil"),
        "existence check did not emit the nil sentinel on the absent arm: {repr}"
    );
}

/// The other half of the value-position fix: `.?` in CONDITION position must
/// stay a boolean presence test. The nil sentinel is the non-zero integer 3,
/// so branching on the value form would make `if nil_opt.?:` truthy — a silent
/// wrong-branch bug, strictly worse than the loud SIGILL it replaces.
#[test]
fn test_exists_check_in_condition_position_stays_bool() {
    let module =
        parse_and_lower("fn present(value: i64?) -> i64:\n    if value.?:\n        return 1\n    return 0\n").unwrap();
    let func = &module.functions[0];

    let HirStmt::If { condition, .. } = &func.body[0] else {
        panic!("expected lowered if statement: {:?}", func.body)
    };
    assert_eq!(
        condition.ty,
        TypeId::BOOL,
        "if-condition `.?` did not stay boolean: {condition:?}"
    );
    assert!(
        matches!(
            &condition.kind,
            HirExprKind::BuiltinCall { name, .. } if name == "rt_is_present"
        ),
        "if-condition `.?` did not lower to the bare presence predicate: {condition:?}"
    );
}

#[test]
fn test_implicit_exists_check_in_bool_method_stays_bool() {
    let module = parse_and_lower(
        "class Presence:\n    values: Dict<String, String>\n\nimpl Presence:\n    fn has(key: String) -> Bool:\n        self.values.get(key).?\n",
    )
    .unwrap();
    let func = module
        .functions
        .iter()
        .find(|function| function.name.ends_with("has"))
        .expect("method was not lowered");
    let repr = format!("{:?}", func.body);
    assert_eq!(func.return_type, TypeId::BOOL);
    assert!(
        repr.contains("rt_is_present") && !repr.contains("Nil"),
        "implicit bool method return retained optional value form: {repr}"
    );
}

#[test]
fn test_lower_simd_loop_metadata() {
    let module = parse_and_lower(
        "fn count() -> i64:\n    @simd\n    for i in 0..4:\n        pass\n    @simd\n    while false:\n        pass\n    @simd\n    loop:\n        break\n    return 0\n",
    )
    .unwrap();

    let func = &module.functions[0];
    assert!(matches!(
        func.body[0],
        HirStmt::For {
            simd_requested: true,
            ..
        }
    ));
    assert!(matches!(
        func.body[1],
        HirStmt::While {
            simd_requested: true,
            ..
        }
    ));
    assert!(matches!(
        func.body[2],
        HirStmt::Loop {
            simd_requested: true,
            ..
        }
    ));
}

/// Regression: multi-statement match arms must keep their leading statements.
/// `lower_match_arm_body` used to discard everything but the trailing
/// expression — `val y = ...` only registered the local without a Let store,
/// so the local stayed uninitialized (stage4 `CompileContext.create` SIGSEGV
/// where a lambda captured the arm-local receiver as nil).
#[test]
fn test_match_arm_leading_statements_are_kept() {
    let module = parse_and_lower(
        "fn pick(mode: i64) -> i64:\n    val r = match mode:\n        case 0:\n            val y = 41\n            y + 1\n        case _:\n            0\n    return r\n",
    )
    .unwrap();

    let func = &module.functions[0];
    let repr = format!("{:?}", func.body[0]);
    assert!(
        repr.contains("Block"),
        "match arm body lost its statement block: {repr}"
    );
    assert!(
        repr.contains("Integer(41)"),
        "match arm `val y = 41` initializer was dropped: {repr}"
    );
}

#[test]
fn test_optional_struct_pattern_binding_preserves_inner_type() {
    let module = parse_and_lower(
        "struct Mapping:\n    allocation_id: u64\n    owner_id: u64\n\nfn lookup() -> Mapping?:\n    nil\n\nfn owner() -> u64:\n    match lookup():\n        Some(mapping):\n            return mapping.owner_id\n        None:\n            return 0\n",
    )
    .unwrap();

    let owner = module
        .functions
        .iter()
        .find(|function| function.name == "owner")
        .unwrap();
    let mapping = owner.locals.iter().find(|local| local.name == "mapping").unwrap();
    assert!(matches!(
        module.types.get(mapping.ty),
        Some(HirType::Struct { name, .. }) if name == "Mapping"
    ));
    let owner_body = format!("{:?}", owner.body);
    assert!(
        owner_body.contains("rt_enum_payload"),
        "Some-binding must extract the materialized Option payload: {owner_body}"
    );
}

#[test]
fn test_result_scalar_pattern_binding_patches_local_slot_type() {
    let module = parse_and_lower(
        "fn load() -> Result<i64, text>:\n    Ok(6)\n\nfn read() -> i64:\n    val result = load()\n    match result:\n        Ok(value):\n            return value\n        Err(_):\n            return 0\n",
    )
    .unwrap();

    let read = module
        .functions
        .iter()
        .find(|function| function.name == "read")
        .unwrap();
    let value = read.locals.iter().find(|local| local.name == "value").unwrap();
    assert_eq!(
        value.ty,
        TypeId::I64,
        "Result<i64> payload local must be raw i64, not an ANY tagged slot"
    );
}

#[test]
fn test_returning_error_arm_does_not_degrade_match_value_type() {
    let module = parse_and_lower(
        "fn load() -> Result<i64, text>:\n    Ok(6)\n\nfn read() -> Result<i64, text>:\n    val result = load()\n    val value = match result:\n        Err(error): return Err(error)\n        Ok(found): found\n    Ok(value)\n",
    )
    .unwrap();
    let read = module
        .functions
        .iter()
        .find(|function| function.name == "read")
        .unwrap();
    let value = read.locals.iter().find(|local| local.name == "value").unwrap();
    assert_eq!(
        value.ty,
        TypeId::I64,
        "diverging Err arm must not force an ANY match join"
    );
}

#[test]
fn test_untyped_empty_array_specializes_on_first_append() {
    let module = parse_and_lower(
        "class Boxed:\n    value: i64\n\nfn run_one() -> i64:\n    var items = []\n    items.append(Boxed(value: 7))\n    for item in items:\n        return item.value\n    return 0\n",
    )
    .unwrap();

    let func = &module.functions[0];
    let HirStmt::Let { local_index, ty, .. } = &func.body[0] else {
        panic!("expected first statement to be the items binding");
    };
    let HirStmt::Expr(HirExpr {
        kind: HirExprKind::MethodCall { receiver, .. },
        ..
    }) = &func.body[1]
    else {
        panic!("expected second statement to be items.append(...)");
    };
    let HirStmt::For {
        pattern_local,
        iterable,
        ..
    } = &func.body[2]
    else {
        panic!("expected third statement to be the items loop");
    };

    assert!(matches!(
        module.types.get(*ty),
        Some(HirType::Array { element, .. }) if *element == TypeId::ANY
    ));
    assert!(matches!(receiver.as_ref().kind, HirExprKind::Local(idx) if idx == *local_index));

    let specialized_local = &func.locals[*local_index];
    assert!(matches!(
        module.types.get(specialized_local.ty),
        Some(HirType::Array { element, .. }) if matches!(module.types.get(*element), Some(HirType::Struct { name, .. }) if name == "Boxed")
    ));
    let loop_local_index = pattern_local.expect("loop local should be recorded");
    let loop_local = &func.locals[loop_local_index];
    assert_eq!(loop_local.name, "item");
    assert!(matches!(
        module.types.get(loop_local.ty),
        Some(HirType::Struct { name, .. }) if name == "Boxed"
    ));
    assert!(matches!(
        module.types.get(iterable.ty),
        Some(HirType::Array { element, .. }) if matches!(module.types.get(*element), Some(HirType::Struct { name, .. }) if name == "Boxed")
    ));
}

/// Collect every sub-expression of `expr` (including `expr` itself) by
/// walking the few container variants these dict for-loop fixtures produce.
fn collect_exprs<'a>(expr: &'a HirExpr, out: &mut Vec<&'a HirExpr>) {
    out.push(expr);
    match &expr.kind {
        HirExprKind::Binary { left, right, .. } => {
            collect_exprs(left, out);
            collect_exprs(right, out);
        }
        HirExprKind::Index { receiver, index } => {
            collect_exprs(receiver, out);
            collect_exprs(index, out);
        }
        HirExprKind::FieldAccess { receiver, .. } => collect_exprs(receiver, out),
        _ => {}
    }
}

/// `for entry in dict` must bind the entry as the (K, V) tuple the runtime
/// produces (rt_for_iterable -> rt_dict_entries -> rt_tuple pairs), not ANY —
/// otherwise `entry[1]` carries no value type and native HIR hard-fails on any
/// field access off it (bug: seed_native_hir_dict_for_loop_entry_any_2026_10_22).
#[test]
fn dict_for_loop_entry_is_typed_key_value_tuple() {
    let module = parse_and_lower(
        "fn probe(scores: Dict<text, i64>) -> i64:\n    var total = 0\n    for entry in scores:\n        total = total + entry[1]\n    return total\n",
    )
    .unwrap();

    let func = &module.functions[0];
    let HirStmt::For {
        pattern_local,
        body,
        ..
    } = func
        .body
        .iter()
        .find(|stmt| matches!(stmt, HirStmt::For { .. }))
        .expect("for loop statement")
    else {
        panic!("expected for loop statement")
    };

    let loop_local_index = pattern_local.expect("loop local should be recorded");
    let loop_local = &func.locals[loop_local_index - func.params.len()];
    assert_eq!(loop_local.name, "entry");
    let entry_ty = module
        .types
        .get(loop_local.ty)
        .unwrap_or_else(|| panic!("loop entry type {:?} not registered", loop_local.ty));
    let HirType::Tuple(elems) = entry_ty else {
        panic!("dict for-loop entry must lower as Tuple(K, V), not {entry_ty:?}");
    };
    assert_eq!(elems, &vec![TypeId::STRING, TypeId::I64]);

    // `entry[1]` must type as the dict value type (i64), not ANY.
    let mut exprs = Vec::new();
    for stmt in body {
        if let HirStmt::Assign { value, .. } = stmt {
            collect_exprs(value, &mut exprs);
        }
    }
    let index_on_entry = exprs
        .iter()
        .find(|expr| {
            matches!(
                &expr.kind,
                HirExprKind::Index { receiver, .. }
                    if matches!(receiver.kind, HirExprKind::Local(idx) if idx == loop_local_index)
            )
        })
        .expect("entry[1] index expression in loop body");
    assert_eq!(
        index_on_entry.ty,
        TypeId::I64,
        "entry[1] must carry the dict value type"
    );
}

/// Tuple destructuring `for (k, v) in dict` inherits the same ANY-entry bug:
/// both pattern bindings must come out as K and V.
#[test]
fn dict_for_loop_tuple_destructure_binds_key_and_value_types() {
    let module = parse_and_lower(
        "fn probe(scores: Dict<text, i64>) -> i64:\n    var total = 0\n    for (k, v) in scores:\n        total = total + v\n    return total\n",
    )
    .unwrap();

    let func = &module.functions[0];
    let HirStmt::For { body, .. } = func
        .body
        .iter()
        .find(|stmt| matches!(stmt, HirStmt::For { .. }))
        .expect("for loop statement")
    else {
        panic!("expected for loop statement")
    };

    let mut binding_tys = Vec::new();
    for stmt in body.iter().take(2) {
        let HirStmt::Let { local_index, ty, .. } = stmt else {
            panic!("expected destructuring let, got {stmt:?}");
        };
        binding_tys.push((
            func.locals[*local_index - func.params.len()].name.clone(),
            *ty,
        ));
    }
    assert_eq!(binding_tys, vec![("k".to_string(), TypeId::STRING), ("v".to_string(), TypeId::I64)]);
}

/// Exact bug scenario: a field access on `entry[1]` over `Dict<text, S>` must
/// lower (native HIR previously hard-failed with "cannot infer field type ...
/// struct 'ANY'"). The field access must carry the field's declared type.
#[test]
fn dict_for_loop_entry_value_field_access_lowers() {
    let module = parse_and_lower(
        "class Alias:\n    owner_id: text\n\nfn probe(aliases: Dict<text, Alias>) -> text:\n    for entry in aliases:\n        val owner = entry[1].owner_id\n        return owner\n    return \"\"\n",
    )
    .unwrap();

    let func = module.functions.iter().find(|f| f.name == "probe").expect("probe fn");
    let HirStmt::For { body, .. } = func
        .body
        .iter()
        .find(|stmt| matches!(stmt, HirStmt::For { .. }))
        .expect("for loop statement")
    else {
        panic!("expected for loop statement")
    };
    let HirStmt::Let { value: Some(value), .. } = &body[0] else {
        panic!("expected destructuring-free let, got {:?}", body[0]);
    };
    let mut exprs = Vec::new();
    collect_exprs(value, &mut exprs);
    // The `entry[1]` receiver of the field access must type as the dict VALUE
    // type (struct Alias), not ANY — with ANY the field access only survives
    // via blind single-candidate resolution and hard-fails in real modules
    // with several same-field structs (safety_checker_places.spl).
    let index_expr = exprs
        .iter()
        .find(|expr| matches!(expr.kind, HirExprKind::Index { .. }))
        .expect("entry[1] index expression");
    assert!(
        matches!(
            module.types.get(index_expr.ty),
            Some(HirType::Struct { name, .. }) if name == "Alias"
        ),
        "entry[1] must carry the dict value struct type, got {:?}",
        module.types.get(index_expr.ty)
    );
}

/// A3 cranelift gap: positional class pattern `case ClassName(a, b, c)` must lower
/// with Bool(true) condition (not rt_enum_check_discriminant) and FieldAccess
/// bindings (not rt_enum_payload) so compiled/JIT mode matches correctly.
///
/// Regression for bug: positional_class_match_wide_destructure_2026-06-11.md
#[test]
fn test_positional_class_pattern_match_lowering() {
    // match statement using positional class pattern
    let source = "class Point:\n    x: i64\n    y: i64\n    z: i64\n\nfn run(p: Point) -> i64:\n    match p:\n        case Point(a, b, c):\n            return a\n        case _:\n            return 0\n";
    let module = parse_and_lower(source).unwrap();

    // Verify the Point type is a struct
    let point_tid = module.types.lookup("Point").expect("Point type not found");
    assert!(
        matches!(module.types.get(point_tid), Some(HirType::Struct { name, .. }) if name == "Point"),
        "Point should be a Struct type"
    );

    let func = &module.functions[0];

    // Find the first HirStmt::If in the body (the match arm).
    // There may be Let stmts before it (e.g. parameter copies).
    // Its condition must be Bool(true) — NOT a BuiltinCall to rt_enum_check_discriminant.
    let match_if = func
        .body
        .iter()
        .find(|s| matches!(s, HirStmt::If { .. }))
        .unwrap_or_else(|| panic!("expected a HirStmt::If in function body; body: {:?}", func.body));

    let HirStmt::If {
        condition, then_block, ..
    } = match_if
    else {
        unreachable!()
    };

    assert!(
        matches!(condition.kind, HirExprKind::Bool(true)),
        "positional class pattern condition must be Bool(true), not a discriminant check; got: {:?}",
        condition.kind
    );

    // The then_block must include FieldAccess bindings for a, b, c at indices 0, 1, 2.
    // FieldAccess maps field_index to byte_offset = i*8, which matches the flat struct layout
    // allocated by rt_alloc in the compiled path (fields at 0, 8, 16, …).
    let repr = format!("{:?}", then_block);
    assert!(
        repr.contains("FieldAccess"),
        "positional class pattern bindings must use FieldAccess; then_block repr: {repr}"
    );
    // Confirm rt_enum_payload is NOT used for the class pattern bindings
    assert!(
        !repr.contains("rt_enum_payload"),
        "positional class pattern must NOT use rt_enum_payload; then_block repr: {repr}"
    );
}

/// Enum variant positional patterns must validate runtime enum identity
/// (regression guard: class-pattern fix must not affect enum matching).
#[test]
fn test_enum_variant_pattern_condition_uses_identity_and_discriminant() {
    let source = "enum Color:\n    Red\n    Green\n    Blue\n\nfn is_red(c: Color) -> i64:\n    match c:\n        case Color.Red:\n            return 1\n        case _:\n            return 0\n";
    let module = parse_and_lower(source).unwrap();

    let func = &module.functions[0];

    // Find the first HirStmt::If whose condition uses rt_enum_check_variant.
    let match_if = func
        .body
        .iter()
        .find(|s| matches!(s, HirStmt::If { .. }))
        .unwrap_or_else(|| panic!("expected a HirStmt::If in function body"));

    let HirStmt::If { condition, .. } = match_if else {
        unreachable!()
    };

    let repr = format!("{:?}", condition.kind);
    assert!(
        repr.contains("rt_enum_check_variant") || repr.contains("rt_is_none") || repr.contains("rt_is_some"),
        "enum variant pattern condition should use rt_enum_check_variant; got: {repr}"
    );
}

#[test]
fn test_any_struct_pattern_emits_rt_struct_check_type() {
    let source = "struct P:\n    x: i64\n\nfn check(p: any) -> i64:\n    match p:\n        case P { x }:\n            return x\n        case _:\n            return -1\n";
    let module = parse_and_lower(source).unwrap();
    let func = &module.functions[0];
    let match_if = func
        .body
        .iter()
        .find(|s| matches!(s, HirStmt::If { .. }))
        .unwrap_or_else(|| panic!("expected a HirStmt::If in function body"));
    let HirStmt::If { condition, .. } = match_if else {
        unreachable!()
    };
    let repr = format!("{:?}", condition.kind);
    assert!(
        repr.contains("rt_struct_check_type"),
        "any-typed struct pattern condition must check runtime struct type; got: {repr}"
    );
}

/// A bare unit variant inside a tuple / array / enum-payload sub-pattern is a
/// variant test (one `rt_enum_check_variant` per such element), not an
/// irrefutable binder; lowercase names and names that are not variants of the
/// slot's enum still bind (no test).
/// Bug: doc/08_tracking/bug/seed_tuple_pattern_bare_fieldless_variant_binds_hir_types_equal_true_2026-11-12.md
#[test]
fn test_bare_unit_variant_in_sub_pattern_is_variant_test() {
    let source = "enum Color:\n    Red\n    Green\n\nenum Mode:\n    Relaxed\n\nenum Wrap:\n    Box(c: Color)\n\n\
fn both_red(a: Color, b: Color) -> i64:\n    match (a, b):\n        case (Red, Red):\n            return 1\n        case _:\n            return 0\n\n\
fn bind_pair(a: Color, b: Color) -> i64:\n    match (a, b):\n        case (x, y):\n            return 1\n\n\
fn other_name(a: Color, b: Color) -> i64:\n    match (a, b):\n        case (Red, Relaxed):\n            return 1\n        case _:\n            return 0\n\n\
fn nested(a: Color, b: Color) -> i64:\n    match ((a, b), a):\n        case ((Red, Green), Red):\n            return 1\n        case _:\n            return 0\n\n\
fn first_of(xs: [Color]) -> i64:\n    match xs:\n        case [Red, _]:\n            return 1\n        case _:\n            return 0\n\n\
fn boxed(w: Wrap) -> i64:\n    match w:\n        case Box(Red):\n            return 1\n        case _:\n            return 0\n";
    let module = parse_and_lower(source).unwrap();
    let checks = |name: &str| -> usize {
        let func = module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("missing fn {name}"));
        format!("{:?}", func.body).matches("rt_enum_check_variant").count()
    };
    assert_eq!(checks("both_red"), 2, "`case (Red, Red)` must test both elements");
    assert_eq!(checks("bind_pair"), 0, "`case (x, y)` binds, it must not test");
    assert_eq!(checks("other_name"), 1, "`Relaxed` is not a Color variant: it binds");
    assert_eq!(checks("nested"), 3, "nested tuple elements are tested by their types");
    assert_eq!(checks("first_of"), 1, "array element of an enum array is tested");
    assert_eq!(checks("boxed"), 2, "outer tag + bare variant in the payload slot");
}

/// Only a UNIT variant name is a variant test in a sub-pattern slot; a bare
/// payload-variant name there (`case (Int, _)` with `Int(bits)`) is a binder
/// the arm body can read. At top level a bare payload-variant name stays the
/// payload-ignoring variant test.
#[test]
fn test_bare_payload_variant_name_binds_in_slot_but_tests_at_top_level() {
    let source = "enum Kind:\n    Int(bits: i64)\n    Str\n\n\
fn slot(a: Kind, b: Kind) -> Kind:\n    match (a, b):\n        case (Int, _):\n            return Int\n\n\
fn slot_unit(a: Kind, b: Kind) -> i64:\n    match (a, b):\n        case (Str, _):\n            return 1\n        case _:\n            return 0\n\n\
fn top(k: Kind) -> i64:\n    match k:\n        case Int:\n            return 1\n        case _:\n            return 0\n";
    let module = parse_and_lower(source).unwrap();
    let body = |name: &str| -> String {
        let func = module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("missing fn {name}"));
        format!("{:?}", func.body)
    };
    let slot = body("slot");
    assert_eq!(
        slot.matches("rt_enum_check_variant").count(),
        0,
        "payload name in a slot binds: {slot}"
    );
    assert!(slot.contains("Let"), "the slot binder must be emitted: {slot}");
    assert_eq!(body("slot_unit").matches("rt_enum_check_variant").count(), 1);
    assert_eq!(body("top").matches("rt_enum_check_variant").count(), 1);
}

/// A bare unit variant in a struct-field sub-pattern (named and positional
/// spellings) is a variant test, like other slots; a lowercase field pattern
/// still binds without a test.
/// Bug: doc/08_tracking/bug/seed_struct_field_slot_bare_unit_variant_neither_tested_nor_bound_2026-11-12.md
#[test]
fn test_bare_unit_variant_in_struct_field_is_variant_test() {
    let source = "enum Color:\n    Red\n    Green\n\nclass Holder:\n    c: Color\n    n: i64\n\n\
fn named(h: Holder) -> i64:\n    match h:\n        case Holder { c: Red, n: n }:\n            return n\n        case _:\n            return 0\n\n\
fn positional(h: Holder) -> i64:\n    match h:\n        case Holder(Red, n):\n            return n\n        case _:\n            return 0\n\n\
fn binder(h: Holder) -> i64:\n    match h:\n        case Holder(c, n):\n            return n\n";
    let module = parse_and_lower(source).unwrap();
    let checks = |name: &str| -> usize {
        let func = module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("missing fn {name}"));
        format!("{:?}", func.body).matches("rt_enum_check_variant").count()
    };
    assert_eq!(checks("named"), 1, "named field `c: Red` must test the variant");
    assert_eq!(checks("positional"), 1, "positional field `Red` must test the variant");
    assert_eq!(checks("binder"), 0, "lowercase field patterns bind, they must not test");
}

#[test]
fn test_multi_field_enum_payload_keeps_array_type() {
    let source = "enum Payload:\n    Item(text, i64, text)\n\nfn third(value: Payload) -> text:\n    match value:\n        case Payload.Item(_, _, result):\n            return result\n        case _:\n            return \"\"\n";
    let module = parse_and_lower(source).unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        repr.contains("rt_enum_payload"),
        "missing enum payload extraction: {repr}"
    );
    assert!(repr.contains("Index"), "missing payload field index: {repr}");

    let array_type_is_present = module
        .types
        .iter()
        .any(|(_, ty)| matches!(ty, HirType::Array { element, size: Some(3) } if *element == TypeId::ANY));
    assert!(
        array_type_is_present,
        "multi-field payload receiver was not typed as [any; 3]"
    );

    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");
    assert!(
        mir_repr.contains("rt_array_get"),
        "payload extraction did not use rt_array_get: {mir_repr}"
    );
    assert!(
        !mir_repr.contains("rt_index_get"),
        "payload extraction retained generic rt_index_get: {mir_repr}"
    );
}

#[test]
fn test_subject_enum_const_variant_beats_unrelated_const_struct() {
    let source = "class Const:\n    value: i64\n\nenum Inst:\n    Const(i64, i64, i64)\n    Other\n\nfn destination(inst: Inst) -> i64:\n    val result = match inst:\n        case Const(dest, _, _):\n            dest\n        case _:\n            -1\n    return result\n";
    let module = parse_and_lower(source).unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(matches!(
        module.types.lookup("Const").and_then(|tid| module.types.get(tid)),
        Some(HirType::Struct { .. })
    ));
    assert!(
        repr.contains("rt_enum_check_variant"),
        "subject-owned Const variant must remain refutable despite unrelated Const struct: {repr}"
    );
    assert!(
        repr.contains("rt_enum_payload"),
        "subject-owned Const variant must extract its payload fields: {repr}"
    );
}

#[test]
fn test_if_let_multi_field_enum_payload_uses_array_get() {
    let source = "enum Payload:\n    Item(text, i64, text)\n\nfn third(value: Payload) -> text:\n    if val Payload.Item(_, _, result) = value:\n        return result\n    return \"\"\n";
    let module = parse_and_lower(source).unwrap();
    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");

    assert!(
        mir_repr.contains("rt_array_get"),
        "if-let payload did not use rt_array_get: {mir_repr}"
    );
    assert!(
        !mir_repr.contains("rt_index_get"),
        "if-let payload retained generic rt_index_get: {mir_repr}"
    );
}

#[test]
fn test_if_let_identifier_binding_copies_subject_value() {
    let source = "class Mutex:\n    handle: any\n\nfn acquire(current: Mutex?):\n    if val active = current:\n        active.handle\n";
    let module = parse_and_lower(source).unwrap();
    let HirStmt::If { then_block, .. } = &module.functions[0].body[1] else {
        panic!("expected lowered if-val statement")
    };
    assert!(matches!(
        &then_block[0],
        HirStmt::Let {
            local_index: 2,
            value: Some(HirExpr {
                kind:
                    HirExprKind::BuiltinCall {
                        name,
                        args,
                    },
                ..
            }),
            ..
        } if name == "rt_unwrap_or_self"
            && matches!(args.as_slice(), [HirExpr { kind: HirExprKind::Local(1), .. }])
    ));
}

#[test]
fn test_standalone_match_subject_enum_const_variant_beats_unrelated_const_struct() {
    let source = "class Const:\n    value: i64\n\nenum Inst:\n    Const(i64, i64, i64)\n    Other\n\nfn destination(inst: Inst) -> i64:\n    match inst:\n        case Const(dest, _, _):\n            return dest\n        case _:\n            return -1\n";
    let module = parse_and_lower(source).unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(matches!(
        module.types.lookup("Const").and_then(|tid| module.types.get(tid)),
        Some(HirType::Struct { .. })
    ));
    assert!(
        repr.contains("rt_enum_check_variant"),
        "standalone match must discriminate its subject-owned Const variant: {repr}"
    );
    assert!(
        repr.contains("rt_enum_payload"),
        "standalone match must extract its subject-owned Const payload: {repr}"
    );
}

#[test]
fn test_regular_if_patterned_elif_binds_local() {
    let source = "fn unwrap_after_regular(value: i64?) -> i64:\n    if false:\n        return 0\n    elif val unwrapped = value:\n        return unwrapped\n    return -1\n";
    let module = parse_and_lower(source).unwrap();
    let function = module
        .functions
        .iter()
        .find(|f| f.name == "unwrap_after_regular")
        .unwrap();
    let hir_repr = format!("{:?}", function.body);

    assert!(
        function.locals.iter().any(|local| local.name == "unwrapped"),
        "{hir_repr}"
    );
    assert!(!hir_repr.contains("Global(\"unwrapped\")"), "{hir_repr}");

    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");
    assert!(!mir_repr.contains("global_name: \"unwrapped\""), "{mir_repr}");
}

#[test]
fn test_implicit_self_inside_if_let_cast_binds_local() {
    let source = "class Buffer:\n    inner: i64\n\n    fn read_cast() -> i64:\n        if val value = self.inner as i64:\n            return value\n        return 0\n";
    let module = parse_and_lower(source).unwrap();
    let function = module.functions.iter().find(|f| f.name.ends_with("read_cast")).unwrap();
    let hir_repr = format!("{:?}", function.body);

    assert!(function.params.iter().any(|param| param.name == "self"), "{hir_repr}");
    assert!(!hir_repr.contains("Global(\"self\")"), "{hir_repr}");

    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");
    assert!(!mir_repr.contains("global_name: \"self\""), "{mir_repr}");
}

#[test]
fn test_expression_match_bare_enum_variants_check_discriminants() {
    let source = "enum BorrowKind:\n    Shared\n    Mutable\n\nfn render(kind: BorrowKind) -> text:\n    val rendered = match kind:\n        case Shared: \"shared\"\n        case Mutable: \"mutable\"\n    return rendered\n";
    let module = parse_and_lower(source).unwrap();
    let function = module.functions.iter().find(|f| f.name.ends_with("render")).unwrap();
    let hir_repr = format!("{:?}", function.body);

    assert_eq!(hir_repr.matches("rt_enum_check_variant").count(), 2, "{hir_repr}");
    assert!(!hir_repr.contains("Global(\"Shared\")"), "{hir_repr}");
    assert!(!hir_repr.contains("Global(\"Mutable\")"), "{hir_repr}");
    assert!(!function
        .locals
        .iter()
        .any(|local| local.name == "Shared" || local.name == "Mutable"));

    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");
    assert!(!mir_repr.contains("global_name: \"Shared\""), "{mir_repr}");
    assert!(!mir_repr.contains("global_name: \"Mutable\""), "{mir_repr}");
}

#[test]
fn test_scalar_and_vec16i_same_tag_route_by_enum_identity() {
    let source = "enum HirTypeKind:\n    Vec16i\n\nenum MirTypeKind:\n    Vec16i\n\nfn hir_route(kind: HirTypeKind) -> i64:\n    match kind:\n        case HirTypeKind.Vec16i:\n            return 1\n        case _:\n            return 0\n\nfn mir_route(kind: MirTypeKind) -> i64:\n    match kind:\n        case MirTypeKind.Vec16i:\n            return 2\n        case _:\n            return 0\n";
    let module = parse_and_lower(source).unwrap();
    let repr = format!("{:?}", module.functions);
    let hir_id = crate::codegen::shared::enum_runtime_type_id("HirTypeKind");
    let mir_id = crate::codegen::shared::enum_runtime_type_id("MirTypeKind");

    assert_ne!(hir_id, mir_id);
    assert_eq!(repr.matches("rt_enum_check_variant").count(), 2, "{repr}");
    assert!(repr.contains(&format!("Integer({hir_id})")), "{repr}");
    assert!(repr.contains(&format!("Integer({mir_id})")), "{repr}");

    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");
    assert_eq!(mir_repr.matches("rt_enum_check_variant").count(), 2, "{mir_repr}");
}

#[test]
fn test_imported_same_named_unit_variants_follow_typed_subject() {
    let source = "fn render(kind: BorrowKind) -> text:\n    val rendered = match kind:\n        case Shared: \"shared\"\n        case _: \"other\"\n    match kind:\n        case Shared:\n            return rendered\n        case _:\n            return \"other\"\n";
    let mut parser = simple_parser::Parser::new(source);
    let parsed = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    let placeholder = lowerer.module.types.register_named(
        "BorrowKind".to_string(),
        HirType::Enum {
            name: "BorrowKind".to_string(),
            variants: vec![],
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: std::collections::HashMap::new(),
        },
    );
    lowerer.globals.insert("BorrowKind".to_string(), placeholder);
    lowerer.set_global_enum_defs(std::sync::Arc::new(std::collections::HashMap::from([
        ("BorrowKind".to_string(), vec![("Shared".to_string(), None)]),
        (
            "MemorySpace".to_string(),
            vec![("Shared".to_string(), None), ("WorkgroupOnly".to_string(), None)],
        ),
    ])));
    lowerer.register_global_enums();

    assert!(!lowerer.subject_enum_has_variant(placeholder, "WorkgroupOnly"));
    let authoritative = lowerer.module.types.register(HirType::Enum {
        name: "BorrowKind".to_string(),
        variants: vec![("Mutable".to_string(), None)],
        generic_params: vec![],
        is_generic_template: false,
        type_bindings: std::collections::HashMap::new(),
    });
    assert!(!lowerer.subject_enum_has_variant(authoritative, "Shared"));

    let module = lowerer.lower_module(&parsed).expect("HIR lowering should succeed");
    let function = module.functions.iter().find(|f| f.name.ends_with("render")).unwrap();
    let hir_repr = format!("{:?}", function.body);
    assert_eq!(hir_repr.matches("rt_enum_check_variant").count(), 2, "{hir_repr}");
    assert!(!hir_repr.contains("Global(\"Shared\")"), "{hir_repr}");
    assert!(
        !function.locals.iter().any(|local| local.name == "Shared"),
        "{hir_repr}"
    );

    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");
    assert!(!mir_repr.contains("global_name: \"Shared\""), "{mir_repr}");
}

#[test]
fn test_expression_match_identifier_binding_is_initialized() {
    let source = "enum BorrowKind:\n    Shared\n    Mutable\n\nfn identity(kind: BorrowKind) -> BorrowKind:\n    val copied = match kind:\n        case bound: bound\n    return copied\n";
    let module = parse_and_lower(source).unwrap();
    let function = module.functions.iter().find(|f| f.name.ends_with("identity")).unwrap();
    let hir_repr = format!("{:?}", function.body);

    assert!(function.locals.iter().any(|local| local.name == "bound"), "{hir_repr}");
    assert!(!hir_repr.contains("Global(\"bound\")"), "{hir_repr}");

    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");
    assert!(!mir_repr.contains("global_name: \"bound\""), "{mir_repr}");
}

#[test]
fn test_expression_match_guard_initializes_and_restores_shadowed_binding() {
    let source = "enum BorrowKind:\n    Shared\n    Mutable\n\nfn guarded(kind: BorrowKind) -> BorrowKind:\n    val bound = kind\n    val copied = match kind:\n        case bound if bound == kind: bound\n    return bound\n";
    let module = parse_and_lower(source).unwrap();
    let function = module.functions.iter().find(|f| f.name.ends_with("guarded")).unwrap();
    let hir_repr = format!("{:?}", function.body);

    assert_eq!(
        function.locals.iter().filter(|local| local.name == "bound").count(),
        2,
        "{hir_repr}"
    );
    assert!(!hir_repr.contains("Global(\"bound\")"), "{hir_repr}");
    assert!(
        hir_repr.contains("then_branch: HirExpr { kind: Block([Let"),
        "{hir_repr}"
    );

    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");
    assert!(!mir_repr.contains("global_name: \"bound\""), "{mir_repr}");
}

#[test]
fn test_expression_match_mutable_binding_preserves_mutability() {
    let source = "enum BorrowKind:\n    Shared\n    Mutable\n\nfn identity(kind: BorrowKind) -> BorrowKind:\n    val copied = match kind:\n        case mut bound: bound\n    return copied\n";
    let module = parse_and_lower(source).unwrap();
    let function = module.functions.iter().find(|f| f.name.ends_with("identity")).unwrap();

    assert!(function
        .locals
        .iter()
        .any(|local| local.name == "bound" && local.mutability == simple_parser::ast::Mutability::Mutable));
}

/// S70 root cause (native-smoke-matrix `option_nil_check`): `if val v = x.?:`
/// parses `x.?` as `Expr::ExistsCheck` (a standalone presence-check operator
/// that normally yields bool). Combined with a `val` binding, the intent is
/// the same as the bare `if val v = x:` idiom -- bind `v` to the unwrapped
/// Option value, not to the ExistsCheck's bool result. Before the fix, the
/// subject was `lower_expr(ExistsCheck(x))` (a bool), so `v` bound to `1`
/// (true) instead of x's real value -- `return v` returned 1 instead of 7.
#[test]
fn test_if_val_exists_check_binds_unwrapped_option_value() {
    let source = "fn present(x: i64?) -> i64:\n    if val v = x.?:\n        return v\n    return 0\n";
    let module = parse_and_lower(source).unwrap();
    let func = &module.functions[0];

    let HirStmt::Let {
        local_index: subject_idx,
        ty: subject_ty,
        ..
    } = &func.body[0]
    else {
        panic!("expected subject store as first statement: {:?}", func.body)
    };
    assert_ne!(
        *subject_ty,
        TypeId::BOOL,
        "if-val subject kept the ExistsCheck's bool type instead of unwrapping to the Option's own type: {:?}",
        func.body
    );

    let HirStmt::If { then_block, .. } = &func.body[1] else {
        panic!("expected lowered if-val statement: {:?}", func.body)
    };
    let binds_v_to_unwrapped_subject = then_block.iter().any(|stmt| {
        matches!(
            stmt,
            HirStmt::Let {
                value: Some(HirExpr {
                    kind: HirExprKind::BuiltinCall { name, args },
                    ..
                }),
                ..
            } if name == "rt_unwrap_or_self"
                && matches!(args.as_slice(), [HirExpr { kind: HirExprKind::Local(idx), .. }] if idx == subject_idx)
        )
    });
    assert!(
        binds_v_to_unwrapped_subject,
        "`v` binding did not unwrap the optional subject (local {subject_idx}): {then_block:?}"
    );
}

/// S70 root cause (native-smoke-matrix `match_value_position_return`): a
/// match-as-EXPRESSION arm body that is `return <expr>` must lower to a real
/// `HirStmt::Return` (a genuine function-level early return), not be
/// flattened into the arm's plain value. Before the fix,
/// `lower_match_arm_body`'s single-statement Return case discarded the
/// `return` and just used `lower_expr(expr)` as the arm's value, so
/// `val r = match n: case 2: return 7 ...` silently fell through to `return
/// r + 1` instead of actually returning 7 (observed rc=8 instead of 7).
#[test]
fn test_value_position_match_arm_return_actually_returns() {
    let source = "fn pick(n: i64) -> i64:\n    val r = match n:\n        case 1:\n            return 5\n        case 2:\n            return 7\n        case _:\n            return 99\n    return r + 1\n";
    let module = parse_and_lower(source).unwrap();
    let func = &module.functions[0];
    let hir_repr = format!("{:?}", func.body);

    assert!(
        hir_repr.contains("Return(Some(HirExpr { kind: Integer(7)"),
        "match arm `return 7` was not lowered as a real HirStmt::Return: {hir_repr}"
    );

    // Confirm MIR lowering accepts this shape and actually emits a Return
    // terminator for the arm (not just a value store that falls through to
    // the enclosing `return r + 1`).
    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");
    assert!(
        mir_repr.contains("Return(Some("),
        "match-arm return did not reach MIR as a Return terminator: {mir_repr}"
    );
}

#[test]
fn test_unwrap_or_return_lowers_to_native_branch_and_real_return() {
    let source = "fn fallback_code() -> i64:\n    return -1\n\nfn choose(value: i64?) -> i64:\n    val unwrapped = value ?? return fallback_code()\n    return unwrapped\n";
    let module = parse_and_lower(source).unwrap();
    let function = module.functions.iter().find(|f| f.name == "choose").unwrap();
    let hir_repr = format!("{:?}", function.body);

    assert!(hir_repr.contains("LetIn"), "subject was not bound once: {hir_repr}");
    assert!(
        hir_repr.contains("rt_is_none"),
        "optional absence was not tested: {hir_repr}"
    );
    assert!(
        hir_repr.contains("rt_unwrap_or_value"),
        "present optional was not unwrapped: {hir_repr}"
    );
    assert!(
        hir_repr.contains("Return(Some") && hir_repr.contains("fallback_code"),
        "fallback was not preserved as a real early return: {hir_repr}"
    );

    let mir = crate::mir::lower_to_mir(&module).expect("MIR lowering should succeed");
    let mir_repr = format!("{mir:?}");
    assert!(
        mir_repr.contains("rt_is_none"),
        "absence check did not reach MIR: {mir_repr}"
    );
    assert!(
        mir_repr.contains("Return(Some(") && mir_repr.contains("fallback_code"),
        "fallback return did not reach MIR: {mir_repr}"
    );
}

#[test]
fn test_unwrap_or_return_fallback_registers_implicit_self() {
    let source = "class Picker:\n    fallback: i64\n\n    fn choose(value: i64?) -> i64:\n        val unwrapped = value ?? return self.fallback\n        return unwrapped\n";
    let module = parse_and_lower(source).unwrap();
    let function = module.functions.iter().find(|f| f.name.ends_with("choose")).unwrap();
    let hir_repr = format!("{:?}", function.body);

    assert!(function.params.iter().any(|param| param.name == "self"), "{hir_repr}");
    assert!(!hir_repr.contains("Global(\"self\")"), "{hir_repr}");
}

/// A `-> bool` body's tail is not always a single trailing `HirStmt::Expr`.
/// `match` lowers to a chain of `HirStmt::If`, so the `.?` ends up as the last
/// statement of a nested `then_block`. Coercing only the outermost statement
/// left that form returning the non-zero nil sentinel: measured on a pristine
/// seed built from `origin/main`, `match c: case 1: v.?` in a `-> bool`
/// function returned `true` for a nil `v`, while a plain-`bool` arm in the same
/// position correctly returned `false` — so the nested implicit return is a
/// real, working feature and this was a genuine wrong-branch bug. Four owned
/// sites use exactly this shape, all inside `src/compiler/`.
#[test]
fn test_exists_check_in_nested_match_tail_of_bool_fn_stays_bool() {
    let module =
        parse_and_lower("fn f(v: i64?, c: i64) -> bool:\n    match c:\n        case 1:\n            v.?\n        case _:\n            false\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        !repr.contains("rt_unwrap_or_self"),
        "`.?` in a nested match arm of a `-> bool` fn kept the T? value form, \
         so the caller branches on the non-zero nil sentinel: {repr}"
    );
    assert!(
        repr.contains("rt_is_present"),
        "`.?` in a nested match arm lost its presence predicate: {repr}"
    );
}

/// The same tail walk must reach an `if`/`else` arm.
#[test]
fn test_exists_check_in_nested_if_tail_of_bool_fn_stays_bool() {
    let module =
        parse_and_lower("fn f(v: i64?, c: bool) -> bool:\n    if c:\n        v.?\n    else:\n        false\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        !repr.contains("rt_unwrap_or_self"),
        "`.?` in a nested if arm of a `-> bool` fn kept the T? value form: {repr}"
    );
}

/// Guard for the other direction: the tail walk must NOT fire when the declared
/// return type is not `bool`. `fn f() -> T?: <if>` still yields `T?` per spec.
#[test]
fn test_exists_check_in_nested_tail_of_non_bool_fn_keeps_value_form() {
    let module =
        parse_and_lower("fn f(v: i64?, c: bool) -> i64?:\n    if c:\n        v.?\n    else:\n        nil\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        repr.contains("rt_unwrap_or_self"),
        "`.?` in a non-bool function was wrongly collapsed to a bool: {repr}"
    );
}

/// Loop bodies are deliberately excluded from the tail walk: the last
/// expression of a `while` body is not the function's return value, so a `.?`
/// there must keep the value lowering.
#[test]
fn test_exists_check_in_while_body_tail_is_not_coerced() {
    let module =
        parse_and_lower("fn f(v: i64?, c: bool) -> bool:\n    while c:\n        v.?\n    return false\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        repr.contains("rt_unwrap_or_self"),
        "a `.?` in a while body was treated as the function's return value: {repr}"
    );
}

/// `??` on a statically non-nullable scalar must lower to the left operand with
/// NO runtime nil check.
///
/// The runtime nil sentinel IS the raw integer 3 (`TAG_SPECIAL = 0b011`, empty
/// payload), so an `expr != nil` test emitted against a raw `i64` cannot tell a
/// genuine 3 from absence: `xs[3] ?? -1` yielded `-1`, and `val n = 3; n ?? 777`
/// yielded `777`. Only the value 3 collides (swept -5..27); the fix is
/// type-directed rather than a literal-3 special case, so every other raw scalar
/// producer is covered too.
///
/// See doc/08_tracking/bug/coalesce_raw_i64_sentinel_collision_2026-08-02.md.
#[test]
fn test_coalesce_on_raw_scalar_emits_no_nil_check() {
    let module = parse_and_lower("fn f(n: i64) -> i64:\n    return n ?? -1\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        !repr.contains("NotEq"),
        "`??` on a raw i64 emitted a nil comparison; the sentinel IS 3 so a real 3 \
         becomes the default: {repr}"
    );
    assert!(
        !repr.contains("rt_unwrap_or_self"),
        "`??` on a raw i64 must be the identity, not an unwrap: {repr}"
    );
}

/// The counter-direction guard: an accessor the method result-type table types
/// as bare `T` while it is *genuinely* optional (`first`/`last`/`get`/`min`/
/// `max`/`pop`/`remove`/`at`) must KEEP the runtime nil check.
///
/// Keying the shortcut on the scalar `TypeId` alone regressed `[].first() ?? -1`
/// and `{}.get(k) ?? -1` from `-1` to `3` — the raw sentinel leaking out as an
/// integer, strictly worse than the bug being fixed.
#[test]
fn test_coalesce_on_optional_accessor_keeps_nil_check() {
    let module = parse_and_lower("fn f(xs: [i64]) -> i64:\n    return xs.first() ?? -1\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        repr.contains("rt_unwrap_or_self"),
        "`first()` is genuinely optional despite typing as bare `T`; dropping its \
         nil check leaks the raw sentinel 3: {repr}"
    );
}

/// `??` on a declared optional (`T?`, a `HirType::Pointer` TypeId) is never
/// eligible for the shortcut, whatever the inner scalar is.
#[test]
fn test_coalesce_on_declared_optional_keeps_nil_check() {
    let module = parse_and_lower("fn f(v: i64?) -> i64:\n    return v ?? -1\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        repr.contains("rt_unwrap_or_self"),
        "`??` on a declared `i64?` must keep the presence check: {repr}"
    );
}

/// `Some(x)` boxes a real Option enum (`lower_builtin_call("Some", ..)`), but a
/// `T?` STATIC type made `lower_try`'s flat-nullable branch assume the runtime
/// word was already bare and return it unchanged — so `b!` handed the Option
/// WRAPPER to the next consumer: `b!.len()` answered -1 and `"[" + b! + "]"`
/// answered "". Silent wrong answers under JIT/native only; the tree-walk
/// interpreter (`interpreter/expr.rs`, `try_unwrap_option_or_result`) was
/// always correct, which is why no `.spl` spec caught it. `rt_unwrap_or_self`
/// is the identity on a bare word and on every non-Option enum, and yields the
/// payload only for the reserved OPTION_ENUM_ID.
#[test]
fn test_force_unwrap_of_flat_nullable_normalizes_a_boxed_some() {
    for source in [
        "fn probe(v: text?) -> i64:\n    v!.len()\n",
        "fn probe(v: i64?) -> i64:\n    v!\n",
        // Struct/class pointee: the same hazard one layer up — `tooling_paths.spl`
        // memoizes `_tooling_roots = Some(roots)` as a `StorageRoots?` and then
        // hands out `Ok(_tooling_roots!)`, so the cached read returned the Option
        // wrapper typed as the struct.
        "class Roots:\n    n: i64\n\nfn probe(v: Roots?) -> i64:\n    v!.n\n",
    ] {
        let module = parse_and_lower(source).unwrap();
        let repr = format!("{:?}", module.functions[0].body);
        assert!(
            repr.contains("rt_unwrap_or_self"),
            "force unwrap of a flat nullable must normalize a boxed Some: {repr}"
        );
    }
}

#[test]
fn test_try_on_optional_branches_and_propagates_none() {
    let module = parse_and_lower(
        "fn inner(bad: bool) -> text?:\n    if bad:\n        return None\n    return Some(\"v\")\n\nfn outer(bad: bool) -> text?:\n    val value = inner(bad)?\n    return Some(value)\n",
    )
    .unwrap();
    let outer = module.functions.iter().find(|f| f.name == "outer").unwrap();
    let repr = format!("{:?}", outer.body);

    assert!(
        repr.contains("rt_is_none"),
        "Option `?` omitted its absence test: {repr}"
    );
    assert!(
        repr.contains("Return(Some"),
        "Option `?` omitted its early return: {repr}"
    );
    assert!(
        repr.contains("rt_unwrap_or_self"),
        "Option `?` omitted Some/flat payload normalization: {repr}"
    );
}

#[test]
fn test_force_unwrap_on_optional_does_not_gain_try_early_return() {
    let module = parse_and_lower("fn outer(value: text?) -> text:\n    return value!\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        repr.contains("rt_unwrap_or_self"),
        "force unwrap lost payload normalization: {repr}"
    );
    // An absent value is a runtime error (`rt_panic`), never the `?` early
    // return: the only `Return` is the statement's own.
    assert!(
        repr.contains("rt_is_none") && repr.contains("force unwrap failed"),
        "force unwrap of an absent value must stop with a runtime error: {repr}"
    );
    assert_eq!(
        repr.matches("Return(").count(),
        1,
        "force unwrap incorrectly gained `?` propagation: {repr}"
    );
}

/// Package C, class 5: `if c: make() else: nil` must report the sibling's
/// real type, not `Nil`, even though `lower_if`'s base rule takes the
/// then-branch's type. Regression for the join always taking `then_hir.ty`
/// unconditionally.
#[test]
fn test_if_value_with_nil_else_arm_joins_to_then_type() {
    let module = parse_and_lower(
        "class Widget:\n    id: i64\n\nfn make() -> Widget:\n    Widget(id: 1)\n\nfn pick(c: bool) -> Widget?:\n    val x = if c: make() else: nil\n    return x\n",
    )
    .unwrap();
    let pick = module.functions.iter().find(|f| f.name == "pick").unwrap();
    let x = pick.locals.iter().find(|local| local.name == "x").unwrap();
    assert!(
        matches!(module.types.get(x.ty), Some(HirType::Struct { name, .. }) if name == "Widget"),
        "`if`-value with a `nil` else-arm degraded to a non-Widget type: {:?}",
        module.types.get(x.ty)
    );
}

/// The mirror direction: `if c: nil else: make()` must also join to the
/// non-bottom (else) arm's type, not `Nil`.
#[test]
fn test_if_value_with_nil_then_arm_joins_to_else_type() {
    let module = parse_and_lower(
        "class Widget:\n    id: i64\n\nfn make() -> Widget:\n    Widget(id: 1)\n\nfn pick(c: bool) -> Widget?:\n    val x = if c: nil else: make()\n    return x\n",
    )
    .unwrap();
    let pick = module.functions.iter().find(|f| f.name == "pick").unwrap();
    let x = pick.locals.iter().find(|local| local.name == "x").unwrap();
    assert!(
        matches!(module.types.get(x.ty), Some(HirType::Struct { name, .. }) if name == "Widget"),
        "`if`-value with a `nil` then-arm degraded to a non-Widget type: {:?}",
        module.types.get(x.ty)
    );
}

/// Package C, class 5 (match): a `panic(...)` arm lowers to `rt_panic` typed
/// `TypeId::NIL`, and must not degrade the match's value type the same way a
/// `return`-only arm was already fixed to not degrade it.
#[test]
fn test_panic_arm_does_not_degrade_match_value_type() {
    let module = parse_and_lower(
        "fn load() -> Result<i64, text>:\n    Ok(6)\n\nfn read() -> i64:\n    val result = load()\n    val value = match result:\n        Err(error): panic(error)\n        Ok(found): found\n    return value\n",
    )
    .unwrap();
    let read = module.functions.iter().find(|f| f.name == "read").unwrap();
    let value = read.locals.iter().find(|local| local.name == "value").unwrap();
    assert_eq!(
        value.ty,
        TypeId::I64,
        "a panic arm must not force an ANY/Nil match join"
    );
}

/// Package C, class 2: `f(x!)` where `x`'s static type is ANY (a leaked/
/// unresolved annotation, not a declared Result/Option) must dynamically
/// unwrap via `rt_unwrap_or_self`, never take the propagate-style
/// `rt_enum_check_variant` + early-`Return` + `rt_enum_payload` path, since a
/// non-enum ANY value would then silently unwrap to `nil` through
/// `rt_enum_payload`.
#[test]
fn test_bare_force_unwrap_on_any_subject_uses_dynamic_unwrap_not_early_return() {
    let module = parse_and_lower("fn f(x: any) -> any:\n    return x!\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    assert!(
        repr.contains("rt_unwrap_or_self"),
        "bare `!` on an ANY subject must use the dynamic tag-aware unwrap: {repr}"
    );
    assert!(
        !repr.contains("rt_enum_check_variant"),
        "bare `!` on an ANY subject must not take the propagate-style Err check: {repr}"
    );
    assert!(
        !repr.contains("rt_enum_payload"),
        "bare `!` on an ANY subject must not call rt_enum_payload (nils on non-enum): {repr}"
    );
}

/// `?` (propagate_absence = true) on the same kind of untyped/ANY subject
/// must keep its existing propagate behavior — this fix is scoped to bare
/// `!` only.
#[test]
fn test_try_operator_on_any_subject_keeps_propagate_behavior() {
    let module = parse_and_lower("fn f(x: any) -> any:\n    return x?\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);

    // The Err-variant test is part of `rt_try_is_absent` (exactly
    // `rt_is_none || rt_enum_check_variant(.., Err)`), one call per `?`.
    assert!(
        repr.contains("rt_try_is_absent"),
        "`?` on an ANY subject must keep testing for the Err-tagged variant: {repr}"
    );
    assert!(
        repr.contains("Return(Some"),
        "`?` on an ANY subject must keep its early-return propagation: {repr}"
    );
}

/// Find the params of the first `HirExprKind::Lambda` reachable from a
/// function body (`function.locals` carries a lambda's params, but by index
/// only — the params must be read off the `Lambda` node itself). Only
/// covers the node shapes these tests' fixtures actually produce
/// (`val f = <lambda-or-call>`, `<receiver>.method(<lambda>)`,
/// `return <expr>`).
fn find_lambda_params(body: &[HirStmt]) -> Vec<(String, TypeId)> {
    fn walk_expr(expr: &HirExpr) -> Option<Vec<(String, TypeId)>> {
        match &expr.kind {
            HirExprKind::Lambda { params, .. } => Some(params.clone()),
            HirExprKind::Call { func, args } => walk_expr(func).or_else(|| args.iter().find_map(walk_expr)),
            HirExprKind::MethodCall { receiver, args, .. } => {
                walk_expr(receiver).or_else(|| args.iter().find_map(walk_expr))
            }
            HirExprKind::Block(stmts) => stmts.iter().find_map(walk_stmt),
            _ => None,
        }
    }
    fn walk_stmt(stmt: &HirStmt) -> Option<Vec<(String, TypeId)>> {
        match stmt {
            HirStmt::Let { value: Some(v), .. } => walk_expr(v),
            HirStmt::Expr(e) => walk_expr(e),
            HirStmt::Return(Some(e)) => walk_expr(e),
            _ => None,
        }
    }
    body.iter().find_map(walk_stmt).expect("no Lambda found in function body")
}

/// Package C, class 3: `list.filter(_.flag)` — the placeholder lambda's
/// generated `__p0` param must default to ANY (not I64) when no expected
/// callee param type is available, so a non-numeric receiver field access
/// routes dynamically instead of being wrongly "proven scalar".
#[test]
fn test_placeholder_lambda_param_defaults_to_any_without_expected_type() {
    let module = parse_and_lower("fn double(x: any) -> any:\n    val f = _ * 2\n    f(x)\n").unwrap();
    let function = module.functions.iter().find(|f| f.name == "double").unwrap();
    let params = find_lambda_params(&function.body);
    assert_eq!(
        params,
        vec![("__p0".to_string(), TypeId::ANY)],
        "an untyped placeholder-lambda param must default to ANY, not I64: {params:?}"
    );
}

/// A NAMED unannotated lambda param with no expected type is an erased
/// `ANY` as well. It used to keep an I64 default, which made the lambda
/// decode every argument as an integer: `val u = \x: x` handed a text, a
/// float or a struct answered a garbage integer under the JIT with no
/// fallback (`["a", "b"].map(u)`), and no call through a declared
/// `fn(T) -> T` / `fn(any) -> any` boundary could be compiled. Integer
/// behaviour is unchanged (operator sweep in
/// doc/08_tracking/bug/seed_jit_any_operand_lowering_gaps_block_lambda_any_default_2026-11-12.md).
#[test]
fn test_named_unannotated_lambda_param_defaults_to_any() {
    // With no expected type and no concrete same-function call/write (todo
    // 1121 infers `val f = \x: x * 2; f(3)` as `fn(i64) -> i64`), the param
    // still defaults to ANY.
    let module = parse_and_lower("fn apply() -> i64:\n    val f = \\x: x * 2\n    print(f)\n    0\n").unwrap();
    let function = module.functions.iter().find(|f| f.name == "apply").unwrap();
    let params = find_lambda_params(&function.body);
    assert_eq!(
        params,
        vec![("x".to_string(), TypeId::ANY)],
        "a named unannotated lambda param must default to ANY: {params:?}"
    );
}

/// When an expected callee param type IS available at the call site (e.g.
/// `.map`), a placeholder param must use it, not ANY — no behavior change
/// for the existing contextual-typing call sites.
#[test]
fn test_placeholder_lambda_param_uses_expected_type_when_available() {
    let module = parse_and_lower(
        "class Boxed:\n    value: i64\n\nfn run(items: [Boxed]) -> [i64]:\n    return items.map(_.value)\n",
    )
    .unwrap();
    let function = module.functions.iter().find(|f| f.name == "run").unwrap();
    let params = find_lambda_params(&function.body);
    assert_ne!(
        params.first().map(|(_, ty)| *ty),
        Some(TypeId::ANY),
        "a placeholder param with an available expected element type must not fall back to ANY: {params:?}"
    );
}

/// `case nil:` on an optional text subject must test absence (rt_is_none),
/// never text equality: rt_string_eq(nil, nil) is 0, so the arm never
/// matched, the match fell through with a nil value, and stage2_next
/// crashed dereferencing it in native_build_cache_scope_key (2026-11-02).
#[test]
fn test_nil_literal_pattern_on_optional_text_uses_is_none() {
    let source = "fn pick(cpu: text?) -> text:\n    val v = match cpu:\n        case Some(c): c\n        case nil: \"native\"\n    return v\n";
    let module = parse_and_lower(source).unwrap();
    let func = module.functions.iter().find(|f| f.name == "pick").unwrap();
    let repr = format!("{:?}", func.body);
    assert!(
        !repr.contains("rt_string_eq"),
        "`case nil:` must not lower to text equality: {repr}"
    );
    assert!(
        repr.contains("rt_is_none"),
        "`case nil:` must lower to rt_is_none: {repr}"
    );
}

/// A value-position match with no matching arm and no wildcard must fail
/// closed at runtime (like the interpreter), not yield Nil: JIT/native code
/// printed garbage for `val r = match n: case 1: 10` with n == 4
/// (seed_value_match_no_arm_yields_nil_2026-11-02).
#[test]
fn test_value_match_without_wildcard_fails_closed() {
    let source = "fn pick(n: i64) -> i64:\n    val r = match n:\n        case 1: 10\n    return r\n";
    let module = parse_and_lower(source).unwrap();
    let func = module.functions.iter().find(|f| f.name == "pick").unwrap();
    let repr = format!("{:?}", func.body);
    assert!(
        repr.contains("rt_panic") && repr.contains("match expression exhausted"),
        "exhausted match must lower to rt_panic, not Nil: {repr}"
    );
}

/// A match with a wildcard arm never reaches the exhaustion path.
#[test]
fn test_value_match_with_wildcard_has_no_exhaustion_panic() {
    let source = "fn pick(n: i64) -> i64:\n    val r = match n:\n        case 1: 10\n        case _: 0\n    return r\n";
    let module = parse_and_lower(source).unwrap();
    let func = module.functions.iter().find(|f| f.name == "pick").unwrap();
    let repr = format!("{:?}", func.body);
    assert!(
        !repr.contains("match expression exhausted"),
        "wildcard match must not carry an exhaustion panic: {repr}"
    );
}

/// Statement-position matches (value discarded) with no matching arm and no
/// wildcard fail closed too (owner decision 2026-11-14): no silent fall-through.
#[test]
fn test_statement_match_without_wildcard_fails_closed() {
    let source = "fn run(n: i64):\n    match n:\n        case 1: print \"one\"\n    print \"done\"\n";
    let module = parse_and_lower(source).unwrap();
    let func = module.functions.iter().find(|f| f.name == "run").unwrap();
    let repr = format!("{:?}", func.body);
    assert!(
        repr.contains("rt_panic") && repr.contains("match statement exhausted without matching any pattern"),
        "statement-position match must lower to an exhaustion rt_panic: {repr}"
    );
}

/// The implicit tail `match` of a function with a declared non-void return is
/// its return value, so exhausting the arms fails closed like the `val` form
/// (the doc's original repro, `fn pick(s: text) -> i64: match s: ..`,
/// printed 0 rc=0). seed_value_match_no_arm_yields_nil_2026-11-02.
#[test]
fn test_tail_match_without_wildcard_fails_closed() {
    let source = "fn pick(s: text) -> i64:\n    match s:\n        case \"a\": 1\n        case \"b\": 2\n";
    let module = parse_and_lower(source).unwrap();
    let func = module.functions.iter().find(|f| f.name == "pick").unwrap();
    let repr = format!("{:?}", func.body);
    assert!(
        repr.contains("rt_panic") && repr.contains("match expression exhausted"),
        "exhausted tail match must lower to rt_panic: {repr}"
    );
}

/// A tail match with a wildcard never reaches the exhaustion path. A tail
/// match of a function with no declared return is a plain statement match: it
/// fails closed too (owner decision 2026-11-14), reported as the statement form.
#[test]
fn test_tail_match_with_wildcard_has_no_panic_and_void_tail_is_statement_form() {
    let lower = |source: &str| {
        let module = parse_and_lower(source).unwrap();
        let func = module.functions.iter().find(|f| f.name == "pick" || f.name == "run").unwrap();
        format!("{:?}", func.body)
    };
    let wildcard = lower("fn pick(s: text) -> i64:\n    match s:\n        case \"a\": 1\n        case _: 0\n");
    assert!(
        !wildcard.contains("exhausted without matching any pattern"),
        "wildcard tail match must not carry an exhaustion panic: {wildcard}"
    );
    let void_tail = lower("fn run(n: i64):\n    match n:\n        case 1: print \"one\"\n");
    assert!(
        void_tail.contains("rt_panic") && void_tail.contains("match statement exhausted without matching any pattern"),
        "void tail match must fail closed as a statement match: {void_tail}"
    );
    assert!(
        !void_tail.contains("match expression exhausted"),
        "void tail match is not value-position: {void_tail}"
    );
}

/// `?.` used to fall through the lenient catch-all and lower to a bare `Nil`
/// under the JIT, so every safe-navigation read answered nil. It must lower
/// to a subject binding plus a presence-tested `If` whose else edge is nil.
#[test]
fn optional_chain_lowers_to_presence_tested_access() {
    let module = parse_and_lower(
        "class Node:\n    v: i64\n    fn get() -> i64:\n        self.v\n\nfn f(n: Node?) -> i64:\n    return n?.v ?? -1\n\nfn g(n: Node?) -> i64:\n    return n?.get() ?? -1\n",
    )
    .unwrap();
    fn contains_chain_if(expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Block(stmts) => {
                matches!(stmts.first(), Some(HirStmt::Let { .. }))
                    && matches!(
                        stmts.last(),
                        Some(HirStmt::Expr(HirExpr { kind: HirExprKind::If { else_branch: Some(e), .. }, .. }))
                            if matches!(e.kind, HirExprKind::Nil)
                    )
                    || stmts.iter().any(|s| match s {
                        HirStmt::Let { value: Some(v), .. } | HirStmt::Expr(v) => contains_chain_if(v),
                        _ => false,
                    })
            }
            HirExprKind::If { condition, then_branch, else_branch } => {
                contains_chain_if(condition)
                    || contains_chain_if(then_branch)
                    || else_branch.as_ref().is_some_and(|e| contains_chain_if(e))
            }
            HirExprKind::BuiltinCall { args, .. } => args.iter().any(contains_chain_if),
            _ => false,
        }
    }
    for name in ["f", "g"] {
        let func = module.functions.iter().find(|f| f.name == name).expect("fn");
        let HirStmt::Return(Some(expr)) = func.body.last().expect("return") else {
            panic!("expected return in {name}: {:?}", func.body)
        };
        assert!(contains_chain_if(expr), "`?.` in {name} did not lower to a presence-tested access: {expr:?}");
    }
}

/// On a `Result`, `recv?.member` is `(recv?).member`: the Err is returned from the
/// function. An optional receiver only navigates and never returns.
#[test]
fn optional_chain_on_a_result_returns_the_err() {
    let module = parse_and_lower(
        "class Node:\n    v: i64\n\nfn load(n: i64) -> Result<Node, text>:\n    if n < 0:\n        return Err(\"no\")\n    return Ok(Node(v: n))\n\nfn chained(n: i64) -> Result<i64, text>:\n    val v = load(n)?.v\n    return Ok(v)\n\nfn unknown(n: Any) -> Result<i64, text>:\n    val v = n?.v\n    return Ok(1)\n\nfn navigated(n: Node?) -> Result<i64, text>:\n    val v = n?.v ?? 0\n    return Ok(v)\n",
    )
    .unwrap();
    for (name, returns_err) in [("chained", true), ("unknown", true), ("navigated", false)] {
        let func = module.functions.iter().find(|f| f.name == name).expect("fn");
        let link = format!("{:?}", func.body.first().expect("let"));
        assert_eq!(link.contains("Return("), returns_err, "{name}: {link}");
    }
}

#[test]
fn positional_args_after_named_fill_lowest_unfilled_slots() {
    // seed_jit_hir_positional_after_named_arg_2026-11-04: the JIT HIR used to
    // advance the positional cursor blindly, colliding with an earlier named
    // argument's slot ("parameter N more than once or beyond its arity") and
    // dropping the whole module to the interpreter. The interpreter binds
    // positionals to the lowest unfilled slots, in order; the JIT must match.
    let module = parse_and_lower(
        "fn combo(a: i64, b: i64, c: i64, d: i64) -> i64:\n    return a\n\nfn main() -> i64:\n    return combo(1, c: 3, 2, 4)\n",
    )
    .unwrap();

    let func = module.functions.iter().find(|f| f.name == "main").expect("main fn");
    let HirStmt::Return(Some(expr)) = func.body.last().expect("main return") else {
        panic!("expected return: {:?}", func.body)
    };
    let HirExprKind::Call { args, .. } = &expr.kind else {
        panic!("expected call: {expr:?}")
    };
    let slot_values: Vec<i64> = args
        .iter()
        .map(|a| match &a.kind {
            HirExprKind::Integer(v) => *v,
            other => panic!("non-literal slot in call order: {other:?}"),
        })
        .collect();
    assert_eq!(
        slot_values,
        vec![1, 2, 3, 4],
        "positional-after-named must fill declared slot order a=1, b=2, c=3, d=4"
    );
}

/// Literal argument values of the call returned by `main`, in passed order.
fn main_return_call_slots(source: &str) -> Vec<i64> {
    let module = parse_and_lower(source).unwrap();
    let func = module.functions.iter().find(|f| f.name == "main").expect("main fn");
    let HirStmt::Return(Some(expr)) = func.body.last().expect("main return") else {
        panic!("expected return: {:?}", func.body)
    };
    let args = match &expr.kind {
        HirExprKind::Call { args, .. } | HirExprKind::MethodCall { args, .. } => args,
        other => panic!("expected call: {other:?}"),
    };
    args.iter()
        .map(|a| match &a.kind {
            HirExprKind::Integer(v) => *v,
            other => panic!("non-literal slot in call order: {other:?}"),
        })
        .collect()
}

#[test]
fn positional_before_named_fills_slot_the_name_left_free() {
    // `f(2, a: 1)`: the interpreter binds a=1 then fills b with 2. The
    // single-pass binder gave slot 0 to the positional and then collided on
    // `a:`, dropping the module to the interpreter.
    let slots = main_return_call_slots(
        "fn f(a: i64, b: i64) -> i64:\n    return a\n\nfn main() -> i64:\n    return f(2, a: 1)\n",
    );
    assert_eq!(slots, vec![1, 2]);
}

#[test]
fn named_method_args_bind_by_name_not_position() {
    // jit_named_method_args_bound_by_position_2026-12-02: `q.m(b: 2, a: 1)`
    // was passed in source order, binding 2 to `a`.
    let slots = main_return_call_slots(
        "struct Q:\n    k: i64\n\nimpl Q:\n    fn m(a: i64, b: i64) -> i64:\n        a\n\nfn main() -> i64:\n    val q = Q(k: 0)\n    return q.m(b: 2, a: 1)\n",
    );
    assert_eq!(slots, vec![1, 2]);
}

#[test]
fn named_method_args_fill_omitted_default() {
    let slots = main_return_call_slots(
        "struct Q:\n    k: i64\n\nimpl Q:\n    fn d(a: i64, b: i64 = 7) -> i64:\n        a\n\nfn main() -> i64:\n    val q = Q(k: 0)\n    return q.d(a: 1)\n",
    );
    assert_eq!(slots, vec![1, 7]);
}

#[test]
fn named_static_method_args_bind_by_name() {
    let slots = main_return_call_slots(
        "struct Q:\n    k: i64\n\nimpl Q:\n    static fn s(a: i64, b: i64) -> i64:\n        a\n\nfn main() -> i64:\n    return Q.s(b: 2, a: 1)\n",
    );
    assert_eq!(slots, vec![1, 2]);
}

#[test]
fn named_method_args_on_generic_owner_ignore_unrelated_namesake() {
    // `Box<i64>.m` must use Box's own row, never `A.m`'s opposite order.
    let slots = main_return_call_slots(
        "struct A:\n    k: i64\n\nimpl A:\n    fn m(b: i64, a: i64) -> i64:\n        a\n\nstruct Box<T>:\n    v: T\n\nimpl<T> Box<T>:\n    fn m(a: i64, b: i64) -> i64:\n        a\n\nfn main() -> i64:\n    val bx: Box<i64> = Box(v: 0)\n    return bx.m(b: 2, a: 1)\n",
    );
    assert_eq!(slots, vec![1, 2]);
}

const TRAIT_NAMESAKES: &str = "trait T:\n    fn tm(a: i64, b: i64) -> i64\n\nstruct Q:\n    k: i64\n\nimpl T for Q:\n    fn tm(a: i64, b: i64) -> i64:\n        a\n\nstruct Z:\n    k: i64\n\nimpl Z:\n    fn tm(b: i64, a: i64) -> i64:\n        a\n\n";

#[test]
fn named_method_args_disagreeing_candidates_out_of_order_is_a_lowering_error() {
    // A trait-bound receiver has no owner row and the visible `*.tm` rows
    // disagree: adopting either one could re-bind wrongly, so it must fail
    // (the JIT then runs the module interpreted, which binds by name).
    let err = parse_and_lower(&format!(
        "{TRAIT_NAMESAKES}fn g<X: T>(x: X) -> i64:\n    return x.tm(b: 2, a: 1)\n"
    ))
    .expect_err("disagreeing candidates must not pick a row");
    assert!(format!("{err:?}").contains("out of declared order"), "{err:?}");
}

#[test]
fn named_method_args_disagreeing_candidates_in_declared_order_keep_source_order() {
    // Source order equals declared order for the trait's row but NOT for
    // `Z.tm`'s: still an error, since `Z.tm` is a candidate.
    parse_and_lower(&format!("{TRAIT_NAMESAKES}fn g<X: T>(x: X) -> i64:\n    return x.tm(a: 1, b: 2)\n"))
        .expect_err("source order is not declared order for every candidate");
    // With only agreeing-in-order candidates the call lowers in source order.
    parse_and_lower(
        "trait T:\n    fn tm(a: i64, b: i64) -> i64\n\nstruct Z:\n    k: i64\n\nimpl Z:\n    fn tm(a: i64, b: i64, c: i64 = 0) -> i64:\n        a\n\nfn g<X: T>(x: X) -> i64:\n    return x.tm(a: 1, b: 2)\n",
    )
    .expect("source order equals declared order for every candidate");
}

#[test]
fn named_method_arg_unknown_name_is_a_lowering_error() {
    let err = parse_and_lower(
        "struct Q:\n    k: i64\n\nimpl Q:\n    fn m(a: i64, b: i64) -> i64:\n        a\n\nfn main() -> i64:\n    val q = Q(k: 0)\n    return q.m(a: 1, c: 2)\n",
    )
    .expect_err("unknown parameter name must not bind positionally");
    assert!(format!("{err:?}").contains("names unknown parameter `c`"), "{err:?}");
}

/// `opt.? == false` compares a tagged optional slot with a raw scalar. The JIT
/// used to compare the tagged word against the raw one (always false); the
/// lowering boxes the raw side and uses tagged equality, so `.?` (and a local
/// bound to it) keeps the 2026-11-09 nil-safe semantics.
/// Bug: doc/08_tracking/bug/seed_optional_query_comparison_divergence_2026-08-16.md
#[test]
fn exists_check_eq_raw_scalar_uses_tagged_equality() {
    // `"{x.?}"` is text, not an exists-check: it may be compared with text.
    parse_and_lower("fn int_f() -> i64?:\n    return 5\n\nfn t() -> bool:\n    return \"{int_f().?}\" == \"5\"\n")
        .expect("f-string of `.?` compared with text");
    for body in ["bool_f().? == false", "int_f().? != true", "false == bool_f().?", "val e = bool_f().?\n    return e == false"] {
        let ret = if body.starts_with("val ") { String::new() } else { "return ".to_string() };
        let src = format!(
            "fn bool_f() -> bool?:\n    return false\n\nfn int_f() -> i64?:\n    return 5\n\nfn t() -> bool:\n    {ret}{body}\n"
        );
        let module = parse_and_lower(&src).unwrap_or_else(|e| panic!("`{body}`: {e:?}"));
        let func = module.functions.iter().find(|f| f.name == "t").expect("t fn");
        let repr = format!("{:?}", func.body);
        assert!(
            repr.contains("rt_unwrap_or_self") && repr.contains("rt_value_"),
            "`{body}` must box the raw side and compare tagged: {repr}"
        );
    }
}

/// A plain `T?` value against its bare payload is the E1003 type error (owner
/// decision 2026-12-09); only the `.?` form above keeps the nil-safe compare.
/// Bug: doc/08_tracking/bug/seed_option_equality_unwraps_inconsistently_2026-12-09.md
#[test]
fn optional_scalar_eq_raw_scalar_is_a_type_error() {
    for body in ["bool_f() == false", "int_f() == 5", "false == bool_f()", "int_f().? != 5"] {
        let src = format!(
            "fn bool_f() -> bool?:\n    return false\n\nfn int_f() -> i64?:\n    return 5\n\nfn t() -> bool:\n    return {body}\n"
        );
        let err = parse_and_lower(&src).expect_err(body);
        assert!(format!("{err:?}").contains("cannot compare an optional"), "`{body}`: {err:?}");
    }
}

/// Two raw scalars, or an optional vs `nil`, keep the plain comparison.
#[test]
fn raw_scalar_and_nil_comparisons_keep_plain_binary() {
    let module = parse_and_lower(
        "fn bool_f() -> bool?:\n    return false\n\nfn t(a: bool) -> bool:\n    return a == false\n\nfn u() -> bool:\n    return bool_f() == nil\n",
    )
    .unwrap();
    for name in ["t", "u"] {
        let func = module.functions.iter().find(|f| f.name == name).expect("fn");
        let repr = format!("{:?}", func.body);
        assert!(!repr.contains("rt_value_bool"), "`{name}` must not box: {repr}");
    }
}

/// `x!` on a NON-nullable raw scalar (`"20672".to_i64()` is bare `I64`) must
/// be the identity. Routing it through `rt_unwrap_or_self` re-typed the raw
/// word `ANY`, so the JIT decoded it as tagged: `d!` gave 2584 (= 20672 >> 3).
/// Bug: seed_interp_local_to_i64_unwrap_shifts_by_tag_2026_11_09
#[test]
fn test_force_unwrap_on_raw_i64_local_is_identity() {
    let module =
        parse_and_lower("fn f() -> i64:\n    val d = \"20672\".to_i64()\n    return d!\n").unwrap();
    let repr = format!("{:?}", module.functions[0].body);
    assert!(
        !repr.contains("rt_unwrap_or_self"),
        "raw i64 force-unwrap must not re-tag via rt_unwrap_or_self: {repr}"
    );
}

/// HIR of the only function in `source`, as text.
fn sequence_pattern_repr(source: &str) -> String {
    let module = parse_and_lower(source).unwrap();
    format!("{:?}", module.functions[0].body)
}

/// Array and tuple patterns on subjects declared as arrays or tuples cost
/// nothing extra: a `[i64]` subject keeps the inlined length test alone, and
/// a tuple of the pattern's arity has no test at all.
/// Bug: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 8)
#[test]
fn sequence_patterns_on_declared_sequences_add_no_runtime_probe() {
    let array = sequence_pattern_repr(
        "fn f(xs: [i64]) -> i64:\n    match xs:\n        case [a, b]: a + b\n        case _: 0\n",
    );
    assert!(array.contains("rt_array_len"), "{array}");
    for probe in [
        "rt_value_is_array",
        "rt_value_is_nil",
        "rt_value_is_int",
        "rt_tuple_len",
    ] {
        assert!(!array.contains(probe), "declared array gained {probe}: {array}");
    }

    let tuple = sequence_pattern_repr(
        "fn f(p: (i64, i64)) -> i64:\n    match p:\n        case (a, b): a + b\n        case _: 0\n",
    );
    for probe in ["rt_value_is_array", "rt_value_is_nil", "rt_tuple_len", "rt_array_len"] {
        assert!(!tuple.contains(probe), "declared tuple gained {probe}: {tuple}");
    }
}

/// An untyped (`any`) subject asks `rt_value_is_array` before the length; a `text`
/// subject never matches, with no runtime probe; an optional tuple or array
/// subject is tested for nil.
#[test]
fn sequence_patterns_on_other_subjects_test_what_they_need() {
    let untyped = sequence_pattern_repr(
        "enum W:\n    V(any)\nfn f(w: W) -> i64:\n    match w:\n        case V([a, b]): 1\n        case _: 0\n",
    );
    assert!(untyped.contains("rt_value_is_array"), "{untyped}");
    assert!(!untyped.contains("rt_value_is_int"), "{untyped}");

    let text = sequence_pattern_repr(
        "fn f(t: text) -> i64:\n    match t:\n        case (a, b): 2\n        case [a, b]: 1\n        case _: 0\n",
    );
    for probe in ["rt_value_is_array", "rt_array_len", "rt_tuple_len"] {
        assert!(!text.contains(probe), "text subject probed {probe}: {text}");
    }

    let optional_tuple = sequence_pattern_repr(
        "fn f(p: (i64, i64)?) -> i64:\n    match p:\n        case (a, b): 1\n        case _: 0\n",
    );
    assert!(optional_tuple.contains("rt_value_is_nil"), "{optional_tuple}");

    let optional_array =
        sequence_pattern_repr("fn f(xs: [i64]?) -> i64:\n    match xs:\n        case []: 1\n        case _: 0\n");
    assert!(optional_array.contains("rt_value_is_nil"), "{optional_array}");
}

/// A tuple pattern matches only a tuple: never a subject declared as an array
/// (no runtime probe), and on an untyped subject the tuple length is followed
/// by `not rt_value_is_array` (a C-runtime tuple is a flagged array whose
/// `rt_tuple_len` answers for any array). No `rt_array_len_safe` alternative.
/// Bug: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 11)
#[test]
fn tuple_patterns_match_only_tuples() {
    let array = sequence_pattern_repr(
        "fn f(xs: [i64]) -> i64:\n    match xs:\n        case (a, b): 2\n        case _: 0\n",
    );
    for probe in ["rt_value_is_array", "rt_array_len", "rt_tuple_len"] {
        assert!(!array.contains(probe), "declared array probed {probe}: {array}");
    }

    let untyped = sequence_pattern_repr(
        "enum W:\n    V(any)\nfn f(w: W) -> i64:\n    match w:\n        case V((a, b)): 1\n        case _: 0\n",
    );
    assert!(untyped.contains("rt_tuple_len"), "{untyped}");
    assert!(untyped.contains("rt_value_is_array"), "{untyped}");
    assert!(!untyped.contains("rt_array_len_safe"), "{untyped}");
}

/// A lambda's locals keep their own slots in the function's local table: a
/// local declared after the lambda, and a sibling lambda's parameter, get
/// indices of their own. HIR used to truncate the table after the lambda
/// body, so they reused the lambda's indices, and MIR's `for` counter landed
/// on a lambda local.
/// Bug: doc/08_tracking/bug/jit_lambda_loop_return_element_2026-12-03.md
#[test]
fn lambda_locals_keep_their_own_slots() {
    let module = parse_and_lower(
        "fn f() -> i64:\n    val g = \\x: x + 1\n    val h = \\y: y + 2\n    val b = 2\n    g(b) + h(b)\n",
    )
    .unwrap();
    let names: Vec<&str> = module.functions[0].locals.iter().map(|l| l.name.as_str()).collect();
    for name in ["x", "g", "y", "h", "b"] {
        assert_eq!(names.iter().filter(|n| **n == name).count(), 1, "{name} in {names:?}");
    }
}

/// Bug: seed_match_literal_and_if_val_exists_on_optional_2026-12-26
/// Non-nil literal and range arms over an optional (`i64?`, `u8?`, `text?`,
/// `bool?`, `f64?`) must guard with `rt_is_some` and unwrap via
/// `rt_unwrap_or_self` so absent `nil` (raw sentinel 3) never matches `case 3:`
/// and `Some(3)` extracts `3` before comparing.
#[test]
fn optional_match_literal_guards_with_rt_is_some_and_unwraps() {
    let src = "\
fn f_i64_stmt(x: i64?) -> i64:
    match x:
        case 3: return 1
        case _: return 0

fn f_i64_expr(x: i64?) -> i64:
    val r = match x:
        case 3: 1
        case _: 0
    r

fn f_u8_stmt(x: u8?) -> i64:
    match x:
        case 3: return 1
        case _: return 0

fn f_text_stmt(x: text?) -> i64:
    match x:
        case \"hi\": return 1
        case _: return 0

fn f_bool_stmt(x: bool?) -> i64:
    match x:
        case true: return 1
        case _: return 0
";
    let module = parse_and_lower(src).unwrap();
    for fname in ["f_i64_stmt", "f_i64_expr", "f_u8_stmt", "f_text_stmt", "f_bool_stmt"] {
        let func = module
            .functions
            .iter()
            .find(|f| f.name == fname)
            .unwrap_or_else(|| panic!("missing {fname}"));
        let repr = format!("{:?}", func.body);
        assert!(repr.contains("rt_is_some"), "{fname} must guard with rt_is_some: {repr}");
        assert!(
            repr.contains("rt_unwrap_or_self"),
            "{fname} must unwrap optional payload with rt_unwrap_or_self: {repr}"
        );
        if fname == "f_text_stmt" {
            assert!(repr.contains("rt_string_eq"), "{fname} must compare text with rt_string_eq: {repr}");
        }
    }
}

/// Bug: seed_match_literal_and_if_val_exists_on_optional_2026-12-26
/// All four `let_pattern` sites (`if val`, `elif val`, `while val`, expression
/// `if val`) must use `rt_is_present` when the condition is `expr.?` so empty
/// lists/strings are treated as absent, matching `if x.?` and `match x.?`.
#[test]
fn if_elif_while_val_exists_check_uses_rt_is_present() {
    let src = "\
fn f_if(x: [i64]?) -> i64:
    if val v = x.?:
        return v.len()
    0

fn f_elif(a: bool, x: [i64]?) -> i64:
    if a:
        return 1
    elif val v = x.?:
        return v.len()
    0

fn f_while(x: text?) -> i64:
    while val v = x.?:
        return v.len()
    0

fn f_expr(x: text?) -> i64:
    val n = if val v = x.?: v.len() else: 0
    n

fn f_plain_if_val(x: [i64]?) -> i64:
    if val v = x:
        return v.len()
    0
";
    let module = parse_and_lower(src).unwrap();
    for fname in ["f_if", "f_elif", "f_while", "f_expr"] {
        let func = module
            .functions
            .iter()
            .find(|f| f.name == fname)
            .unwrap_or_else(|| panic!("missing {fname}"));
        let repr = format!("{:?}", func.body);
        assert!(
            repr.contains("rt_is_present"),
            "{fname} must test .? with rt_is_present: {repr}"
        );
        assert!(
            !repr.contains("rt_is_some"),
            "{fname} must not bypass .? presence with rt_is_some: {repr}"
        );
    }
    let plain = module.functions.iter().find(|f| f.name == "f_plain_if_val").unwrap();
    let plain_repr = format!("{:?}", plain.body);
    assert!(plain_repr.contains("rt_is_some"), "plain if val keeps rt_is_some: {plain_repr}");
}
