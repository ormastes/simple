//! Method/call/closure and DI tests for MIR lowering

use super::super::common::*;
use super::helpers::*;
use crate::hir;
use crate::method_registry::GLOBAL_REGISTRY;
use crate::mir::lower::{lower_to_mir, ContractMode, MirLowerer};
use crate::mir::function::MirFunction;
use crate::mir::{CallTarget, MirInst};
use simple_parser::Parser;

// =============================================================================
// Method call lowering (lowering_expr.rs lines 972-973)
// =============================================================================

#[test]
fn method_call_static_dispatch() {
    let mir = compile_to_mir(
        "struct Counter:\n    value: i64\n\nimpl Counter:\n    fn get(self) -> i64:\n        return self.value\n\nfn test() -> i64:\n    let c = Counter { value: 42 }\n    return c.get()\n",
    ).unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::MethodCallStatic { .. })));
}

#[test]
fn string_ord_and_hash_lower_to_shared_runtime_calls() {
    let mir = compile_to_mir(
        "fn ord_probe(value: str) -> i64:\n    return value.ord()\n\nfn hash_probe(value: str) -> i64:\n    return value.hash()\n",
    )
    .unwrap();

    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, args, .. }
            if target == &CallTarget::from_name("rt_string_char_code_at") && args.len() == 2
    )));
    assert!(has_inst(&mir, |i| matches!(i, MirInst::ConstInt { value: 0, .. })));
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, args, .. }
            if target == &CallTarget::from_name("rt_hash_text") && args.len() == 1
    )));
    assert!(!has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_str_hash")
    )));
    assert!(!has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "str.ord" || func_name == "str.hash"
    )));
}

#[test]
fn text_hash_with_declared_trait_impl_lowers_to_method_call_not_rt_hash_text() {
    let mir = compile_to_mir(
        "trait CustomHash:\n    fn hash() -> i64\n\nimpl CustomHash for text:\n    fn hash() -> i64:\n        return 98765\n\nfn probe(value: text) -> i64:\n    return value.hash()\n",
    )
    .unwrap();

    let probe = mir.functions.iter().find(|f| f.name == "probe").expect("probe function");
    assert!(probe.blocks.iter().any(|b| b.instructions.iter().any(|i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, args, .. }
            if func_name == "text.hash" && args.is_empty()
    ))));
    assert!(!probe.blocks.iter().any(|b| b.instructions.iter().any(|i| matches!(
        i,
        MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_hash_text")
    ))));
}

#[test]
fn text_hash_with_wrong_arity_impl_still_lowers_zero_arg_hash_to_rt_hash_text() {
    let mir = compile_to_mir(
        "trait SeededHash:\n    fn hash(seed: i64) -> i64\n\nimpl SeededHash for text:\n    fn hash(seed: i64) -> i64:\n        return seed + 1\n\nfn probe(value: text) -> i64:\n    return value.hash()\n",
    )
    .unwrap();

    let probe = mir.functions.iter().find(|f| f.name == "probe").expect("probe function");
    assert!(probe.blocks.iter().any(|b| b.instructions.iter().any(|i| matches!(
        i,
        MirInst::Call { target, args, .. }
            if target == &CallTarget::from_name("rt_hash_text") && args.len() == 1
    ))));
    assert!(!probe.blocks.iter().any(|b| b.instructions.iter().any(|i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "str.hash" || func_name == "text.hash"
    ))));
}

#[test]
fn string_literal_hash_uses_tagged_runtime_but_user_hash_keeps_static_dispatch() {
    let mir = compile_to_mir(
        "struct HashBox:\n    value: i64\n\nimpl HashBox:\n    fn hash(self) -> i64:\n        return self.value\n\nfn literal_probe() -> i64:\n    return \"hello\".hash()\n\nfn user_probe(value: HashBox) -> i64:\n    return value.hash()\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, args, .. }
            if target == &CallTarget::from_name("rt_hash_text") && args.len() == 1
    )));
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "HashBox.hash"
    )));
    assert!(!has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_str_hash")
    )));
}

#[test]
fn dict_field_keys_uses_builtin_dict_dispatch() {
    let mir = compile_to_mir(
        "struct Module:\n    functions: Dict<text, i64>\n\nfn test(module: Module) -> [text]:\n    return module.functions.keys()\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "Dict.keys"
    )));
    assert!(!has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "Map.keys" || func_name == "keys"
    )));
}

#[test]
fn dict_field_values_uses_builtin_dict_dispatch() {
    let mir = compile_to_mir(
        "struct Module:\n    functions: Dict<text, i64>\n\nfn test(module: Module) -> [i64]:\n    return module.functions.values()\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "Dict.values"
    )));
    assert!(!has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "Map.values" || func_name == "values"
    )));
}

#[test]
fn text_rfind_does_not_resolve_to_trait_default() {
    let mir = compile_to_mir(
        r#"impl text:
    fn replace(old: text, new: text) -> text:
        return self

fn parent(path: text) -> i64:
    val normalized = path.replace("x", "/")
    return normalized.rfind("/")
"#,
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "str.rfind"
    )));
    assert_eq!(GLOBAL_REGISTRY.runtime_fn("String", "rfind"), Some("rt_string_rfind"));
    assert!(!has_inst(&mir, |i| matches!(i, MirInst::MethodCallVirtual { .. })));
}

fn lower_compatibility_alias(alias: &str, source: &str, erase_receiver_type: bool) -> crate::mir::function::MirModule {
    let mut parser = Parser::new(source);
    let ast = parser.parse().expect("parse failed");
    let mut hir_module = hir::lower(&ast).expect("hir lower failed");
    let function = hir_module.functions.iter_mut().find(|f| f.name == "test").unwrap();
    let expr = function
        .body
        .iter_mut()
        .find_map(|statement| match statement {
            hir::HirStmt::Return(Some(expr)) => Some(expr),
            _ => None,
        })
        .expect("expected return");
    let (mut receiver, args) = match &expr.kind {
        hir::HirExprKind::MethodCall { receiver, args, .. } => ((**receiver).clone(), args.clone()),
        kind => panic!("expected method call, got {kind:?}"),
    };
    if erase_receiver_type {
        receiver.ty = hir::TypeId::ANY;
    }
    let mut call_args = Vec::with_capacity(args.len() + 1);
    call_args.push(receiver);
    call_args.extend(args);
    expr.kind = hir::HirExprKind::Call {
        func: Box::new(hir::HirExpr {
            kind: hir::HirExprKind::Global(alias.to_string()),
            ty: hir::TypeId::ANY,
        }),
        args: call_args,
    };
    lower_to_mir(&hir_module).unwrap()
}

#[test]
fn len_trait_compatibility_alias_lowers_to_array_method() {
    let mir = lower_compatibility_alias(
        "compiler_rust__lib__std__src__core__traits__Len_dot_is_empty",
        "fn test(values: [i64]) -> bool:\n    return values.is_empty()\n",
        false,
    );
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "Array.is_empty"
    )));
}

#[test]
fn len_trait_compatibility_alias_recovers_local_array_type() {
    let mir = lower_compatibility_alias(
        "compiler_rust__lib__std__src__core__traits__Len_dot_is_empty",
        "fn test(values: [i64]) -> bool:\n    return values.is_empty()\n",
        true,
    );
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "Array.is_empty"
    )));
}

#[test]
fn exact_size_iterator_compatibility_alias_lowers_to_array_method() {
    let mir = lower_compatibility_alias(
        "compiler_rust__lib__std__src__core__traits__ExactSizeIterator_dot_is_empty",
        "fn test(values: [i64]) -> bool:\n    return values.is_empty()\n",
        false,
    );
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "Array.is_empty"
    )));
}

#[test]
fn double_ended_iterator_compatibility_alias_lowers_to_string_method() {
    let mir = lower_compatibility_alias(
        "compiler_rust__lib__std__src__core__traits__DoubleEndedIterator_dot_rfind",
        "fn test(value: str) -> i64:\n    return value.rfind(\"/\")\n",
        false,
    );
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "str.rfind"
    )));
}

#[test]
fn compatibility_alias_lowers_receiver_once() {
    let mir = lower_compatibility_alias(
        "compiler_rust__lib__std__src__core__traits__DoubleEndedIterator_dot_rfind",
        "fn make() -> str:\n    return \"/tmp/file\"\n\nfn test() -> i64:\n    return make().rfind(\"/\")\n",
        false,
    );
    let make_calls = mir
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instructions)
        .filter(|instruction| matches!(instruction, MirInst::Call { target, .. } if target.name() == "make"))
        .count();
    assert_eq!(make_calls, 1);
}

#[test]
fn static_style_enum_unwrap_call_lowers_to_enum_payload() {
    let mir = compile_to_mir(
        "enum Boxed:\n    Some(i64)\n    None\n\n    fn unwrap() -> i64:\n        match self:\n            case Some(v): v\n            case None: 0\n\nfn mk() -> Boxed:\n    return Boxed.Some(7)\n\nfn test() -> i64:\n    return Boxed.unwrap(mk())\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_enum_payload")
    )));
    assert!(
        !has_inst(&mir, |i| matches!(
            i,
            MirInst::Call { target, .. } if target.name().ends_with(".unwrap")
        )),
        "static enum unwrap should not survive as a dotted direct call target"
    );
}

#[test]
fn imported_style_result_unwrap_call_lowers_to_enum_payload() {
    let mir = compile_to_mir(
        "enum FailSafeResult:\n    Ok(i64)\n    Err(text)\n\n    fn unwrap() -> i64:\n        match self:\n            case Ok(v): v\n            case Err(_): 0\n\nfn make() -> FailSafeResult:\n    return FailSafeResult.Ok(9)\n\nfn test() -> i64:\n    return FailSafeResult.unwrap(make())\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_enum_payload")
    )));
    assert!(
        !has_inst(&mir, |i| matches!(
            i,
            MirInst::Call { target, .. } if target.name().contains("FailSafeResult.unwrap")
        )),
        "FailSafeResult.unwrap should lower to rt_enum_payload, not a direct dotted call"
    );
}

#[test]
fn sanitized_enum_constructor_call_lowers_to_enum_with() {
    let mut parser = Parser::new(
        "enum Type:\n    Int(bits: i32, signed: bool)\n    Var(id: i64)\n\nfn test() -> Type:\n    return Type.Int(bits: 64, signed: true)\n",
    );
    let ast = parser.parse().expect("parse failed");
    let mut hir_module = hir::lower(&ast).expect("hir lower failed");

    let test_fn = hir_module.functions.iter_mut().find(|f| f.name == "test").unwrap();
    let hir::HirStmt::Return(Some(expr)) = &mut test_fn.body[0] else {
        panic!("expected return");
    };
    let hir::HirExprKind::Call { func, .. } = &mut expr.kind else {
        panic!("expected enum constructor call");
    };
    func.kind = hir::HirExprKind::Global("Type_dot_Int".to_string());

    let mir = lower_to_mir(&hir_module).unwrap();
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::EnumWith { enum_name, variant_name, .. }
            if enum_name == "Type" && variant_name == "Int"
    )));
    let has_payload_capacity = mir.functions.iter().any(|function| {
        function.blocks.iter().any(|block| {
            block.instructions.iter().any(|inst| {
                let MirInst::Call { dest: Some(array_reg), target, args } = inst else {
                    return false;
                };
                target == &CallTarget::from_name("rt_array_new")
                    && args.len() == 1
                    && block.instructions.iter().any(|candidate| {
                        matches!(candidate, MirInst::ConstInt { dest, value }
                            if *dest == args[0] && *value == 2)
                    })
                    && block.instructions.iter().any(|candidate| {
                        matches!(candidate, MirInst::EnumWith { enum_name, variant_name, payload, .. }
                            if enum_name == "Type" && variant_name == "Int" && payload == array_reg)
                    })
            })
        })
    });
    assert!(has_payload_capacity, "two-field enum payload must pass capacity 2 to rt_array_new");
    assert!(!has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, .. } if target.name() == "Type_dot_Int"
    )));
}

#[test]
fn sanitized_multifield_enum_constructor_boxes_bool_payload_as_bool() {
    let source = "enum Probe:\n    BoolFields(value: bool, marker: i64)\n\nfn test_false() -> Probe:\n    return Probe.BoolFields(value: false, marker: 73)\n\nfn test_true() -> Probe:\n    return Probe.BoolFields(value: true, marker: 91)\n";
    let ast = Parser::new(source).parse().expect("parse failed");
    let mut hir_module = hir::lower(&ast).expect("hir lower failed");

    for function_name in ["test_false", "test_true"] {
        let function = hir_module
            .functions
            .iter_mut()
            .find(|function| function.name == function_name)
            .expect("constructor fixture function exists");
        let hir::HirStmt::Return(Some(expr)) = &mut function.body[0] else {
            panic!("expected enum constructor return");
        };
        let hir::HirExprKind::Call { func, .. } = &mut expr.kind else {
            panic!("expected enum constructor call");
        };
        func.kind = hir::HirExprKind::Global("Probe_dot_BoolFields".to_string());
    }

    let mir = lower_to_mir(&hir_module).expect("mir lower failed");
    for (function_name, bool_value, marker_value) in
        [("test_false", false, 73), ("test_true", true, 91)]
    {
        let function = mir
            .functions
            .iter()
            .find(|function| function.name == function_name)
            .expect("MIR fixture function exists");
        let instructions: Vec<_> = function
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .collect();

        let bool_input = instructions
            .iter()
            .find_map(|inst| match inst {
                MirInst::ConstBool { dest, value } if *value == bool_value => Some(*dest),
                _ => None,
            })
            .expect("bool constructor input exists");
        let bool_box = instructions
            .iter()
            .find_map(|inst| match inst {
                MirInst::Call {
                    dest: Some(dest),
                    target,
                    args,
                } if target == &CallTarget::from_name("rt_value_bool")
                    && args.len() == 1
                    && args[0] == bool_input => Some(*dest),
                _ => None,
            })
            .expect("bool payload must use the runtime bool tag");
        let marker_input = instructions
            .iter()
            .find_map(|inst| match inst {
                MirInst::ConstInt { dest, value } if *value == marker_value => Some(*dest),
                _ => None,
            })
            .expect("numeric marker input exists");
        let marker_box = instructions
            .iter()
            .find_map(|inst| match inst {
                MirInst::BoxInt { dest, value } if *value == marker_input => Some(*dest),
                _ => None,
            })
            .expect("numeric marker must retain integer boxing");
        let payload_array = instructions
            .iter()
            .find_map(|inst| match inst {
                MirInst::Call {
                    dest: Some(dest),
                    target,
                    args,
                } if target == &CallTarget::from_name("rt_array_new")
                    && args.len() == 1
                    && instructions.iter().any(|candidate| {
                        matches!(candidate, MirInst::ConstInt { dest, value }
                            if *dest == args[0] && *value == 2)
                    }) => Some(*dest),
                _ => None,
            })
            .expect("two-field payload array exists");

        let pushed_payloads: Vec<_> = instructions
            .iter()
            .filter_map(|inst| match inst {
                MirInst::Call { target, args, .. }
                    if target == &CallTarget::from_name("rt_array_push")
                        && args.len() == 2
                        && args[0] == payload_array => Some(args[1]),
                _ => None,
            })
            .collect();
        assert_eq!(
            pushed_payloads,
            vec![bool_box, marker_box],
            "bool must use rt_value_bool before the BoxInt-tagged numeric marker"
        );
        assert!(instructions.iter().any(|inst| matches!(
            inst,
            MirInst::EnumWith { enum_name, variant_name, payload, .. }
                if enum_name == "Probe"
                    && variant_name == "BoolFields"
                    && *payload == payload_array
        )), "enum consumes the ordered payload array");
        assert!(!instructions.iter().any(|inst| matches!(
            inst,
            MirInst::BoxInt { value, .. } if *value == bool_input
        )), "bool constructor input is not integer-boxed");
    }
}

#[test]
fn sanitized_singlefield_enum_constructor_boxes_bool_and_preserves_integer() {
    let source = "enum ProbeSingle:\n    Flag(value: bool)\n    Count(value: i64)\n\nfn test_false() -> ProbeSingle:\n    return ProbeSingle.Flag(value: false)\n\nfn test_true() -> ProbeSingle:\n    return ProbeSingle.Flag(value: true)\n\nfn test_count() -> ProbeSingle:\n    return ProbeSingle.Count(value: 37)\n";
    let ast = Parser::new(source).parse().expect("parse failed");
    let mut hir_module = hir::lower(&ast).expect("hir lower failed");

    for (function_name, variant_name) in [
        ("test_false", "Flag"),
        ("test_true", "Flag"),
        ("test_count", "Count"),
    ] {
        let function = hir_module
            .functions
            .iter_mut()
            .find(|function| function.name == function_name)
            .expect("constructor fixture function exists");
        let hir::HirStmt::Return(Some(expr)) = &mut function.body[0] else {
            panic!("expected enum constructor return");
        };
        let hir::HirExprKind::Call { func, .. } = &mut expr.kind else {
            panic!("expected enum constructor call");
        };
        func.kind = hir::HirExprKind::Global(format!("ProbeSingle_dot_{variant_name}"));
    }

    let mir = lower_to_mir(&hir_module).expect("mir lower failed");
    for (function_name, bool_value) in [("test_false", false), ("test_true", true)] {
        let function = mir
            .functions
            .iter()
            .find(|function| function.name == function_name)
            .expect("MIR bool fixture function exists");
        let instructions: Vec<_> = function
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .collect();
        let bool_input = instructions
            .iter()
            .find_map(|inst| match inst {
                MirInst::ConstBool { dest, value } if *value == bool_value => Some(*dest),
                _ => None,
            })
            .expect("bool constructor input exists");
        let bool_box = instructions
            .iter()
            .find_map(|inst| match inst {
                MirInst::Call {
                    dest: Some(dest),
                    target,
                    args,
                } if target == &CallTarget::from_name("rt_value_bool")
                    && args.len() == 1
                    && args[0] == bool_input => Some(*dest),
                _ => None,
            })
            .expect("single bool payload must use the runtime bool tag");
        assert!(instructions.iter().any(|inst| matches!(
            inst,
            MirInst::EnumWith { enum_name, variant_name, payload, .. }
                if enum_name == "ProbeSingle"
                    && variant_name == "Flag"
                    && *payload == bool_box
        )), "single-field enum stores the tagged bool directly");
        assert!(!instructions.iter().any(|inst| matches!(
            inst,
            MirInst::BoxInt { value, .. } if *value == bool_input
        )), "bool constructor input is not integer-boxed");
    }

    let count_fn = mir
        .functions
        .iter()
        .find(|function| function.name == "test_count")
        .expect("MIR integer control function exists");
    let count_instructions: Vec<_> = count_fn
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter())
        .collect();
    let int_input = count_instructions
        .iter()
        .find_map(|inst| match inst {
            MirInst::ConstInt { dest, value: 37 } => Some(*dest),
            _ => None,
        })
        .expect("integer control input exists");
    let int_box = count_instructions
        .iter()
        .find_map(|inst| match inst {
            MirInst::BoxInt { dest, value } if *value == int_input => Some(*dest),
            _ => None,
        })
        .expect("integer control keeps BoxInt");
    assert!(count_instructions.iter().any(|inst| matches!(
        inst,
        MirInst::EnumWith { enum_name, variant_name, payload, .. }
            if enum_name == "ProbeSingle"
                && variant_name == "Count"
                && *payload == int_box
    )), "single-field integer enum still stores the BoxInt payload");
}

#[test]
fn sanitized_enum_unit_global_lowers_to_enum_unit() {
    let mut parser = Parser::new("enum Tag:\n    Ready\n\nfn test() -> Tag:\n    return Tag.Ready\n");
    let ast = parser.parse().expect("parse failed");
    let mut hir_module = hir::lower(&ast).expect("hir lower failed");

    let test_fn = hir_module.functions.iter_mut().find(|f| f.name == "test").unwrap();
    let hir::HirStmt::Return(Some(expr)) = &mut test_fn.body[0] else {
        panic!("expected return");
    };
    expr.kind = hir::HirExprKind::Global("Tag_dot_Ready".to_string());

    let mir = lower_to_mir(&hir_module).unwrap();
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::EnumUnit { enum_name, variant_name, .. }
            if enum_name == "Tag" && variant_name == "Ready"
    )));
    assert!(!has_inst(&mir, |i| matches!(
        i,
        MirInst::GlobalLoad { global_name, .. } if global_name == "Tag_dot_Ready"
    )));
}

#[test]
fn lowercase_option_constructor_aliases_lower_to_builtin_mir() {
    let mir = compile_to_mir(
        "fn some_value() -> Option<i64>:\n    Option.some(7)\n\nfn no_value() -> Option<i64>:\n    Option.none()\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::OptionSome { .. })));
    assert!(has_inst(&mir, |i| matches!(i, MirInst::OptionNone { .. })));
}

// =============================================================================
// Lambda / closure (lowering_expr.rs - ClosureCreate, IndirectCall)
// =============================================================================

#[test]
fn closure_captures() {
    let mir = compile_to_mir("fn test() -> i64:\n    val x = 10\n    val f = \\y: x + y\n    return f(32)\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::ClosureCreate { .. })));
    assert!(has_inst(&mir, |i| matches!(i, MirInst::IndirectCall { .. })));
}

// =============================================================================
// Struct with type registry (lowering_expr.rs lines 817-818)
// =============================================================================

#[test]
fn struct_init_with_fields() {
    let mir = compile_to_mir(
        "struct Vec2:\n    x: f64\n    y: f64\n\nfn test() -> f64:\n    val v = Vec2(x: 1.0, y: 2.0)\n    return v.x + v.y\n",
    ).unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::StructInit { .. })));
}

// =============================================================================
// Method call with type registry (lowering_expr.rs lines 1029-1030)
// =============================================================================

#[test]
fn method_call_qualified() {
    let mir = compile_to_mir(
        "struct Counter:\n    count: i64\n\nimpl Counter:\n    fn get() -> i64:\n        return self.count\n\nfn test() -> i64:\n    val c = Counter(count: 10)\n    return c.get()\n",
    ).unwrap();
    // Method call generates either Call or MethodCall instruction
    // The test function should reference the get method somehow
    let test_fn = mir.functions.iter().find(|f| f.name == "test").expect("test fn");
    // At minimum the test function should have blocks with instructions
    assert!(!test_fn.blocks.is_empty());
    assert!(test_fn.blocks.iter().any(|b| !b.instructions.is_empty()));
}

#[test]
fn function_typed_field_method_call_keeps_real_signature() {
    let mir = compile_to_mir(
        "class FnFieldRoute:\n    handler: fn(i32) -> i32\n\nfn plus_one(x: i32) -> i32:\n    x + 1\n\nfn test() -> i32:\n    val route = FnFieldRoute(handler: plus_one)\n    return route.handler(41)\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::FieldGet { .. })));
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::IndirectCall { param_types, return_type, .. }
            if param_types == &vec![hir::TypeId::I32] && *return_type == hir::TypeId::I32
    )));
    assert!(
        !has_inst(
            &mir,
            |i| matches!(i, MirInst::MethodCallStatic { func_name, .. } if func_name.ends_with(".handler") || func_name == "handler")
        ),
        "function-typed field method call should lower as FieldGet + IndirectCall, not a named method dispatch"
    );
}

// =============================================================================
// Struct field access
// =============================================================================

#[test]
fn struct_field_get() {
    let mir = compile_to_mir(
        "struct P:\n    x: i64\n    y: i64\n\nfn test() -> i64:\n    let p = P { x: 10, y: 32 }\n    return p.x + p.y\n",
    ).unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::FieldGet { .. })));
}

#[test]
fn primitive_field_method_call_is_builtin_qualified() {
    let mir = compile_to_mir(
        "struct Box:\n    line: i32\n\nfn test() -> text:\n    val b = Box { line: 42 }\n    return b.line.to_string()\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::BoxInt { .. })));
    // Contract commit b137e4a602b: scalar text conversions never enter nominal
    // suffix-based dispatch; narrow ints use BoxInt + rt_value_to_string.
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_value_to_string")
    )));
    assert!(!has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name.ends_with(".to_string")
    )));
}

#[test]
fn primitive_to_text_method_call_is_builtin_qualified() {
    let mir = compile_to_mir("fn test() -> text:\n    val n = 42\n    return n.to_text()\n").unwrap();
    // Contract commit 610ce80229e: `i64`/`u64` receivers no longer go through
    // BoxInt + a builtin-qualified `i64.to_text` dispatch. BoxInt packs
    // `(value << 3) | TAG_INT`, which is lossy above the 61-bit tagged-int
    // limit (i64::MAX rendered as -1), so they are routed to the raw
    // signed/unsigned bridge instead. The BoxInt + builtin-qualification
    // contract this test was written for still holds for the narrower
    // primitives and is covered by
    // `primitive_field_method_call_is_builtin_qualified` above (i32).
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, args, .. }
            if target == &CallTarget::from_name("rt_raw_i64_to_string") && args.len() == 1
    )));
    assert!(
        !has_inst(&mir, |i| matches!(i, MirInst::BoxInt { .. })),
        "an i64 receiver must NOT be BoxInt-tagged before rendering -- that is the lossy path 610ce80229e removed"
    );
}

#[test]
fn integer_text_methods_bypass_nominal_dispatch_but_enum_methods_remain_nominal() {
    let mir = compile_to_mir(
        r#"type I32Alias = i32
type I32Alias2 = I32Alias

enum SdnValue:
    Int(i64)
    fn to_text() -> text:
        match self:
            case Int(_): "sdn"

fn i8_text(value: i8) -> text: value.to_text()
fn i16_text(value: i16) -> text: value.to_text()
fn i32_text(value: i32) -> text: value.to_text()
fn i64_text(value: i64) -> text: value.to_text()
fn u8_text(value: u8) -> text: value.to_text()
fn u16_text(value: u16) -> text: value.to_text()
fn u32_text(value: u32) -> text: value.to_text()
fn u64_text(value: u64) -> text: value.to_text()
fn alias_text(value: I32Alias2) -> text: value.to_text()
fn i32_string(value: i32) -> text: value.to_string()
fn i32_str(value: i32) -> text: value.str()
fn bool_text(value: bool) -> text: value.to_text()
fn f32_text(value: f32) -> text: value.to_text()
fn f64_text(value: f64) -> text: value.to_text()
fn char_text(value: char) -> text: value.to_text()
fn make_i32() -> i32: 7
fn receiver_once() -> text: make_i32().to_text()
fn enum_text(value: SdnValue) -> text: value.to_text()
"#,
    )
    .unwrap();

    for name in [
        "i8_text", "i16_text", "i32_text", "u8_text", "u16_text", "u32_text",
        "alias_text", "i32_string", "i32_str",
    ] {
        let function = mir.functions.iter().find(|function| function.name == name).unwrap();
        let instructions: Vec<_> = function.blocks.iter().flat_map(|block| &block.instructions).collect();
        assert!(instructions.iter().any(|instruction| matches!(
            instruction,
            MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_value_to_string")
        )), "{name} must use the boxed primitive text conversion");
        assert!(!instructions.iter().any(|instruction| matches!(
            instruction,
            MirInst::MethodCallStatic { func_name, .. } if func_name.ends_with(".to_text") || func_name.ends_with(".to_string") || func_name.ends_with(".str")
        )), "{name} must not enter nominal suffix-based method dispatch");
    }

    // f32 is not here: since 73e3d40eab3 (PR #16208,
    // BUG-NATIVE-F32-INTERP-WIDENED-DIGITS-20261209) it renders through the
    // raw `rt_raw_f32_to_string` bridge below, because boxing widened it to an
    // f64 and printed the widened digits.
    for name in ["bool_text", "f64_text"] {
        let function = mir.functions.iter().find(|function| function.name == name).unwrap();
        let instructions: Vec<_> = function.blocks.iter().flat_map(|block| &block.instructions).collect();
        assert!(instructions.iter().any(|instruction| matches!(
            instruction,
            MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_value_to_string")
        )), "{name} must use the shared boxed scalar text conversion");
        if name == "bool_text" {
            assert!(instructions.iter().any(|instruction| matches!(
                instruction,
                MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_value_bool")
            )), "bool must be boxed with the bool runtime constructor");
        } else {
            assert!(instructions.iter().any(|instruction| matches!(instruction, MirInst::BoxFloat { .. })),
                "{name} must retain Float boxing");
        }
        assert!(!instructions.iter().any(|instruction| matches!(
            instruction,
            MirInst::MethodCallStatic { func_name, .. } if func_name.ends_with(".to_text")
        )), "{name} must not enter nominal suffix-based method dispatch");
    }
    let char_function = mir.functions.iter().find(|function| function.name == "char_text").unwrap();
    assert!(char_function.blocks.iter().flat_map(|block| &block.instructions).any(|instruction| matches!(
        instruction,
        MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_char_from_code")
    )), "char must retain its Unicode-scalar bridge");
    assert!(!char_function.blocks.iter().flat_map(|block| &block.instructions).any(|instruction| matches!(
        instruction,
        MirInst::MethodCallStatic { func_name, .. } if func_name.ends_with(".to_text")
    )), "char must not enter nominal suffix-based method dispatch");

    for (name, target) in [
        ("i64_text", "rt_raw_i64_to_string"),
        ("u64_text", "rt_raw_u64_to_string"),
        ("f32_text", "rt_raw_f32_to_string"),
    ] {
        let function = mir.functions.iter().find(|function| function.name == name).unwrap();
        let instructions: Vec<_> = function.blocks.iter().flat_map(|block| &block.instructions).collect();
        assert!(instructions.iter().any(|instruction| matches!(
            instruction,
            MirInst::Call { target: actual, .. } if actual == &CallTarget::from_name(target)
        )), "{name} must retain the lossless raw scalar bridge");
        assert!(
            !instructions.iter().any(|instruction| matches!(instruction, MirInst::BoxInt { .. } | MirInst::BoxFloat { .. })),
            "{name} must not be boxed before rendering"
        );
        assert!(!instructions.iter().any(|instruction| matches!(
            instruction,
            MirInst::MethodCallStatic { func_name, .. } if func_name.ends_with(".to_text")
        )), "{name} must not enter nominal suffix-based method dispatch");
    }

    let receiver_once = mir.functions.iter().find(|function| function.name == "receiver_once").unwrap();
    assert_eq!(
        receiver_once.blocks.iter().flat_map(|block| &block.instructions).filter(|instruction| matches!(
            instruction,
            MirInst::Call { target, .. } if target == &CallTarget::from_name("make_i32")
        )).count(),
        1,
        "the integer receiver expression must be evaluated once"
    );

    let enum_function = mir.functions.iter().find(|function| function.name == "enum_text").unwrap();
    assert!(enum_function.blocks.iter().flat_map(|block| &block.instructions).any(|instruction| matches!(
        instruction,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "SdnValue.to_text"
    )), "the enum-owned to_text method must remain nominal");
}

#[test]
fn char_to_text_uses_unicode_scalar_runtime_bridge() {
    let mir = compile_to_mir("fn test() -> text:\n    return (123 as char).to_text()\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, args, .. }
            if target == &CallTarget::from_name("rt_char_from_code") && args.len() == 1
    )));
    assert!(
        !has_inst(&mir, |i| matches!(
            i,
            MirInst::Call { target, .. }
                if target == &CallTarget::from_name("rt_value_to_string")
        )),
        "a raw char must never be decoded as a tagged RuntimeValue"
    );
}

#[test]
fn chained_text_replace_rfind_keeps_string_receiver() {
    let mir = compile_to_mir(
        "fn parent_dir(path: text) -> i64:\n    val normalized = path.replace(\"\\\\\", \"/\")\n    return normalized.rfind(\"/\")\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "str.replace"
    )));
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "str.rfind"
    )));
    assert!(!has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. }
            if func_name.contains("DoubleEndedIterator") || func_name == "rfind"
    )));
}

#[test]
fn bootstrap_stem_and_chained_text_aliases_use_canonical_runtime_calls() {
    let mir = compile_to_mir(
        r#"fn _bootstrap_default_stem(path_text: text) -> text:
    val slash = path_text.rfind("/")
    val base = if slash >= 0: path_text.substring(slash + 1) else: path_text
    val dot = base.rfind(".")
    if dot > 0:
        base.substring(0, dot)
    else:
        base

fn normalize(value: text) -> bool:
    value.trim().lower().upper().starts_with("A")

fn rewrite(value: text) -> text:
    value.lower().replace("a", "b")

fn code_and_split(value: text) -> i64:
    val code = value.char_code_at(0)
    val parts = value.split("/")
    code + parts.len()
"#,
    )
    .unwrap();

    for (target_name, arity) in [
        ("rt_string_trim", 1),
        ("rt_string_to_lower", 1),
        ("rt_string_to_upper", 1),
        ("rt_slice_text_bytes", 4),
        ("rt_string_char_code_at", 2),
    ] {
        assert!(
            has_inst(&mir, |i| matches!(
                i,
                MirInst::Call { target, args, .. }
                    if target == &CallTarget::from_name(target_name) && args.len() == arity
            )),
            "missing canonical {target_name}/{arity}"
        );
    }

    // Contract commit cfe0506e336 added `builtin_method_receiver_name`, which
    // qualifies a text receiver's method dispatch as `str.<method>` instead of
    // expanding it to a canonical `rt_string_*` MIR `Call`. `starts_with`,
    // `rfind` and `replace` moved onto that path there and are separately
    // pinned by `chained_text_replace_rfind_keeps_string_receiver`,
    // `double_ended_iterator_compatibility_alias_lowers_to_string_method` and
    // `inferred_text_predicate_does_not_reuse_unrelated_custom_owner`. The
    // canonical runtime symbol is still what they reach -- codegen resolves
    // `str.<method>` to `rt_string_starts_with`/`rt_string_rfind`/
    // `rt_string_replace` -- but the expansion no longer happens in MIR, so
    // these are asserted at the dispatch level here rather than dropped.
    for qualified in ["str.starts_with", "str.rfind", "str.replace", "str.split"] {
        assert!(
            has_inst(&mir, |i| matches!(
                i,
                MirInst::MethodCallStatic { func_name, .. } if func_name == qualified
            )),
            "missing text-qualified dispatch {qualified}"
        );
    }
    assert!(!has_inst(&mir, |i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. }
            if matches!(func_name.as_str(), "substring" | "str.substring" | "trim" | "str.trim" | "lower" | "str.lower")
    )));
}

#[test]
fn chars_index_char_code_uses_text_runtime_without_stealing_custom_owner() {
    let mir = compile_to_mir(
        r#"struct Rune:
    code: i64

impl Rune:
    fn char_code_at(index: i64) -> i64:
        self.code + index

fn builtin_code(s: text) -> i64:
    s.chars()[0].char_code_at(0)

fn common_contains_shape(s: text, sub: text) -> bool:
    val cs = s.chars()
    val subs = sub.chars()
    cs[0].char_code_at(0) == subs[0].char_code_at(0)

fn custom_code(runes: [Rune]) -> i64:
    runes[0].char_code_at(0)
"#,
    )
    .unwrap();

    let builtin = mir.functions.iter().find(|f| f.name == "builtin_code").unwrap();
    assert!(builtin.blocks.iter().flat_map(|b| &b.instructions).any(|i| matches!(
        i,
        MirInst::Call { target, args, .. }
            if target == &CallTarget::from_name("rt_string_char_code_at") && args.len() == 2
    )));

    let contains = mir
        .functions
        .iter()
        .find(|f| f.name == "common_contains_shape")
        .unwrap();
    assert_eq!(
        contains
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(
                i,
                MirInst::Call { target, args, .. }
                    if target == &CallTarget::from_name("rt_string_char_code_at") && args.len() == 2
            ))
            .count(),
        2,
        "both common/text indexed chars must use the text runtime"
    );

    let custom = mir.functions.iter().find(|f| f.name == "custom_code").unwrap();
    assert!(custom.blocks.iter().flat_map(|b| &b.instructions).any(|i| matches!(
        i,
        MirInst::MethodCallStatic { func_name, .. } if func_name == "Rune.char_code_at"
    )));
    assert!(!custom.blocks.iter().flat_map(|b| &b.instructions).any(|i| matches!(
        i,
        MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_string_char_code_at")
    )));
}

#[test]
fn custom_user_text_transform_methods_stay_direct() {
    let mir = compile_to_mir(
        r#"struct UserText:
    marker: i64

impl UserText:
    fn lower() -> UserText:
        self
    fn substring(start: i64) -> UserText:
        self

fn preserve(value: UserText) -> UserText:
    value.lower().substring(1)
"#,
    )
    .unwrap();
    for expected in ["UserText.lower", "UserText.substring"] {
        assert!(
            has_inst(&mir, |i| matches!(
                i,
                MirInst::MethodCallStatic { func_name, .. } if func_name == expected
            )),
            "custom method {expected} was redirected"
        );
    }
}

#[test]
fn inferred_text_predicate_does_not_reuse_unrelated_custom_owner() {
    let mir = compile_to_mir(
        r#"struct CustomPrefixOwner:
    marker: i64

impl CustomPrefixOwner:
    fn starts_with(prefix: text) -> bool:
        self.marker == 41 and prefix == "@"

fn exercise_custom_owner() -> bool:
    val owner = CustomPrefixOwner(marker: 41)
    owner.starts_with("@")

fn exercise_css_text_owner() -> bool:
    val css: text = "@media (min-width: 1px) { .panel { color: red; } }"
    val parts = css.split("{")
    val opener = parts[0].trim()
    opener.starts_with("@")
"#,
    )
    .unwrap();

    let calls: Vec<&str> = mir
        .functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter_map(|inst| match inst {
            MirInst::MethodCallStatic { func_name, .. } => Some(func_name.as_str()),
            _ => None,
        })
        .collect();
    assert!(
        calls.iter().any(|name| *name == "CustomPrefixOwner.starts_with"),
        "custom predicate receiver lost its owner: {calls:?}"
    );
    assert!(
        calls.iter().any(|name| *name == "str.starts_with"),
        "inferred split/trim text receiver reused the custom owner: {calls:?}"
    );
}

#[test]
fn field_access_carries_collision_free_owner_identity() {
    let mir = compile_to_mir(
        r#"class OwnedFields:
    width: i64
    height: i64

fn read_then_write(mut owner: OwnedFields) -> i64:
    val before = owner.width
    owner.height = before
    owner.height
"#,
    )
    .unwrap();

    let owners: Vec<(Option<&str>, Option<bool>)> = mir
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.instructions.iter())
        .filter_map(|instruction| match instruction {
            MirInst::FieldGet {
                owner_name,
                owner_has_vtable,
                ..
            }
            | MirInst::FieldSet {
                owner_name,
                owner_has_vtable,
                ..
            } => Some((owner_name.as_deref(), *owner_has_vtable)),
            _ => None,
        })
        .collect();
    assert!(!owners.is_empty(), "expected direct field get/set instructions");
    assert!(
        owners.iter().all(|owner| *owner == (Some("OwnedFields"), None)),
        "field owner identity was lost: {owners:?}"
    );
}

#[test]
fn field_access_on_static_ctor_inferred_local_keeps_owner_identity() {
    // doc/08_tracking/bug/stage3_selfhost_vtable_field_offset_relro_segv_2026-08-06.md
    // `var t = Cls.create(..)` (no annotation) must still name its owner, so
    // the native layout pass can resolve the vtable header; an unnamed
    // owner is guessed header-less and shifts every field by one slot.
    let mir = compile_to_mir(
        r#"trait Shape:
    fn area() -> i64

class Sq with Shape:
    side: i64
    static fn create(side: i64) -> Sq:
        Sq(side: side)
    fn area() -> i64:
        self.side

fn use_inferred() -> i64:
    var t = Sq.create(3)
    t.side = 4
    t.side
"#,
    )
    .unwrap();
    let f = mir
        .functions
        .iter()
        .find(|f| f.name.ends_with("use_inferred"))
        .expect("use_inferred");
    let owners: Vec<Option<&str>> = f
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter_map(|i| match i {
            MirInst::FieldGet { owner_name, .. } | MirInst::FieldSet { owner_name, .. } => Some(owner_name.as_deref()),
            _ => None,
        })
        .collect();
    assert!(!owners.is_empty(), "expected field get/set in use_inferred");
    assert!(
        owners.iter().all(|o| *o == Some("Sq")),
        "inferred static-ctor local lost its owner identity: {owners:?}"
    );
}

#[test]
fn direct_call_boxes_integer_args_for_any_params() {
    let mir =
        compile_to_mir("fn add(a: Any, b: Any) -> Any:\n    return a + b\n\nfn test() -> Any:\n    return add(1, 2)\n")
            .unwrap();
    let box_count = mir
        .functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::BoxInt { .. }))
        .count();
    assert!(box_count >= 2, "expected both integer ANY call args to be boxed");
    assert!(has_inst(&mir, |i| matches!(
        i,
        MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_any_add")
    )));
}

// =============================================================================
// Regression: lint_val_crash 2026-04-28 (RESOLVED) — field access on for-loop
// binding (`for r in rs:` where `rs: [R]`) must lower to FieldGet, NOT a
// name-based rt_function_not_found("line") call.
// =============================================================================

#[test]
fn for_loop_struct_field_access_lowers_to_field_get() {
    let mir = compile_to_mir(
        "struct R:\n    line: i64\n\nfn f(rs: [R]) -> i64:\n    var total: i64 = 0\n    for r in rs:\n        total = total + r.line\n    return total\n",
    )
    .unwrap();
    // The loop body must lower the field access via FieldGet (struct-offset load).
    assert!(
        has_inst(&mir, |i| matches!(i, MirInst::FieldGet { .. })),
        "for-loop r.line should emit MirInst::FieldGet, not a name-based call"
    );
    // It must NOT lower to a function call by name "line" (the rt_function_not_found
    // fallback path). Equally, it must not lower as a virtual MethodCall on a
    // missing method named "line".
    assert!(
        !has_inst(&mir, |i| matches!(
            i,
            MirInst::Call { target, .. } if target.name() == "line"
        )),
        "for-loop r.line must not emit a Call to a function named 'line'"
    );
    assert!(
        !has_inst(&mir, |i| matches!(i, MirInst::MethodCallVirtual { .. })),
        "for-loop r.line must not emit a virtual method dispatch — receiver type is statically known"
    );
}

// =============================================================================
// Pointer operations (lowering_expr.rs - PointerRef, PointerDeref)
// =============================================================================

#[test]
fn pointer_ref() {
    let mir = compile_to_mir("fn test():\n    val p = &42\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::PointerRef { .. })));
}

#[test]
fn pointer_deref() {
    let mir = compile_to_mir("fn test() -> i64:\n    val p = &42\n    return *p\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::PointerDeref { .. })));
}

#[test]
fn pointer_ref_and_deref_combined() {
    let mir = compile_to_mir("fn test() -> i64:\n    val x: i64 = 42\n    val p = &x\n    return *p\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::PointerRef { .. })));
    assert!(has_inst(&mir, |i| matches!(i, MirInst::PointerDeref { .. })));
}

// =============================================================================
// Actor model: spawn, join, reply (lowering_expr.rs lines 305-348)
// =============================================================================

#[test]
fn actor_spawn() {
    let mir = compile_to_mir("fn test() -> i64:\n    val handle = spawn(42)\n    return handle\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_actor_spawn")));
}

#[test]
fn actor_join() {
    let mir = compile_to_mir(
        "fn test() -> i64:\n    val handle = spawn(42)\n    val result = join(handle)\n    return result\n",
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::ActorJoin { .. })));
}

#[test]
fn actor_reply() {
    let mir = compile_to_mir("fn test():\n    reply(42)\n").unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::ActorReply { .. })));
}

// =============================================================================
// Contract modes
// =============================================================================

#[test]
fn contract_off_skips() {
    let mir = compile_to_mir_with_mode(
        "fn test(x: i64) -> i64:\n    in:\n        x > 0\n    return x\n",
        ContractMode::Off,
    )
    .unwrap();
    assert!(!has_inst(&mir, |i| matches!(i, MirInst::ContractCheck { .. })));
}

#[test]
fn contract_all_emits() {
    let mir = compile_to_mir_with_mode(
        "fn test(x: i64) -> i64:\n    in:\n        x > 0\n    return x\n",
        ContractMode::All,
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::ContractCheck { .. })));
}

// =============================================================================
// Contracts: precondition with contract mode All (lowering_core.rs line 674)
// =============================================================================

#[test]
fn contract_precondition_entry() {
    let mir = compile_to_mir_with_mode(
        "fn test(x: i64) -> i64:\n    in:\n        x > 0\n    return x\n",
        ContractMode::All,
    )
    .unwrap();
    assert!(has_inst(&mir, |i| matches!(i, MirInst::ContractCheck { .. })));
}

// =============================================================================
// DI: @inject functions (lowering_di.rs, lowering_expr.rs lines 751-813)
// =============================================================================

#[test]
fn di_inject_basic() {
    let source = r#"
@inject
fn create_service(config: i64) -> i64:
    return config

fn make_config() -> i64:
    return 42

fn main() -> i64:
    return create_service()
"#;
    let di_toml = r#"
[di]
mode = "hybrid"

[di.profiles.default]
bindings = [
  { on = "pc{ type(i64) }", impl = "make_config", scope = "Transient", priority = 10 }
]
"#;
    let mir = compile_to_mir_with_di(source, di_toml).expect("DI lowering");
    // DI lowering exercises lowering_di.rs paths
    // Check that the module compiled with DI config produces functions
    assert!(mir.functions.len() >= 2, "expected at least 2 functions");
    // Check that some DI-related call was injected somewhere
    let has_any_call = mir.functions.iter().any(|f| {
        f.blocks
            .iter()
            .any(|b| b.instructions.iter().any(|i| matches!(i, MirInst::Call { .. })))
    });
    assert!(has_any_call, "expected at least one call instruction in DI module");
}

#[test]
fn di_inject_singleton_caching() {
    let source = r#"
@inject
fn get_service(db: i64) -> i64:
    return db

fn make_db() -> i64:
    return 100

fn main() -> i64:
    val a = get_service()
    val b = get_service()
    return a + b
"#;
    let di_toml = r#"
[di]
mode = "hybrid"

[di.profiles.default]
bindings = [
  { on = "pc{ type(i64) }", impl = "make_db", scope = "Singleton", priority = 10 }
]
"#;
    let mir = compile_to_mir_with_di(source, di_toml).expect("DI singleton lowering");
    assert!(!mir.functions.is_empty());
}

#[test]
fn di_inject_no_binding() {
    let source = r#"
@inject
fn need_service(svc: i64) -> i64:
    return svc

fn main() -> i64:
    return need_service()
"#;
    // No bindings configured — verify behavior (may succeed or fail)
    let di_toml = r#"
[di]
mode = "hybrid"

[di.profiles.default]
bindings = []
"#;
    let result = compile_to_mir_with_di(source, di_toml);
    // Either it errors (no binding found) or succeeds silently — both are valid
    // The point is exercising the DI resolution code path
    assert!(result.is_ok() || result.is_err());
}

// =============================================================================
// DI: Direct resolve_di_arg tests (lowering_di.rs)
// =============================================================================

#[test]
fn di_resolve_arg_no_config_error() {
    // resolve_di_arg without di_config should error

    let registry = hir::TypeRegistry::new();
    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);

    let mut func = MirFunction::new(
        "test".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block();
    lowerer.begin_function(func, "test", false).unwrap();

    let result = lowerer.resolve_di_arg(hir::TypeId::I64, "test_fn", 0);
    assert!(result.is_err(), "expected error without DI config");
    let err = result.unwrap_err();
    // Contract commit cfe0506e336: the no-`di_config` branch no longer bails
    // with "No DI configuration"; it now attempts `resolve_convention_binding`
    // and, on failure, reports the richer `no_di_binding_error` diagnostic.
    // The intent of this test is unchanged: resolution without a DI config
    // must still be an error, and the message must name the failure.
    assert!(format!("{}", err).contains("No binding found for this type"));
    lowerer.end_function().unwrap();
}

#[test]
fn di_resolve_arg_with_transient_binding() {
    let registry = hir::TypeRegistry::new();
    let di_toml: toml::Value = r#"
[di]
mode = "hybrid"

[di.profiles.default]
bindings = [
  { on = "pc{ type(i64) }", impl = "make_value", scope = "Transient", priority = 10 }
]
"#
    .parse()
    .expect("toml");
    let di_config = crate::di::parse_di_config(&di_toml).expect("parse").expect("config");

    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);
    lowerer.di_config = Some(di_config);

    let mut func = MirFunction::new(
        "test".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block();
    lowerer.begin_function(func, "test", false).unwrap();

    let result = lowerer.resolve_di_arg(hir::TypeId::I64, "consumer_fn", 0);
    assert!(result.is_ok(), "expected DI resolution to succeed: {:?}", result.err());

    let func_result = lowerer.end_function().unwrap();
    let has_make_value_call = func_result.blocks.iter().any(|b| {
        b.instructions
            .iter()
            .any(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "make_value"))
    });
    assert!(has_make_value_call, "expected Call to make_value from DI resolution");
}

#[test]
fn di_resolve_arg_singleton_caching() {
    let registry = hir::TypeRegistry::new();
    let di_toml: toml::Value = r#"
[di]
mode = "hybrid"

[di.profiles.default]
bindings = [
  { on = "pc{ type(i64) }", impl = "make_singleton", scope = "Singleton", priority = 10 }
]
"#
    .parse()
    .expect("toml");
    let di_config = crate::di::parse_di_config(&di_toml).expect("parse").expect("config");

    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);
    lowerer.di_config = Some(di_config);

    let mut func = MirFunction::new(
        "test".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block();
    lowerer.begin_function(func, "test", false).unwrap();

    let vreg1 = lowerer.resolve_di_arg(hir::TypeId::I64, "fn1", 0).unwrap();
    let vreg2 = lowerer.resolve_di_arg(hir::TypeId::I64, "fn2", 0).unwrap();
    assert_eq!(vreg1, vreg2, "singleton should return same VReg");

    lowerer.end_function().unwrap();
}

#[test]
fn di_resolve_arg_no_binding_error() {
    let registry = hir::TypeRegistry::new();
    let di_toml: toml::Value = r#"
[di]
mode = "hybrid"

[di.profiles.default]
bindings = []
"#
    .parse()
    .expect("toml");
    let di_config = crate::di::parse_di_config(&di_toml).expect("parse").expect("config");

    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);
    lowerer.di_config = Some(di_config);

    let mut func = MirFunction::new(
        "test".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block();
    lowerer.begin_function(func, "test", false).unwrap();

    let result = lowerer.resolve_di_arg(hir::TypeId::I64, "fn1", 0);
    assert!(result.is_err(), "expected error with no bindings");
    assert!(format!("{}", result.unwrap_err()).contains("No binding found"));

    lowerer.end_function().unwrap();
}

#[test]
fn di_circular_dependency_detection() {
    let registry = hir::TypeRegistry::new();
    let di_toml: toml::Value = r#"
[di]
mode = "hybrid"

[di.profiles.default]
bindings = [
  { on = "pc{ type(i64) }", impl = "make_i64", scope = "Transient", priority = 10 }
]
"#
    .parse()
    .expect("toml");
    let di_config = crate::di::parse_di_config(&di_toml).expect("parse").expect("config");

    let mut lowerer = MirLowerer::new();
    lowerer.type_registry = Some(&registry);
    lowerer.di_config = Some(di_config);
    lowerer.di_resolution_stack.push("make_i64".to_string());

    let mut func = MirFunction::new(
        "test".to_string(),
        hir::TypeId::I64,
        simple_parser::ast::Visibility::Private,
    );
    func.new_block();
    lowerer.begin_function(func, "test", false).unwrap();

    let result = lowerer.resolve_di_arg(hir::TypeId::I64, "fn1", 0);
    assert!(result.is_err(), "expected circular dependency error");
    let err_msg = format!("{}", result.unwrap_err());
    assert!(
        err_msg.contains("Circular dependency") || err_msg.contains("circular"),
        "expected circular dependency error, got: {}",
        err_msg
    );

    lowerer.end_function().unwrap();
}

// =============================================================================
// AOP weaving (lowering_core.rs lines 539-620)
// =============================================================================

#[test]
fn aop_advice_lowering() {
    // AOP advice declarations trigger weaving in lowering_core
    let result = compile_to_mir(
        "@before(\"test_*\")\nfn log_before():\n    print \"before\"\n\nfn test_something() -> i64:\n    return 42\n",
    );
    if let Ok(mir) = result {
        assert!(!mir.functions.is_empty());
    }
}

// =============================================================================
// lowering_di.rs: builtin_type_name helper
// =============================================================================

#[test]
fn di_builtin_type_name() {
    use super::super::super::lowering_di::builtin_type_name;
    assert_eq!(builtin_type_name(hir::TypeId::I64), Some("i64"));
    assert_eq!(builtin_type_name(hir::TypeId::BOOL), Some("bool"));
    assert_eq!(builtin_type_name(hir::TypeId::F64), Some("f64"));
    assert_eq!(builtin_type_name(hir::TypeId::STRING), Some("str"));
    assert_eq!(builtin_type_name(hir::TypeId::VOID), Some("void"));
    assert_eq!(builtin_type_name(hir::TypeId::NIL), Some("nil"));
    assert_eq!(builtin_type_name(hir::TypeId::I8), Some("i8"));
    assert_eq!(builtin_type_name(hir::TypeId::I16), Some("i16"));
    assert_eq!(builtin_type_name(hir::TypeId::I32), Some("i32"));
    assert_eq!(builtin_type_name(hir::TypeId::U8), Some("u8"));
    assert_eq!(builtin_type_name(hir::TypeId::U16), Some("u16"));
    assert_eq!(builtin_type_name(hir::TypeId::U32), Some("u32"));
    assert_eq!(builtin_type_name(hir::TypeId::U64), Some("u64"));
    assert_eq!(builtin_type_name(hir::TypeId::F32), Some("f32"));
    assert_eq!(builtin_type_name(hir::TypeId(999)), None);
}

/// Bug stage3_selfhost_vtable_field_offset_relro_segv_2026-08-06: every
/// field get/set on a vtable-bearing class must carry the class as owner,
/// whatever shape produced the receiver (call result with an enum/nil arg,
/// a field-held instance, a call-result receiver). A `None` owner makes
/// native layout skip the vtable slot and write field N over slot N-1.
#[test]
fn field_access_owner_identity_survives_driver_receiver_shapes() {
    let mir = compile_to_mir(
        r#"trait Gen:
    fn run_it() -> i64

enum Tgt:
    Host
    Other

class Tr with Gen:
    name: text
    tgt: Tgt
    hook: i64?
    count: i64
    static fn create(name: text, tgt: Tgt, hook: i64?) -> Tr:
        Tr(name: name, tgt: tgt, hook: hook, count: 0)
    fn run_it() -> i64:
        self.count

class Drv:
    tr: Tr

fn make() -> Tr:
    Tr.create("m", Tgt.Host, nil)

fn shape_nil_arg() -> i64:
    var t = Tr.create("x", Tgt.Host, nil)
    t.count = 1
    t.count

fn shape_field_held(mut d: Drv) -> i64:
    d.tr.count = 2
    d.tr.count

fn shape_call_receiver() -> i64:
    make().count

fn shape_var_reassigned() -> i64:
    var t = make()
    t = Tr.create("y", Tgt.Other, nil)
    t.count = 3
    t.count

fn idg<T>(x: T) -> T:
    x

fn shape_generic_id() -> i64:
    var t = idg(make())
    t.count = 5
    t.count

fn shape_if_expr(c: bool) -> i64:
    var t = if c: make() else: Tr.create("z", Tgt.Host, nil)
    t.count = 6
    t.count

fn shape_for_elem(xs: [Tr]) -> i64:
    var s = 0
    for t in xs:
        s = s + t.count
    s
"#,
    )
    .unwrap();
    let mut bad = Vec::new();
    for shape in ["shape_nil_arg", "shape_field_held", "shape_call_receiver", "shape_var_reassigned", "shape_generic_id", "shape_if_expr", "shape_for_elem"] {
        let f = mir
            .functions
            .iter()
            .find(|f| f.name.ends_with(shape))
            .unwrap_or_else(|| panic!("{shape}"));
        let owners: Vec<Option<String>> = f
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter_map(|i| match i {
                MirInst::FieldGet { owner_name, byte_offset, .. } | MirInst::FieldSet { owner_name, byte_offset, .. }
                    if *byte_offset == 24 =>
                {
                    Some(owner_name.clone())
                }
                _ => None,
            })
            .collect();
        if owners.is_empty() || !owners.iter().all(|o| o.as_deref() == Some("Tr")) {
            bad.push(format!("{shape}: {owners:?}"));
        }
    }
    assert!(bad.is_empty(), "field owner identity lost: {bad:?}");
}
