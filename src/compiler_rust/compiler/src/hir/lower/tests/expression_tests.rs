use super::super::super::types::*;
use super::super::*;
use super::{parse_and_lower, parse_and_lower_lenient};
use simple_parser::{Parser, Type};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

#[test]
fn test_lower_literals() {
    let module = parse_and_lower(
        "fn test() -> i64:\n    let a: i64 = 42\n    let b: f64 = 3.15\n    let c: bool = true\n    return a\n",
    )
    .unwrap();

    let func = &module.functions[0];
    assert_eq!(func.locals.len(), 3);
}

#[test]
fn range_calls_lower_to_canonical_runtime_symbol() {
    let module =
        parse_and_lower("fn one_arg():\n    val values = range(4)\n\nfn two_args():\n    val values = range(1, 4)\n")
            .unwrap();

    for (function_name, expected_start) in [("one_arg", 0), ("two_args", 1)] {
        let function = module
            .functions
            .iter()
            .find(|function| function.name == function_name)
            .expect(function_name);
        let value = function
            .body
            .iter()
            .find_map(|statement| match statement {
                HirStmt::Let { value: Some(value), .. } => Some(value),
                _ => None,
            })
            .expect("range value");
        match &value.kind {
            HirExprKind::BuiltinCall { name, args } => {
                assert_eq!(name, "rt_range");
                assert_eq!(args.len(), 2);
                assert!(matches!(args[0].kind, HirExprKind::Integer(value) if value == expected_start));
            }
            other => panic!("expected canonical range builtin, got {other:?}"),
        }
    }
}

#[test]
fn stepped_range_lowers_to_array_range() {
    let module = parse_and_lower("fn values():\n    return range(0, 10, 2)\n").unwrap();
    let returned = module.functions[0]
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Return(Some(expr)) => Some(expr),
            _ => None,
        })
        .unwrap();
    match &returned.kind {
        HirExprKind::BuiltinCall { name, args } => {
            assert_eq!(name, "rt_array_range");
            assert_eq!(args.len(), 3);
        }
        other => panic!("expected stepped range builtin, got {other:?}"),
    }
}

#[test]
fn panic_lowers_to_canonical_runtime_symbol() {
    let module = parse_and_lower("fn fail():\n    panic(\"boom\")\n").unwrap();
    let expression = module.functions[0]
        .body
        .iter()
        .find_map(|statement| match statement {
            HirStmt::Expr(expression) => Some(expression),
            _ => None,
        })
        .expect("panic expression");

    match &expression.kind {
        HirExprKind::BuiltinCall { name, args } => {
            assert_eq!(name, "rt_panic");
            assert_eq!(args.len(), 1);
            assert_eq!(expression.ty, TypeId::NIL);
        }
        other => panic!("expected canonical panic builtin, got {other:?}"),
    }
}

#[test]
fn shared_keyword_local_read_does_not_become_global_variant() {
    let module = parse_and_lower("fn value() -> i64:\n    val shared = 1\n    return shared\n").unwrap();
    let function = &module.functions[0];
    assert!(function.locals.iter().any(|local| local.name == "shared"));
    assert!(!format!("{module:?}").contains("Global(\"Shared\")"));
}

#[test]
fn bare_dict_annotation_lowers_as_dynamic_container() {
    let module = parse_and_lower("fn size(values: Dict) -> i64:\n    return 0\n").unwrap();
    assert_eq!(module.functions[0].params[0].ty, TypeId::ANY);
}

#[test]
fn length_alias_is_i64_for_string_array_dict_and_reassigned_string() {
    let module = parse_and_lower(
        r#"fn string_length() -> i64:
    val value = "abc"
    return value.length()

fn array_length() -> i64:
    val value = [1, 2, 3]
    return value.length()

fn dict_length() -> i64:
    val value = {"a": 1, "b": 2}
    return value.length()

fn flow_length(flag: bool) -> i64:
    var value = "aa"
    if flag:
        value = "bbbbb"
    var result = value.length()
    var i = 0
    while i < 1:
        value = "d"
        result = value.length()
        i = i + 1
    return result
"#,
    )
    .unwrap();

    for name in ["string_length", "array_length", "dict_length"] {
        let function = module.functions.iter().find(|f| f.name == name).expect(name);
        let expr = function
            .body
            .iter()
            .find_map(|stmt| match stmt {
                HirStmt::Return(Some(expr)) => Some(expr),
                _ => None,
            })
            .unwrap_or_else(|| panic!("expected {name} to return its length expression"));
        assert_eq!(expr.ty, TypeId::I64, "{name} .length() must infer i64");
        assert!(
            matches!(&expr.kind, HirExprKind::MethodCall { method, .. } if method == "length"),
            "{name} must retain the length method call"
        );
    }

    let flow = module
        .functions
        .iter()
        .find(|f| f.name == "flow_length")
        .expect("flow_length");
    let initial_length = flow
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Let {
                value: Some(value),
                ..
            } if matches!(&value.kind, HirExprKind::MethodCall { method, .. } if method == "length") => Some(value),
            _ => None,
        })
        .expect("expected result length initializer after the if block");
    assert_eq!(initial_length.ty, TypeId::I64);

    let body = flow
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::While { body, .. } => Some(body),
            _ => None,
        })
        .expect("expected flow_length while loop");
    let loop_length = body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Assign { value, .. }
                if matches!(&value.kind, HirExprKind::MethodCall { method, .. } if method == "length") =>
            {
                Some(value)
            }
            _ => None,
        })
        .expect("expected .length() assignment in loop");
    assert_eq!(loop_length.ty, TypeId::I64);
}

// Regression for seed_bytes_u8_boxtag_2026-07-17:
// `.bytes()` was missing from the string-methods return-type table in
// `lower_builtin_method_call` (the same table `.length()` was missing an
// alias from above), so `s.bytes()` inferred `TypeId::ANY` instead of an
// `[i64]` array. That wrong static type meant `byte_arr[i]` never received
// the `UnboxInt` MIR instruction gated on a known int element type
// (mir/lower/lowering_expr_struct.rs `needs_int_unbox`), so each element
// stayed a raw tagged `RuntimeValue` (`(v << 3) | TAG_INT`) that the
// Cranelift JIT's relational ops (`<`, `<=`, `>`, `>=`) and arithmetic
// (`+`, `-`) then treated as an already-unboxed i64 — corrupting results.
// See doc/08_tracking/bug/seed_interp_bytes_u8_relational_boxtag_shift_2026-07-17.md.
#[test]
fn bytes_method_infers_i64_array_seed_bytes_u8_boxtag_2026_07_17() {
    let module = parse_and_lower(
        r#"fn first_byte() -> i64:
    val s = "abc"
    val byte_arr = s.bytes()
    return byte_arr[0]
"#,
    )
    .unwrap();

    let func = module
        .functions
        .iter()
        .find(|f| f.name == "first_byte")
        .expect("first_byte");

    // The `.bytes()` call itself must be typed as an array of i64, not ANY.
    let bytes_call_ty = func
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Let {
                value: Some(value), ..
            } if matches!(&value.kind, HirExprKind::MethodCall { method, .. } if method == "bytes") => {
                Some(value.ty)
            }
            _ => None,
        })
        .expect("expected byte_arr = s.bytes() initializer");
    match module.types.get(bytes_call_ty) {
        Some(HirType::Array { element, .. }) => {
            assert_eq!(*element, TypeId::I64, ".bytes() element type must be i64, not ANY");
        }
        other => panic!(".bytes() must infer an Array(i64) type, got {other:?}"),
    }

    // The indexed element `byte_arr[0]` must itself resolve to i64 so the
    // MIR array-index lowering emits `UnboxInt` instead of leaving the
    // element as a raw tagged RuntimeValue.
    let index_ty = func
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Return(Some(expr)) => Some(expr.ty),
            _ => None,
        })
        .expect("expected return byte_arr[0]");
    assert_eq!(index_ty, TypeId::I64, "byte_arr[0] must infer i64, not ANY");
}

fn assert_string_array(module: &HirModule, ty: TypeId, context: &str) {
    match module.types.get(ty) {
        Some(HirType::Array { element, size }) => {
            assert_eq!(*element, TypeId::STRING, "{context} element type must be String");
            assert_eq!(*size, None, "{context} must remain dynamically sized");
        }
        other => panic!("{context} must infer Array(String, None), got {other:?}"),
    }
}

#[test]
fn chars_method_infers_dynamic_string_array_and_indexed_string() {
    let module = parse_and_lower(
        r#"fn first_code(s: text) -> i64:
    val chars = s.chars()
    return chars[0].char_code_at(0)
"#,
    )
    .unwrap();
    let function = module.functions.iter().find(|f| f.name == "first_code").unwrap();
    let chars_call = function
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Let { value: Some(value), .. }
                if matches!(&value.kind, HirExprKind::MethodCall { method, .. } if method == "chars") =>
            {
                Some(value)
            }
            _ => None,
        })
        .expect("chars initializer");
    assert_string_array(&module, chars_call.ty, "text.chars()");

    let returned = function
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Return(Some(value)) => Some(value),
            _ => None,
        })
        .expect("char_code_at return");
    let HirExprKind::MethodCall { receiver, method, .. } = &returned.kind else {
        panic!("expected char_code_at call, got {:?}", returned.kind);
    };
    assert_eq!(method, "char_code_at");
    assert_eq!(receiver.ty, TypeId::STRING, "chars()[0] must be a String receiver");
    assert_eq!(returned.ty, TypeId::I64);
}

#[test]
fn chars_common_text_contains_shape_types_both_calls_as_string_arrays() {
    let module = parse_and_lower(
        r#"fn contains_shape(s: text, sub: text) -> bool:
    val cs = s.chars()
    val subs = sub.chars()
    return cs[0].char_code_at(0) == subs[0].char_code_at(0)
"#,
    )
    .unwrap();
    let function = module.functions.iter().find(|f| f.name == "contains_shape").unwrap();
    let chars_types: Vec<TypeId> = function
        .body
        .iter()
        .filter_map(|stmt| match stmt {
            HirStmt::Let { value: Some(value), .. }
                if matches!(&value.kind, HirExprKind::MethodCall { method, .. } if method == "chars") =>
            {
                Some(value.ty)
            }
            _ => None,
        })
        .collect();
    assert_eq!(
        chars_types.len(),
        2,
        "common/text contains shape must retain both chars calls"
    );
    for ty in chars_types {
        assert_string_array(&module, ty, "contains chars call");
    }
}

#[test]
fn impl_text_self_chars_index_remains_a_string_receiver() {
    let module = parse_and_lower(
        r#"impl text:
    fn first_code() -> i64:
        return self.chars()[0].char_code_at(0)
"#,
    )
    .unwrap();
    // Plain impls lower their methods directly; `module.impls` is vtable
    // metadata and is populated only for trait impls.
    let function = module
        .functions
        .iter()
        .find(|function| function.name == "text.first_code")
        .expect("impl text first_code method");
    let returned = function
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Return(Some(value)) => Some(value),
            _ => None,
        })
        .expect("impl text return");
    let HirExprKind::MethodCall { receiver, method, .. } = &returned.kind else {
        panic!("expected char_code_at call, got {:?}", returned.kind);
    };
    assert_eq!(method, "char_code_at");
    assert_eq!(receiver.ty, TypeId::STRING, "impl text self.chars()[0] must be String");
    assert_eq!(returned.ty, TypeId::I64);
}

#[test]
fn array_join_stays_a_static_string_builtin() {
    let module =
        parse_and_lower("fn joined() -> text:\n    val parts = [\"a\", \"b\"]\n    return parts.join(\"\")\n").unwrap();
    let returned = module.functions[0]
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Return(Some(expr)) => Some(expr),
            _ => None,
        })
        .expect("joined return");

    assert_eq!(returned.ty, TypeId::STRING);
    assert!(matches!(
        &returned.kind,
        HirExprKind::MethodCall {
            method,
            args,
            dispatch: DispatchMode::Static,
            ..
        } if method == "join" && args.len() == 1
    ));
}

#[test]
fn text_receiver_join_is_not_typed_as_unrelated_user_join_method() {
    // `Thread.join() -> i64?` (std.concurrent.thread) used to win the by-name
    // `.join` fallback, so `"/" + "/".join(parts)` was rejected as Add on an
    // unwrapped optional.
    let module = parse_and_lower(
        "class Thread:\n    handle: i64\n    fn join() -> i64?:\n        nil\n\nfn joined(parts: [text]) -> text:\n    return \"/\" + \"/\".join(parts)\n",
    )
    .expect("text-receiver join must lower");
    let joined = module
        .functions
        .iter()
        .find(|function| function.name == "joined")
        .expect("joined");
    let returned = joined
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Return(Some(expr)) => Some(expr),
            _ => None,
        })
        .expect("joined return");
    assert_eq!(returned.ty, TypeId::STRING);
}

#[test]
fn text_rfind_uses_string_method_lowering() {
    let module = parse_and_lower(
        r#"impl text:
    fn replace(old: text, new: text) -> text:
        return self

fn parent(path: text) -> i64:
    val normalized = path.replace("x", "/")
    return normalized.rfind("/")
"#,
    )
    .unwrap();
    let function = module.functions.iter().find(|f| f.name == "parent").expect("parent");
    let HirStmt::Return(Some(expr)) = &function.body[1] else {
        panic!("expected return expression");
    };
    assert!(
        matches!(&expr.kind, HirExprKind::MethodCall { dispatch: DispatchMode::Static, method, .. } if method == "rfind")
    );
}

#[test]
fn uppercase_string_is_empty_uses_string_method_lowering() {
    let module = parse_and_lower(
        r#"impl String:
    fn trim() -> String:
        return self

fn empty(value: String) -> bool:
    val trimmed = value.trim()
    return trimmed.is_empty()
"#,
    )
    .unwrap();
    let function = module.functions.iter().find(|f| f.name == "empty").expect("empty");
    let HirStmt::Return(Some(expr)) = &function.body[1] else {
        panic!("expected return expression");
    };
    assert!(
        matches!(&expr.kind, HirExprKind::MethodCall { dispatch: DispatchMode::Static, method, .. } if method == "is_empty")
    );
}

#[test]
fn builtin_type_name_shadowing_declarations_are_rejected() {
    let cases = [
        ("struct text:\n    data: i64\n", "struct", "text"),
        ("struct String:\n    data: i64\n", "struct", "String"),
        ("class i64:\n    v: i64\n", "class", "i64"),
        ("enum Option:\n    Some(i64)\n    None\n", "enum", "Option"),
        ("enum Result:\n    Ok(i64)\n    Err(text)\n", "enum", "Result"),
        ("trait Float:\n    fn zero() -> f64\n", "trait", "Float"),
        ("type Bool = bool\n", "type", "Bool"),
    ];
    for (src, kind, name) in cases {
        let err = parse_and_lower(src).expect_err(&format!("expected error for `{kind} {name}`"));
        let msg = err.to_string();
        assert!(
            msg.contains(kind) && msg.contains(name) && msg.contains("built-in type name"),
            "unexpected diagnostic for `{kind} {name}`: {msg}"
        );
    }
}

#[test]
fn canonical_stdlib_builtin_type_definitions_are_exempt() {
    use simple_parser::Parser;
    let cases = [
        ("src/compiler_rust/lib/std/src/core/option.spl", "enum Option<T>:\n    Some(T)\n    None\n"),
        ("src/compiler_rust/lib/std/src/core/result.spl", "enum Result<T, E>:\n    Ok(T)\n    Err(E)\n"),
        ("src/compiler_rust/lib/std/src/core/string_core.spl", "struct text:\n    len: i64\n"),
    ];
    for (path, src) in cases {
        let mut parser = Parser::new(src);
        let ast = parser.parse().expect("parse failed");
        let lowerer = Lowerer::with_module_resolver(
            crate::module_resolver::ModuleResolver::single_file(std::path::Path::new(path)),
            std::path::PathBuf::from(path),
        );
        lowerer.lower_module(&ast).expect(&format!("expected canonical exemption for {path}"));
    }
}

#[test]
fn bootstrap_stem_and_text_transform_aliases_keep_string_results() {
    let module = parse_and_lower(
        r#"fn _bootstrap_default_stem(path_text: text) -> text:
    val slash = path_text.rfind("/")
    val base = if slash >= 0: path_text.substring(slash + 1) else: path_text
    val dot = base.rfind(".")
    if dot > 0:
        base.substring(0, dot)
    else:
        base

fn normalize(value: text) -> bool:
    val lowered = value.trim().lower()
    val lowered_alias = lowered.to_lower()
    val uppered = lowered_alias.upper()
    val uppered_alias = uppered.to_upper()
    uppered_alias.starts_with("A")
"#,
    )
    .unwrap();

    let stem = module
        .functions
        .iter()
        .find(|f| f.name == "_bootstrap_default_stem")
        .expect("bootstrap stem");
    for stmt in &stem.body {
        if let HirStmt::Let { value: Some(value), .. } = stmt {
            assert_ne!(
                value.ty,
                TypeId::ANY,
                "bootstrap stem intermediate lost its type: {value:?}"
            );
        }
    }
    assert_eq!(stem.return_type, TypeId::STRING);

    let normalize = module
        .functions
        .iter()
        .find(|f| f.name == "normalize")
        .expect("normalize");
    for stmt in &normalize.body {
        if let HirStmt::Let { value: Some(value), .. } = stmt {
            assert_eq!(
                value.ty,
                TypeId::STRING,
                "text transform result must remain String: {value:?}"
            );
        }
    }
}

#[test]
fn test_lower_danger_block_retains_boundary_and_tail_type() {
    let module = parse_and_lower("fn test() -> i64:\n    danger:\n        val x = 40\n        x + 2\n").unwrap();
    let func = &module.functions[0];
    let HirStmt::Expr(expr) = &func.body[0] else {
        panic!("Expected unsafe block expression");
    };
    assert_eq!(expr.ty, TypeId::I64);
    let HirExprKind::UnsafeBlock {
        statements,
        capabilities,
    } = &expr.kind
    else {
        panic!("Expected retained unsafe boundary, got {:?}", expr.kind);
    };
    assert_eq!(statements.len(), 2);
    assert!(capabilities.is_empty());
    assert!(!format!("{statements:?}").contains("danger"));
}

#[test]
fn test_lower_value_bound_unsafe_block_retains_boundary_and_tail_type() {
    let module = parse_and_lower(
        "extern fn raw_digest() -> i64\nfn test() -> i64:\n    val result = unsafe(capabilities: [ffi]):\n        raw_digest()\n    result\n",
    )
    .unwrap();
    let func = module
        .functions
        .iter()
        .find(|function| function.name == "test")
        .unwrap();
    let HirStmt::Let { value: Some(value), .. } = &func.body[0] else {
        panic!("Expected value-bound unsafe expression");
    };
    assert_eq!(value.ty, TypeId::I64);
    let HirExprKind::UnsafeBlock { capabilities, .. } = &value.kind else {
        panic!("Expected retained unsafe boundary");
    };
    assert_eq!(capabilities, &["ffi"]);
}

#[test]
fn test_lower_resolves_constant_receiver_and_acronym_static_type_semantically() {
    let constant_module = parse_and_lower(
        "val FRAME_HEADER_WORDS: i32 = 4\nfn words() -> u32:\n    return FRAME_HEADER_WORDS.to_u32()\n",
    )
    .unwrap();
    let words = constant_module
        .functions
        .iter()
        .find(|function| function.name == "words")
        .unwrap();
    let HirStmt::Return(Some(expr)) = &words.body[0] else {
        panic!("Expected constant conversion return");
    };
    let HirExprKind::MethodCall {
        receiver,
        method,
        dispatch,
        ..
    } = &expr.kind
    else {
        panic!("Expected numeric method call, got {:?}", expr.kind);
    };
    assert!(matches!(receiver.kind, HirExprKind::Global(ref name) if name == "FRAME_HEADER_WORDS"));
    assert_eq!(receiver.ty, TypeId::I32);
    assert_eq!(method, "to_u32");
    assert_eq!(*dispatch, DispatchMode::Static);
    assert_eq!(expr.ty, TypeId::U32);

    parse_and_lower(
        "class TCB:\n    id: i32\n    static fn empty(slot: i32) -> TCB:\n        return TCB(id: slot)\nfn make() -> TCB:\n    return TCB.empty(1)\n",
    )
    .expect("ALL_CAPS acronym types must retain static method resolution");
}

#[test]
fn test_lower_binary_ops() {
    let module = parse_and_lower("fn compare(a: i64, b: i64) -> bool:\n    return a < b\n").unwrap();

    let func = &module.functions[0];
    assert_eq!(func.return_type, TypeId::BOOL);

    if let HirStmt::Return(Some(expr)) = &func.body[0] {
        assert_eq!(expr.ty, TypeId::BOOL);
    } else {
        panic!("Expected return statement");
    }
}

/// Type of the expression in `return <expr>` inside the single function `src`.
fn returned_expr_ty(src: &str) -> TypeId {
    let module = parse_and_lower(src).unwrap();
    match &module.functions[0].body[0] {
        HirStmt::Return(Some(expr)) => expr.ty,
        other => panic!("Expected return statement, got {other:?}"),
    }
}

/// BUG-NATIVE-F32-MIXED-ARITH-PRECISION-20261210: `h + 1.0` with `h: f32`.
/// An unsuffixed float literal is f64, and the documented rule is that
/// f32 x f64 widens to f64 ("Float64 wins",
/// test/01_unit/compiler/interpreter/f32_matrix_precision_spec.spl, matching
/// the interpreter's scalar ops). HIR typed the result as the LEFT operand
/// (f32), so the LLVM lane narrowed an f64 sum back to f32.
#[test]
fn test_lower_f32_plus_f64_literal_is_f64() {
    assert_eq!(
        returned_expr_ty("fn t(h: f32) -> f64:\n    return h + 1.0\n"),
        TypeId::F64
    );
}

/// Generalization: every arithmetic op, either operand order, and the
/// neighbouring rules that must NOT change (f32 x f32 and f32 x int stay f32).
#[test]
fn test_lower_mixed_float_width_binop_result_types() {
    for op in ["+", "-", "*", "/", "%"] {
        let f32_f64 = format!("fn t(h: f32, d: f64) -> f64:\n    return h {op} d\n");
        assert_eq!(returned_expr_ty(&f32_f64), TypeId::F64, "f32 {op} f64");
        let f64_f32 = format!("fn t(h: f32, d: f64) -> f64:\n    return d {op} h\n");
        assert_eq!(returned_expr_ty(&f64_f32), TypeId::F64, "f64 {op} f32");
        let lit_f32 = format!("fn t(h: f32) -> f64:\n    return 2.5 {op} h\n");
        assert_eq!(returned_expr_ty(&lit_f32), TypeId::F64, "f64-literal {op} f32");
        let f32_f32 = format!("fn t(h: f32, k: f32) -> f32:\n    return h {op} k\n");
        assert_eq!(returned_expr_ty(&f32_f32), TypeId::F32, "f32 {op} f32");
        let f32_int = format!("fn t(h: f32, n: i64) -> f32:\n    return h {op} n\n");
        assert_eq!(returned_expr_ty(&f32_int), TypeId::F32, "f32 {op} i64");
    }
    // The widened result still binds/returns/compound-assigns into f32 slots.
    for src in [
        "fn t(h: f32) -> f32:\n    val r: f32 = h + 1.0\n    return r\n",
        "fn t(h: f32) -> f32:\n    return h * 0.5\n",
        "fn t(h: f32) -> f32:\n    var r: f32 = h\n    r += 1.0\n    r = r - 2.0\n    return r\n",
    ] {
        parse_and_lower(src).unwrap_or_else(|e| panic!("{src:?} must lower: {e:?}"));
    }
}

#[test]
fn test_lower_array_expression() {
    let module = parse_and_lower("fn test() -> i64:\n    let arr = [1, 2, 3]\n    return 0\n").unwrap();

    let func = &module.functions[0];
    assert!(!func.locals.is_empty());
}

// Regression coverage for Phase 0A global variable type resolution fix:
//
// The fix in module_pass.rs ensures `var x: u64 = ...` resolves the type
// from Pattern::Typed when LetStmt.ty is None (the parser's normal path).
//
// Unit tests below are currently blocked from running by pre-existing
// compilation errors in value_tests_basic.rs (E0308: Arc<HashMap> mismatch).
// Integration verification: pure_gui.spl renders via fb_addr global in QEMU.
//
// When value_tests_basic.rs is fixed, uncomment these tests:
//
// #[test]
// fn test_module_level_typed_var_resolves_type() {
//     let module = parse_and_lower(
//         "var addr: u64 = 100\nfn test() -> u64:\n    return addr + 1\n",
//     ).unwrap();
//     let addr_entry = module.globals.iter().find(|(name, _)| name == "addr");
//     assert!(addr_entry.is_some());
//     assert_eq!(addr_entry.unwrap().1, TypeId::I64);
// }
//
// #[test]
// fn test_module_level_typed_val_resolves_type() {
//     let module = parse_and_lower(
//         "val size: u32 = 42\nfn test() -> u32:\n    return size\n",
//     ).unwrap();
//     let size_entry = module.globals.iter().find(|(name, _)| name == "size");
//     assert!(size_entry.is_some());
//     assert_eq!(size_entry.unwrap().1, TypeId::I32);
// }

#[test]
fn test_lower_tuple_expression() {
    let module = parse_and_lower("fn test() -> i64:\n    let t = (1, 2, 3)\n    return 0\n").unwrap();

    let func = &module.functions[0];
    assert!(!func.locals.is_empty());
}

#[test]
fn test_lower_empty_array() {
    let module = parse_and_lower("fn test() -> i64:\n    let arr = []\n    return 0\n").unwrap();

    let func = &module.functions[0];
    assert_eq!(func.locals.len(), 1);
}

#[test]
fn test_empty_array_nested_target_type_propagation() {
    let assert_u64_empty_array = |module: &HirModule, expr: &HirExpr, label: &str| {
        assert!(
            matches!(&expr.kind, HirExprKind::Array(items) if items.is_empty()),
            "{label}: expected empty array expr, got {:?}",
            expr.kind
        );
        assert_eq!(
            module.types.get(expr.ty),
            Some(&HirType::Array {
                element: TypeId::U64,
                size: Some(0),
            }),
            "{label}: inner `[]` must receive `[u64; 0]`, got {:?}",
            module.types.get(expr.ty)
        );
    };

    let cases = [
        (
            "nested_single",
            "fn test() -> i64:\n    var rows: [[u64]] = [[]]\n    return 0\n",
            vec![0usize],
        ),
        (
            "nested_after_nonempty",
            "fn test() -> i64:\n    var rows: [[u64]] = [[1u64], []]\n    return 0\n",
            vec![1usize],
        ),
        (
            "nested_after_call",
            "fn make_row() -> [u64]:\n    return []\n\nfn test() -> i64:\n    var rows: [[u64]] = [make_row(), []]\n    return 0\n",
            vec![1usize],
        ),
        (
            "nested_repeat",
            "fn test() -> i64:\n    var rows: [[u64]] = [[]; 2]\n    return 0\n",
            vec![0usize, 1usize],
        ),
    ];

    for (name, src, empty_indices) in cases {
        let module = parse_and_lower(src).expect(name);
        let func = module.functions.iter().find(|f| f.name == "test").expect(name);
        let init = func
            .body
            .iter()
            .find_map(|stmt| match stmt {
                HirStmt::Let { value: Some(expr), .. } => Some(expr),
                _ => None,
            })
            .expect(name);

        let HirExprKind::Array(elements) = &init.kind else {
            panic!("{name}: expected outer array expr, got {:?}", init.kind);
        };
        for idx in empty_indices {
            assert_u64_empty_array(&module, &elements[idx], &format!("{name}[{idx}]"));
        }

        let Some(HirType::Array { element: outer_elem, .. }) = module.types.get(init.ty) else {
            panic!("{name}: expected outer array type, got {:?}", module.types.get(init.ty));
        };
        assert_eq!(
            module.types.get(*outer_elem).and_then(|ty| match ty {
                HirType::Array { element, .. } => Some(*element),
                _ => None,
            }),
            Some(TypeId::U64),
            "{name}: outer array element must be `[u64]` (not nested `[[u64]]` or `VOID`), got {:?}",
            module.types.get(*outer_elem)
        );
    }
}

#[test]
fn test_empty_array_append_refines_indexed_element_type() {
    let module = parse_and_lower(
        "class Handle:\n    value: i64\n    fn join() -> i64:\n        self.value\n\nfn test() -> i64:\n    var handles = []\n    handles.append(Handle(value: 7))\n    val handle = handles[0]\n    return handle.join()\n",
    )
    .unwrap();

    let func = module.functions.iter().find(|f| f.name == "test").expect("test fn");
    let handles_ty = func.locals[0].ty;
    let Some(HirType::Array { element, size }) = module.types.get(handles_ty) else {
        panic!(
            "expected handles to keep an array type, got {:?}",
            module.types.get(handles_ty)
        );
    };
    assert_eq!(*size, Some(0));
    assert_eq!(module.types.get_type_name(*element).as_deref(), Some("Handle"));
    assert_eq!(module.types.get_type_name(func.locals[1].ty).as_deref(), Some("Handle"));
}

#[test]
fn test_lower_index_expression() {
    let module =
        parse_and_lower("fn test() -> i64:\n    let arr = [1, 2, 3]\n    let x = arr[0]\n    return x\n").unwrap();

    let func = &module.functions[0];
    assert_eq!(func.locals.len(), 2);
}

#[test]
fn test_lower_function_call() {
    let module = parse_and_lower(
        "fn add(a: i64, b: i64) -> i64:\n    return a + b\n\nfn test() -> i64:\n    return add(1, 2)\n",
    )
    .unwrap();

    assert_eq!(module.functions.len(), 2);
}

#[test]
fn test_lower_local_function_value_call_uses_function_return_type() {
    let module = parse_and_lower(
        "class Holder:\n    thunk: fn() -> i64\n\nfn forty_two() -> i64:\n    42\n\nfn test() -> i64:\n    val holder = Holder(thunk: forty_two)\n    val thunk = holder.thunk\n    val value = thunk()\n    return value\n",
    )
    .unwrap();

    let func = module.functions.iter().find(|f| f.name == "test").expect("test fn");
    // The call-result local is `value` (locals are [holder, thunk, value]);
    // index 1 is `thunk`, the fn-VALUE local, whose type is correctly the
    // function type, not its return type. Look the local up by name so the
    // assertion below tests what its message says. Contract (call result takes
    // the callee's declared return type via `call_return_type`) has held since
    // cfe0506e336; the assertion itself is unchanged.
    let value_local = func
        .locals
        .iter()
        .find(|l| l.name == "value")
        .expect("call result local `value`");
    assert_eq!(
        value_local.ty,
        TypeId::I64,
        "call result local must be typed as the function return type"
    );
    let HirStmt::Return(Some(expr)) = &func.body[3] else {
        panic!("Expected return statement");
    };
    assert_eq!(expr.ty, TypeId::I64);
}

#[test]
fn test_lower_callable_field_method_call_uses_function_return_type() {
    let module = parse_and_lower(
        "class Holder:\n    thunk: fn() -> i64\n\nfn forty_two() -> i64:\n    42\n\nfn test() -> i64:\n    val holder = Holder(thunk: forty_two)\n    val value = holder.thunk()\n    return value\n",
    )
    .unwrap();

    let func = module.functions.iter().find(|f| f.name == "test").expect("test fn");
    assert_eq!(
        func.locals[1].ty,
        TypeId::I64,
        "method-syntax callable field result must use the function return type"
    );
    let HirStmt::Return(Some(expr)) = &func.body[2] else {
        panic!("Expected return statement");
    };
    assert_eq!(expr.ty, TypeId::I64);
}

#[test]
fn test_lower_function_identifier_in_array_keeps_function_value_type() {
    let module = parse_and_lower(
        "var FUNCS: [fn() -> i64] = []\n\nfn worker() -> i64:\n    7\n\nfn test() -> i64:\n    FUNCS = [worker]\n    val thunk = FUNCS[0]\n    val value = thunk()\n    return value\n",
    )
    .unwrap();

    let func = module.functions.iter().find(|f| f.name == "test").expect("test fn");
    let thunk_ty = func.locals[0].ty;
    let Some(HirType::Function { ret, .. }) = module.types.get(thunk_ty) else {
        panic!(
            "expected function-typed local for indexed function value, got {:?}",
            module.types.get(thunk_ty)
        );
    };
    assert_eq!(*ret, TypeId::I64);
    assert_eq!(
        func.locals[1].ty,
        TypeId::I64,
        "calling the indexed function value should produce its return type"
    );
}

#[test]
fn test_lower_function_param_array_keeps_function_value_type() {
    let module = parse_and_lower(
        "fn run_one(step_fn: fn() -> i64) -> i64:\n    val callbacks = [step_fn]\n    val thunk = callbacks[0]\n    val value = thunk()\n    return value\n",
    )
    .unwrap();

    let func = module
        .functions
        .iter()
        .find(|f| f.name == "run_one")
        .expect("run_one fn");
    let callbacks_ty = func.locals[0].ty;
    let Some(HirType::Array { element, .. }) = module.types.get(callbacks_ty) else {
        panic!(
            "expected array-typed local for callbacks, got {:?}",
            module.types.get(callbacks_ty)
        );
    };
    let Some(HirType::Function { ret, .. }) = module.types.get(*element) else {
        panic!(
            "expected function-valued array element for callbacks, got {:?}",
            module.types.get(*element)
        );
    };
    assert_eq!(*ret, TypeId::I64);

    let thunk_ty = func.locals[1].ty;
    let Some(HirType::Function { ret, .. }) = module.types.get(thunk_ty) else {
        panic!(
            "expected function-typed local for indexed param function, got {:?}",
            module.types.get(thunk_ty)
        );
    };
    assert_eq!(*ret, TypeId::I64);
    assert_eq!(
        func.locals[2].ty,
        TypeId::I64,
        "calling the indexed param function should produce its return type"
    );
}

#[test]
fn test_lower_inline_lambda_array_keeps_function_value_type() {
    let module = parse_and_lower(
        "fn run_one() -> i64:\n    val callbacks = [\\: 7]\n    val thunk = callbacks[0]\n    val value = thunk()\n    return value\n",
    )
    .unwrap();

    let func = module
        .functions
        .iter()
        .find(|f| f.name == "run_one")
        .expect("run_one fn");
    let callbacks_ty = func.locals[0].ty;
    let Some(HirType::Array { element, .. }) = module.types.get(callbacks_ty) else {
        panic!(
            "expected array-typed local for callbacks, got {:?}",
            module.types.get(callbacks_ty)
        );
    };
    let Some(HirType::Function { ret, .. }) = module.types.get(*element) else {
        panic!(
            "expected function-valued array element for inline lambda callbacks, got {:?}",
            module.types.get(*element)
        );
    };
    assert_eq!(*ret, TypeId::I64);

    let thunk_ty = func.locals[1].ty;
    let Some(HirType::Function { ret, .. }) = module.types.get(thunk_ty) else {
        panic!(
            "expected function-typed local for indexed inline lambda, got {:?}",
            module.types.get(thunk_ty)
        );
    };
    assert_eq!(*ret, TypeId::I64);
    assert_eq!(
        func.locals[2].ty,
        TypeId::I64,
        "calling the indexed inline lambda should produce its return type"
    );
}

#[test]
fn test_lower_if_expression() {
    let module = parse_and_lower("fn test(x: i64) -> i64:\n    let y = if x > 0: 1 else: 0\n    return y\n").unwrap();

    let func = &module.functions[0];
    assert_eq!(func.locals.len(), 1);
}

#[test]
fn test_lower_string_literal() {
    // Use single quotes for raw string (double quotes create FStrings)
    let module = parse_and_lower("fn test() -> str:\n    return 'hello'\n").unwrap();

    let func = &module.functions[0];
    assert_eq!(func.return_type, TypeId::STRING);
}

#[test]
fn test_lower_bool_literal() {
    let module = parse_and_lower("fn test() -> bool:\n    return false\n").unwrap();

    let func = &module.functions[0];
    assert_eq!(func.return_type, TypeId::BOOL);
}

#[test]
fn test_lower_float_literal() {
    let module = parse_and_lower("fn test() -> f64:\n    return 3.15\n").unwrap();

    let func = &module.functions[0];
    assert_eq!(func.return_type, TypeId::F64);
}

#[test]
fn test_lower_nil_literal() {
    let module = parse_and_lower("fn test() -> i64:\n    let x = nil\n    return 0\n").unwrap();

    let func = &module.functions[0];
    assert_eq!(func.locals.len(), 1);
}

#[test]
fn test_lower_unary_negation() {
    let module = parse_and_lower("fn test(x: i64) -> i64:\n    return -x\n").unwrap();

    let func = &module.functions[0];
    if let HirStmt::Return(Some(expr)) = &func.body[0] {
        assert!(matches!(expr.kind, HirExprKind::Unary { .. }));
    }
}

#[test]
fn test_lower_logical_not() {
    let module = parse_and_lower("fn test(x: bool) -> bool:\n    return not x\n").unwrap();

    let func = &module.functions[0];
    if let HirStmt::Return(Some(expr)) = &func.body[0] {
        assert!(matches!(expr.kind, HirExprKind::Unary { .. }));
    }
}

#[test]
fn test_lower_comparison_operators() {
    // Test all comparison operators return bool
    let ops = ["<", ">", "<=", ">=", "==", "!="];
    for op in ops {
        let source = format!("fn test(a: i64, b: i64) -> bool:\n    return a {} b\n", op);
        let module = parse_and_lower(&source).unwrap();
        let func = &module.functions[0];
        assert_eq!(func.return_type, TypeId::BOOL);
    }
}

#[test]
fn test_lower_logical_operators() {
    // Test and/or return bool
    let module = parse_and_lower("fn test(a: bool, b: bool) -> bool:\n    return a and b\n").unwrap();
    assert_eq!(module.functions[0].return_type, TypeId::BOOL);

    let module = parse_and_lower("fn test(a: bool, b: bool) -> bool:\n    return a or b\n").unwrap();
    assert_eq!(module.functions[0].return_type, TypeId::BOOL);
}

#[test]
fn test_lower_field_access() {
    let module =
        parse_and_lower("struct Point:\n    x: i64\n    y: i64\n\nfn test(p: Point) -> i64:\n    return p.x\n")
            .unwrap();

    let func = &module.functions[0];
    if let HirStmt::Return(Some(expr)) = &func.body[0] {
        assert!(matches!(expr.kind, HirExprKind::FieldAccess { .. }));
    }
}

#[test]
fn test_lenient_unresolved_uppercase_field_access_becomes_static_variant_global() {
    let source = "fn test():\n    return MissingEnum.NotFound\n";
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    lowerer.set_lenient_types(true);
    let lowered = lowerer.lower_module(&module).unwrap();

    let func = &lowered.functions[0];
    let HirStmt::Return(Some(expr)) = &func.body[0] else {
        panic!("Expected return statement");
    };
    assert_eq!(expr.kind, HirExprKind::Global("MissingEnum::NotFound".to_string()));
    assert_eq!(expr.ty, TypeId::ANY);
}

#[test]
fn test_lower_static_enum_variant_constructor_call() {
    let module = parse_and_lower(
        "enum FsError:\n    InvalidArg\n    Transient(code: i32)\n\nfn test() -> FsError:\n    return FsError.Transient(code: 110)\n",
    )
    .unwrap();

    let func = module.functions.iter().find(|f| f.name == "test").unwrap();
    let HirStmt::Return(Some(expr)) = &func.body[0] else {
        panic!("Expected return statement");
    };
    let HirExprKind::Call { func, args } = &expr.kind else {
        panic!("Expected enum variant constructor call");
    };
    assert_eq!(func.kind, HirExprKind::Global("FsError::Transient".to_string()));
    assert_eq!(args.len(), 1);
}

#[test]
fn test_lower_global_enum_variant_constructor_identifier_call() {
    let source = "fn test() -> Type:\n    return Type.Int(bits: 64, signed: true)\n";
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    lowerer.set_global_enum_defs(Arc::new(HashMap::from([(
        "Type".to_string(),
        vec![(
            "Int".to_string(),
            Some(vec![Type::Simple("i64".to_string()), Type::Simple("bool".to_string())]),
        )],
    )])));
    lowerer.register_global_enums();
    let lowered = lowerer.lower_module(&module).unwrap();

    let func = lowered.functions.iter().find(|f| f.name == "test").unwrap();
    let HirStmt::Return(Some(expr)) = &func.body[0] else {
        panic!("Expected return statement");
    };
    let HirExprKind::Call { func, args } = &expr.kind else {
        panic!("Expected enum variant constructor call");
    };
    assert_eq!(func.kind, HirExprKind::Global("Type::Int".to_string()));
    assert_eq!(args.len(), 2);
}

#[test]
fn test_lower_static_enum_unit_variant_value() {
    let module = parse_and_lower(
        "enum FsError:\n    InvalidArg\n    Transient(code: i32)\n\nfn test() -> FsError:\n    return FsError.InvalidArg\n",
    )
    .unwrap();

    let func = module.functions.iter().find(|f| f.name == "test").unwrap();
    let HirStmt::Return(Some(expr)) = &func.body[0] else {
        panic!("Expected return statement");
    };
    assert_eq!(expr.kind, HirExprKind::Global("FsError::InvalidArg".to_string()));
}

#[test]
fn test_trait_typed_method_result_enables_result_builtin() {
    let module = parse_and_lower(
        "trait Device:\n    fn write(data: [u8]) -> Result<bool, text>\n\nclass Store:\n    device: Device\n\nimpl Store:\n    fn failed(data: [u8]) -> bool:\n        val written = self.device.write(data)\n        written.is_err()\n",
    )
    .unwrap();

    let failed = module
        .functions
        .iter()
        .find(|function| function.name.ends_with("failed"))
        .unwrap();
    let body = format!("{:?}", failed.body);
    assert!(
        body.contains("rt_enum_check_variant") && !body.contains("method: \"is_err\""),
        "trait Result return must lower is_err as a builtin: {body}"
    );
}

#[test]
fn test_lower_ambiguous_global_field_chain_as_field_access() {
    let source = "fn test(s: Holder) -> text:\n    return s.suggestion.new_text\n";
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    lowerer.set_global_struct_defs(Arc::new(HashMap::from([
        (
            "Holder".to_string(),
            vec![("suggestion".to_string(), Type::Simple("Suggestion".to_string()))],
        ),
        (
            "Suggestion".to_string(),
            vec![
                ("new_text".to_string(), Type::Simple("text".to_string())),
                ("confidence".to_string(), Type::Simple("FixConfidence".to_string())),
            ],
        ),
        (
            "Replacement".to_string(),
            vec![("new_text".to_string(), Type::Simple("text".to_string()))],
        ),
    ])));
    lowerer.set_ambiguous_field_names(Arc::new(HashSet::from(["new_text".to_string()])));

    let lowered = lowerer.lower_module(&module).unwrap();
    let func = &lowered.functions[0];
    if let HirStmt::Return(Some(expr)) = &func.body[0] {
        assert!(matches!(expr.kind, HirExprKind::FieldAccess { .. }));
        assert_eq!(expr.ty, TypeId::STRING);
    } else {
        panic!("Expected return statement");
    }
}

#[test]
fn test_lower_ambiguous_loop_element_field_access_with_global_array_type() {
    let source = "fn test(report: Report) -> text:\n    for s in report.suggestions:\n        return s.new_text\n    return ''\n";
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    lowerer.set_global_struct_defs(Arc::new(HashMap::from([
        (
            "Report".to_string(),
            vec![(
                "suggestions".to_string(),
                Type::Array {
                    element: Box::new(Type::Simple("Suggestion".to_string())),
                    size: None,
                },
            )],
        ),
        (
            "Suggestion".to_string(),
            vec![
                ("message".to_string(), Type::Simple("text".to_string())),
                ("location".to_string(), Type::Simple("SourceLocation".to_string())),
                ("new_text".to_string(), Type::Simple("text".to_string())),
                ("confidence".to_string(), Type::Simple("FixConfidence".to_string())),
            ],
        ),
        (
            "Replacement".to_string(),
            vec![("new_text".to_string(), Type::Simple("text".to_string()))],
        ),
    ])));
    lowerer.set_ambiguous_field_names(Arc::new(HashSet::from(["new_text".to_string()])));

    let lowered = lowerer.lower_module(&module).unwrap();
    let func = &lowered.functions[0];
    let HirStmt::For { body, .. } = &func.body[0] else {
        panic!("Expected for loop");
    };
    let HirStmt::Return(Some(expr)) = &body[0] else {
        panic!("Expected return inside loop");
    };
    assert!(matches!(expr.kind, HirExprKind::FieldAccess { .. }));
    assert_eq!(expr.ty, TypeId::STRING);
}

#[test]
fn test_lower_field_access_uses_unique_duplicate_struct_variant() {
    let source = "fn test(t: ObjTaker) -> i64:\n    return t.compiler_ctx.handle\n";
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    lowerer.set_global_struct_defs(Arc::new(HashMap::from([
        (
            "ObjTaker".to_string(),
            vec![("compiler_ctx".to_string(), Type::Simple("CompilerContext".to_string()))],
        ),
        (
            "CompilerContext".to_string(),
            vec![("alive".to_string(), Type::Simple("bool".to_string()))],
        ),
    ])));
    lowerer.set_duplicate_global_struct_defs(Arc::new(HashMap::from([(
        "CompilerContext".to_string(),
        vec![
            vec![("alive".to_string(), Type::Simple("bool".to_string()))],
            vec![("handle".to_string(), Type::Simple("i64".to_string()))],
        ],
    )])));
    lowerer.set_ambiguous_field_names(Arc::new(HashSet::new()));

    let lowered = lowerer.lower_module(&module).unwrap();
    let func = &lowered.functions[0];
    let HirStmt::Return(Some(expr)) = &func.body[0] else {
        panic!("Expected return statement");
    };
    assert!(matches!(expr.kind, HirExprKind::FieldAccess { .. }));
    assert_eq!(expr.ty, TypeId::I64);
}

#[test]
fn test_method_field_access_recovers_same_name_struct_layout_variant() {
    let source = "\
struct Span:
    start: i64
    end: i64

impl Span:
    fn end_value() -> i64:
        self.end

struct Span:
    start: i64
    end_pos: i64
";
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    lowerer.set_lenient_types(true);
    let lowered = lowerer.lower_module(&module).unwrap();
    let func = lowered
        .functions
        .iter()
        .find(|f| f.name == "Span.end_value")
        .expect("expected Span.end_value");
    let HirStmt::Expr(expr) = &func.body[0] else {
        panic!("Expected expression statement");
    };
    assert!(matches!(expr.kind, HirExprKind::FieldAccess { .. }));
    assert_eq!(expr.ty, TypeId::I64);
}

#[test]
fn test_lower_assignment() {
    let module = parse_and_lower("fn test() -> i64:\n    let mut x: i64 = 0\n    x = 42\n    return x\n").unwrap();

    let func = &module.functions[0];
    assert!(matches!(func.body[1], HirStmt::Assign { .. }));
}

#[test]
fn test_lower_expression_statement() {
    let module = parse_and_lower("fn test() -> i64:\n    1 + 2\n    return 0\n").unwrap();

    let func = &module.functions[0];
    assert!(matches!(func.body[0], HirStmt::Expr(_)));
}

#[test]
fn test_lower_erases_standalone_string_statement() {
    let module = parse_and_lower("fn test() -> i64:\n    \"\"\"doc only\"\"\"\n    return 0\n").unwrap();

    let func = &module.functions[0];
    assert_eq!(func.body.len(), 1);
    assert!(matches!(func.body[0], HirStmt::Return(_)));
}

#[test]
fn test_infer_type_from_binary_arithmetic() {
    let module = parse_and_lower("fn test() -> i64:\n    let x = 1 + 2\n    return x\n").unwrap();

    let func = &module.functions[0];
    // The type should be inferred from the left operand (i64)
    assert_eq!(func.locals[0].ty, TypeId::I64);
}

#[test]
fn test_lower_return_without_value() {
    let module = parse_and_lower("fn test() -> i64:\n    return\n").unwrap();

    let func = &module.functions[0];
    assert!(matches!(func.body[0], HirStmt::Return(None)));
}

/// B6 regression: HIR await must propagate the operand type, not hardcode I64.
/// Simple async is EAGER — await on a non-Future is the identity, so the
/// await expression type equals the operand type.
#[test]
fn test_await_expr_type_propagates_operand_type() {
    // `await 3.14` — operand is f64; HIR result must be F64, not I64.
    let module = parse_and_lower("fn test() -> i64:\n    let x = await 3.14\n    return 0\n").unwrap();

    let func = &module.functions[0];
    // The Let binding stores the await expression; check its inferred type.
    if let HirStmt::Let {
        ty,
        value: Some(ref expr),
        ..
    } = func.body[0]
    {
        assert_eq!(
            expr.ty,
            TypeId::F64,
            "await on f64 operand must produce F64 type, not I64 (B6 regression)"
        );
        // Also verify the let local got the right type
        assert_eq!(ty, TypeId::F64, "let binding type must match await result type");
        // Confirm the HIR kind is Await wrapping an f64 literal
        assert!(
            matches!(&expr.kind, HirExprKind::Await(inner) if inner.ty == TypeId::F64),
            "HirExprKind::Await inner must be F64"
        );
    } else {
        panic!("Expected Let statement with await expression");
    }
}

/// B6 regression: await on a string operand must yield STRING type (not I64).
#[test]
fn test_await_expr_string_type_propagates() {
    let module = parse_and_lower("fn test() -> i64:\n    let s = await \"hello\"\n    return 0\n").unwrap();

    let func = &module.functions[0];
    if let HirStmt::Let {
        value: Some(ref expr), ..
    } = func.body[0]
    {
        assert_eq!(
            expr.ty,
            TypeId::STRING,
            "await on string operand must produce STRING type (B6 regression)"
        );
    } else {
        panic!("Expected Let statement with await expression");
    }
}

#[test]
fn test_global_enum_defs_do_not_overwrite_authoritative_local_enum() {
    let source = "enum E:\n    A\n\nfn pick() -> E:\n    return E.B\n";
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");
    let mut lowerer = Lowerer::new();
    lowerer.set_global_enum_defs(Arc::new(HashMap::from([(
        "E".to_string(),
        vec![("B".to_string(), None)],
    )])));
    lowerer.register_global_enums();

    let error = lowerer
        .lower_module(&module)
        .expect_err("local E must not gain global variant B");
    assert!(
        error.to_string().contains("enum 'E' has no variant named 'B'"),
        "{error}"
    );
}

/// Task #80 f-path repro (dap dap_handlers.spl / lsp verification.spl): a
/// module-qualified enum-variant reference `protocol.StopReason.DataBreakpoint`
/// must resolve via `global_enum_defs` (declared type evidence) even when a
/// global struct also declares a field named `DataBreakpoint` — the
/// most-fields-wins struct heuristic must not be consulted first.
#[test]
fn test_qualified_enum_variant_beats_struct_field_bait() {
    let source = "fn pick() -> i64:\n    val r = protocol.StopReason.DataBreakpoint\n    return 0\n";
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    lowerer.set_global_enum_defs(Arc::new(HashMap::from([(
        "StopReason".to_string(),
        vec![
            ("Step".to_string(), None),
            ("Breakpoint".to_string(), None),
            ("DataBreakpoint".to_string(), None),
        ],
    )])));
    // Bait: a struct with a same-named field and many fields (most-fields-wins winner).
    lowerer.set_global_struct_defs(Arc::new(HashMap::from([(
        "Decoy".to_string(),
        vec![
            ("DataBreakpoint".to_string(), Type::Simple("i64".to_string())),
            ("a".to_string(), Type::Simple("i64".to_string())),
            ("b".to_string(), Type::Simple("i64".to_string())),
            ("c".to_string(), Type::Simple("i64".to_string())),
        ],
    )])));
    let lowered = lowerer.lower_module(&module).expect("lowering must succeed");
    let func = lowered.functions.iter().find(|f| f.name == "pick").unwrap();
    let HirStmt::Let {
        value: Some(ref expr), ..
    } = func.body[0]
    else {
        panic!("Expected val binding");
    };
    assert_eq!(
        expr.kind,
        HirExprKind::Global("StopReason::DataBreakpoint".to_string()),
        "qualified enum variant must win over struct field-name bait"
    );
}

/// Task #80 f-path repro (gpu_helpers.spl cuda_available): a fn-scope
/// `use std.io.cuda_sffi` followed by `cuda_sffi.cuda_available()` must not
/// degrade into a field-access-on-ANY chain where `std.io` is resolved via the
/// most-fields-wins struct heuristic (bait: a global struct with field `io`).
#[test]
fn test_fn_scope_module_use_does_not_bait_field_guess() {
    let source = "fn cuda_available() -> bool:\n    use std.io.cuda_sffi\n    cuda_sffi.cuda_available()\n";
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    lowerer.set_global_struct_defs(Arc::new(HashMap::from([(
        "NvmeFreestandingControllerResources".to_string(),
        vec![
            ("io".to_string(), Type::Simple("i64".to_string())),
            ("admin".to_string(), Type::Simple("i64".to_string())),
            ("bar0".to_string(), Type::Simple("i64".to_string())),
        ],
    )])));
    match lowerer.lower_module(&module) {
        Ok(lowered) => {
            let func = lowered.functions.iter().find(|f| f.name == "cuda_available").unwrap();
            // The body must not contain a struct FieldAccess for the `std.io`
            // module path (index baked from the bait struct).
            fn expr_has(e: &HirExpr) -> bool {
                match &e.kind {
                    HirExprKind::FieldAccess { receiver, .. } => {
                        matches!(receiver.kind, HirExprKind::Global(ref g) if g == "std") || expr_has(receiver)
                    }
                    HirExprKind::MethodCall { receiver, args, .. } => expr_has(receiver) || args.iter().any(expr_has),
                    HirExprKind::Call { func, args } => expr_has(func) || args.iter().any(expr_has),
                    _ => false,
                }
            }
            let baited = func.body.iter().any(|s| match s {
                HirStmt::Expr(e) | HirStmt::Return(Some(e)) => expr_has(e),
                _ => false,
            });
            assert!(!baited, "module path `std.io` must not lower to a struct field access");
        }
        Err(e) => {
            let msg = format!("{e:?}");
            assert!(
                !(msg.contains("field") && msg.contains("'io'")),
                "lowering failed by mis-treating module path `std.io` as field access: {msg}"
            );
        }
    }
}

/// `static fn ... -> T?` must not lose T's name, and an optional-bound field
/// read must use T's OWN field index.
///
/// Regression for the 2026-09-13 Stage 2 miscompile: `FileFingerprint.from_file`
/// is declared `-> FileFingerprint?`, whose `ast::Type::Optional` had no arm in
/// `static_call_return_type_name` and fell to `_ => None`. With no name recorded
/// for `object_fp`, the `if val fp = object_fp:` binding had none to inherit, so
/// `fp.size` reached `get_field_info(TypeId::ANY, "size")`, whose LOCAL-BEST scan
/// returns the SMALLEST index among every struct in `module.types` declaring the
/// name — index 0 here, thanks to the `Decoy` below, which stands in for the 15
/// real structs (FileStat, GcObjectHeader, TypeLayout, ...) that declare `size`
/// first. Offset 0 instead of 24 returned the struct's `path` text POINTER
/// (measured: 34363944961 = 0x8_0010_2001) where a 632-byte file size belonged.
/// The decoy is what makes this test discriminate: without it LOCAL-BEST finds
/// only FileFingerprint and yields 3 even when the name is lost, which is exactly
/// why 3-unit and 58-unit reproducers passed and only the 834-unit closure failed.
///
/// doc/08_tracking/bug/stage2_sanity_native_capsule_receipt_content_mismatch_2026-09-13.md
#[test]
fn test_optional_static_return_keeps_struct_name_for_bound_field_index() {
    fn walk(stmts: &[HirStmt], seen: &mut Option<usize>) {
        for stmt in stmts {
            match stmt {
                HirStmt::Return(Some(expr)) => {
                    if let HirExprKind::FieldAccess { field_index, .. } = &expr.kind {
                        *seen = Some(*field_index);
                    }
                }
                HirStmt::If {
                    then_block, else_block, ..
                } => {
                    walk(then_block, seen);
                    if let Some(block) = else_block {
                        walk(block, seen);
                    }
                }
                _ => {}
            }
        }
    }

    let source = concat!(
        "struct Decoy:\n",
        "    size: i64\n",
        "\n",
        "fn probe(p: text) -> i64:\n",
        "    val object_fp = FileFingerprint.from_file(p)\n",
        "    if val fp = object_fp:\n",
        "        return fp.size\n",
        "    return 0 - 1\n",
    );
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");

    let mut lowerer = Lowerer::new();
    // FileFingerprint is declared in ANOTHER unit: it reaches this module only
    // through the whole-program tables, never `module.types`.
    lowerer.set_global_struct_defs(Arc::new(HashMap::from([(
        "FileFingerprint".to_string(),
        vec![
            ("path".to_string(), Type::Simple("text".to_string())),
            ("content_hash".to_string(), Type::Simple("text".to_string())),
            ("modified_time".to_string(), Type::Simple("i64".to_string())),
            ("size".to_string(), Type::Simple("i64".to_string())),
        ],
    )])));
    // `size` sits at index 0 in Decoy and index 3 in FileFingerprint.
    lowerer.set_ambiguous_field_names(Arc::new(HashSet::from(["size".to_string()])));
    // The declared return type is OPTIONAL — the exact shape that was dropped.
    lowerer.set_global_fn_return_types(Arc::new(HashMap::from([(
        "FileFingerprint.from_file".to_string(),
        Type::Optional(Box::new(Type::Simple("FileFingerprint".to_string()))),
    )])));

    let lowered = lowerer.lower_module(&module).unwrap();
    let func = lowered
        .functions
        .iter()
        .find(|f| f.name.contains("probe"))
        .expect("probe not lowered");

    let mut seen = None;
    walk(&func.body, &mut seen);

    assert_eq!(
        seen,
        Some(3),
        "`fp.size` must read FileFingerprint's own index 3 (byte offset 24); \
         index 0 is the Decoy's `size` — the miscompile that returned the \
         `path` pointer instead of the file size"
    );
}

/// A declared `-> T?` return type names T, and reports that T arrived WRAPPED.
///
/// This is the exact resolution step the 2026-09-13 Stage 2 miscompile turned
/// on. `ast::Type::Optional` had no arm and fell to `_ => None`, so every
/// `static fn ... -> T?` constructor — `FileFingerprint.from_file` among them —
/// silently contributed no name, and the field read downstream fell through to
/// `get_field_info(TypeId::ANY, ..)`'s smallest-index guess (offset 0, the
/// struct's `path` pointer, instead of offset 24's 632-byte size).
///
/// The `wrapped` flag is equally load-bearing in the other direction: the
/// caller may upgrade a binding's TypeId only for an UNWRAPPED `-> T`. Typing an
/// optional-valued local as bare `T` addresses the payload's slots through the
/// wrapper and reads zero — measured as `field=0:runtime=632` on the way to this
/// fix.
///
/// doc/08_tracking/bug/stage2_sanity_native_capsule_receipt_content_mismatch_2026-09-13.md
#[test]
fn test_declared_type_struct_name_looks_through_payload_wrappers() {
    let ff = || Type::Simple("FileFingerprint".to_string());

    // Unwrapped: name, and the caller may upgrade the TypeId.
    assert_eq!(
        Lowerer::declared_type_struct_name(&ff()),
        Some(("FileFingerprint".to_string(), false))
    );

    // `-> T?` — the shape that was dropped entirely.
    assert_eq!(
        Lowerer::declared_type_struct_name(&Type::Optional(Box::new(ff()))),
        Some(("FileFingerprint".to_string(), true)),
        "`-> T?` must still name T, and must report it as wrapped"
    );

    // Nested wrappers resolve to the same single struct.
    assert_eq!(
        Lowerer::declared_type_struct_name(&Type::Optional(Box::new(Type::Optional(Box::new(ff()))))),
        Some(("FileFingerprint".to_string(), true))
    );

    // Types that name no single struct stay None — never a guess.
    assert_eq!(Lowerer::declared_type_struct_name(&Type::Tuple(vec![ff(), ff()])), None);
    assert_eq!(Lowerer::declared_type_struct_name(&Type::Union(vec![ff()])), None);
}

/// A nominal receiver must never borrow a same-spelled field from an unrelated
/// struct.  This used to succeed twice: first through `get_field_info`'s local
/// best-field scan and then through `lower_field_access`'s equivalent fallback.
#[test]
fn nominal_receiver_rejects_field_owned_only_by_decoy() {
    let source = concat!(
        "struct Point:\n",
        "    x: i64\n",
        "\n",
        "struct Decoy:\n",
        "    x: i64\n",
        "    phantom: i64\n",
        "\n",
        "fn probe(point: Point) -> i64:\n",
        "    return point.phantom\n",
    );

    for lenient in [false, true] {
        let mut parser = Parser::new(source);
        let module = parser.parse().expect("parse failed");
        let mut lowerer = Lowerer::new();
        lowerer.set_lenient_types(lenient);
        let error = lowerer
            .lower_module(&module)
            .expect_err("Point.phantom must be rejected even though Decoy declares phantom");
        let message = format!("{error:?}");
        assert!(message.contains("Point"), "diagnostic must name Point: {message}");
        assert!(message.contains("phantom"), "diagnostic must name phantom: {message}");
    }
}

/// Explicitly dynamic receivers retain field lookup semantics.  Tightening
/// nominal lookup must not turn `Any` into a closed structural type.
#[test]
fn any_receiver_retains_dynamic_field_lookup() {
    let source = concat!(
        "struct Decoy:\n",
        "    x: i64\n",
        "    phantom: i64\n",
        "\n",
        "fn probe(value: Any) -> i64:\n",
        "    return value.phantom\n",
    );

    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse failed");
    let mut lowerer = Lowerer::new();
    lowerer.set_lenient_types(true);
    let lowered = lowerer
        .lower_module(&module)
        .expect("Any.phantom remains a valid dynamic field access");
    let probe = lowered
        .functions
        .iter()
        .find(|function| function.name == "probe")
        .unwrap();
    let field_index = probe.body.iter().find_map(|statement| match statement {
        HirStmt::Return(Some(HirExpr {
            kind: HirExprKind::FieldAccess { field_index, .. },
            ..
        })) => Some(*field_index),
        _ => None,
    });
    assert_eq!(
        field_index,
        Some(1),
        "dynamic lookup must preserve Decoy.phantom's slot"
    );
}

/// An erased receiver may use a field slot only when every candidate agrees
/// on its index and type. A smallest-slot fallback is in bounds but can read a
/// different field from the actual wide receiver.
#[test]
fn erased_receiver_field_fallback_rejects_conflicting_layouts() {
    fn struct_type(name: &str, fields: &[&str]) -> HirType {
        HirType::Struct {
            name: name.to_string(),
            fields: fields.iter().map(|field| ((*field).to_string(), TypeId::I64)).collect(),
            has_snapshot: false,
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: HashMap::new(),
        }
    }

    let mut local = Lowerer::new();
    local
        .module
        .types
        .register_named("ZzSmall".to_string(), struct_type("ZzSmall", &["zzq"]));
    local.module.types.register_named(
        "ZzBig".to_string(),
        struct_type("ZzBig", &["p0", "p1", "p2", "p3", "zzq"]),
    );
    assert!(
        local.get_field_info(TypeId::ANY, "zzq").is_err(),
        "a narrow index-0 candidate and wide index-4 candidate must not select either slot"
    );

    let mut global = Lowerer::new();
    global.set_global_struct_defs(Arc::new(HashMap::from([
        (
            "ZzSmall".to_string(),
            vec![("zzq".to_string(), Type::Simple("i64".to_string()))],
        ),
        (
            "ZzBig".to_string(),
            vec![
                ("p0".to_string(), Type::Simple("i64".to_string())),
                ("p1".to_string(), Type::Simple("i64".to_string())),
                ("p2".to_string(), Type::Simple("i64".to_string())),
                ("p3".to_string(), Type::Simple("i64".to_string())),
                ("zzq".to_string(), Type::Simple("i64".to_string())),
            ],
        ),
    ])));
    assert!(
        global.resolve_global_field_info("zzq").is_none(),
        "cross-module candidates with different field slots must fail closed"
    );

    let mut mixed_slot = Lowerer::new();
    mixed_slot
        .module
        .types
        .register_named("ZzLocal".to_string(), struct_type("ZzLocal", &["zzq"]));
    mixed_slot.set_global_struct_defs(Arc::new(HashMap::from([(
        "ZzImported".to_string(),
        vec![
            ("p0".to_string(), Type::Simple("i64".to_string())),
            ("p1".to_string(), Type::Simple("i64".to_string())),
            ("zzq".to_string(), Type::Simple("i64".to_string())),
        ],
    )])));
    assert!(
        mixed_slot.get_field_info(TypeId::ANY, "zzq").is_err(),
        "a local slot-0 field and imported slot-2 field must not select either slot"
    );

    let mut mixed_type = Lowerer::new();
    mixed_type
        .module
        .types
        .register_named("ZzLocal".to_string(), struct_type("ZzLocal", &["zzq"]));
    mixed_type.set_global_struct_defs(Arc::new(HashMap::from([(
        "ZzImported".to_string(),
        vec![("zzq".to_string(), Type::Simple("text".to_string()))],
    )])));
    assert!(
        mixed_type.get_field_info(TypeId::ANY, "zzq").is_err(),
        "same-slot local and imported fields with different types must fail closed"
    );
}

#[test]
fn erased_receiver_field_fallback_accepts_an_agreeing_layout() {
    fn struct_type(name: &str) -> HirType {
        HirType::Struct {
            name: name.to_string(),
            fields: vec![("prefix".to_string(), TypeId::I64), ("shared".to_string(), TypeId::I64)],
            has_snapshot: false,
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: HashMap::new(),
        }
    }

    let mut lowerer = Lowerer::new();
    lowerer
        .module
        .types
        .register_named("First".to_string(), struct_type("First"));
    lowerer
        .module
        .types
        .register_named("Second".to_string(), struct_type("Second"));
    lowerer.set_global_struct_defs(Arc::new(HashMap::from([(
        "Imported".to_string(),
        vec![
            ("prefix".to_string(), Type::Simple("i64".to_string())),
            ("shared".to_string(), Type::Simple("i64".to_string())),
        ],
    )])));
    assert_eq!(
        lowerer.get_field_info(TypeId::ANY, "shared").unwrap().0,
        1,
        "matching local and imported layouts retain the receiver-blind field access"
    );
}

#[test]
fn builtin_receiver_method_fallback_ignores_unrelated_user_class_methods() {
    // `Widget.frob() -> i64?` must not type `frob` on a text or array receiver.
    // Before the owner filter, both `+` expressions below were rejected as Add
    // on an unwrapped optional, dropping the module to the interpreter.
    let module = parse_and_lower(
        "class Widget:\n    id: i64\n    fn frob() -> i64?:\n        nil\n\nfn on_text(s: text) -> i64:\n    val n = s.frob() + 1\n    return 0\n\nfn on_array(xs: [text]) -> i64:\n    val n = xs.frob() + 1\n    return 0\n",
    );
    assert!(
        module.is_ok(),
        "builtin receivers must not borrow Widget.frob's i64? return type: {:?}",
        module.err()
    );
}

/// Bug native_struct_field_default_dropped_on_reexport_2026-10-25: a struct
/// known here only through the global layout map (never `register_struct`ed
/// locally, e.g. reached via a glob re-export) must still fill an omitted
/// field from its declared `= default`, not the nil tag. Mirrors
/// `HirSymbol(...)` omitting `generic_param_count: i64 = 0` in the stage2 seed
/// build.
#[test]
fn test_lower_omitted_field_uses_global_declared_default() {
    let decl = Parser::new("struct Sym:\n    a: i64\n    gpc: i64 = 12345\n    tag: text = \"t\"\n")
        .parse()
        .expect("parse decl");
    let mut defaults: HashMap<String, HashMap<String, simple_parser::ast::Expr>> = HashMap::new();
    for item in &decl.items {
        if let simple_parser::ast::Node::Struct(s) = item {
            defaults.insert(
                s.name.clone(),
                s.fields
                    .iter()
                    .filter_map(|f| f.default.clone().map(|d| (f.name.clone(), d)))
                    .collect(),
            );
        }
    }
    let module = Parser::new("fn test(n: i64) -> Sym:\n    return Sym(a: n)\n")
        .parse()
        .expect("parse failed");
    let mut lowerer = Lowerer::new();
    lowerer.set_lenient_types(true);
    lowerer.set_strict_mode(false);
    lowerer.set_global_struct_defs(Arc::new(HashMap::from([(
        "Sym".to_string(),
        vec![
            ("a".to_string(), Type::Simple("i64".to_string())),
            ("gpc".to_string(), Type::Simple("i64".to_string())),
            ("tag".to_string(), Type::Simple("text".to_string())),
        ],
    )])));
    lowerer.set_global_struct_field_defaults(Arc::new(defaults));

    let lowered = lowerer.lower_module(&module).expect("lower failed");
    let body = format!("{:?}", lowered.functions[0].body);
    assert!(body.contains("Integer(12345)"), "omitted gpc must lower its declared default: {body}");
    assert!(!body.contains("kind: Nil"), "no omitted field may fall back to the nil tag: {body}");
}

// Regression for seed_untyped_byte_len_binding_raw_i64_misdecoded_2026_11_09
// (surfaced by PR #7883): `byte_len`, `byte_at`, `char_code_at` and
// `ord`/`codepoint`/`code_point` return a raw i64 from the runtime. When one
// is missing from a result-type table, an UNTYPED `val n = s.byte_len()` is
// typed ANY, MIR skips the int boxing, the raw word 20 prints as
// `<value:0x14>`, the raw word 1 as `nil`, and `a - b` on two such bindings
// is a tagged-arithmetic misdecode (2.0), so
// `while start <= value_len - needle_len` never terminates. The typed
// `val n: i64 = s.byte_len()` form only survives because the declared type
// forces an UnboxInt. #7174 closed the STRING-receiver table; the erased
// (`any`) receiver table still lacked `byte_len` and is what this pins.
#[test]
fn byte_len_and_raw_i64_text_builtins_infer_i64() {
    let module = parse_and_lower(
        r#"fn diff(value: text, needle: text) -> i64:
    val a = value.byte_len()
    val b = needle.byte_len()
    return a - b

fn byte_at_value(value: text) -> i64:
    val a = value.byte_at(0)
    return a

fn char_code(value: text) -> i64:
    val a = value.char_code_at(0)
    return a

fn ordinal(value: text) -> i64:
    val a = value.ord()
    return a

fn erased(value: any) -> i64:
    val a = value.byte_len()
    return a
"#,
    )
    .unwrap();

    for (name, method) in [
        ("diff", "byte_len"),
        ("byte_at_value", "byte_at"),
        ("char_code", "char_code_at"),
        ("ordinal", "ord"),
        ("erased", "byte_len"),
    ] {
        let function = module.functions.iter().find(|f| f.name == name).expect(name);
        let lets: Vec<_> = function
            .body
            .iter()
            .filter_map(|stmt| match stmt {
                HirStmt::Let { ty, value: Some(value), .. } => Some((*ty, value)),
                _ => None,
            })
            .collect();
        assert!(!lets.is_empty(), "{name}: expected an untyped `val` binding");
        for (local_ty, value) in &lets {
            assert!(
                matches!(&value.kind, HirExprKind::MethodCall { method: m, .. } if m == method),
                "{name}: binding must stay a `{method}` method call, got {:?}",
                value.kind
            );
            assert_eq!(value.ty, TypeId::I64, "{name}: `.{method}()` must infer i64, not ANY");
            assert_eq!(*local_ty, TypeId::I64, "{name}: the untyped local must be i64");
        }
    }

    // The exact #7883 loop-bound shape: the difference of two untyped
    // `byte_len` bindings must be an integer binary op, never a dynamic one.
    let diff = module.functions.iter().find(|f| f.name == "diff").unwrap();
    let returned = diff
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Return(Some(expr)) => Some(expr),
            _ => None,
        })
        .expect("diff must return a - b");
    assert!(matches!(returned.kind, HirExprKind::Binary { .. }), "{:?}", returned.kind);
    assert_eq!(returned.ty, TypeId::I64, "a - b on two untyped byte_len bindings must be i64");
}

// optional_as_cast_yields_zero_2026_11_09: `T? as <numeric>` outside `unsafe`
// must be a lowering error, not a value. Both engines produced a silent
// wrong number for it (interpreter: the `Option.Some` variant ORDINAL 0; JIT:
// the reinterpreted heap word). Narrowed forms and the `unsafe:` form stay
// admitted.
#[test]
fn optional_as_numeric_cast_is_rejected_outside_unsafe() {
    let mk = "fn mk(v: u64) -> u64?:\n    if v != 0:\n        v\n    else:\n        nil\n\n";

    // Function-returned `T?` (the shape that masked the acpi spec zero reads).
    let returned = parse_and_lower(&format!("{mk}fn bad() -> u64:\n    return mk(1) as u64\n"));
    let err = returned.expect_err("`mk(1) as u64` on a `u64?` must not lower");
    let msg = format!("{err}");
    assert!(msg.contains("SIMPLE_JIT_STRICT:"), "must carry the strict marker so the JIT cannot demote: {msg}");
    assert!(msg.contains("optional") && msg.contains("u64") && msg.contains("unsafe"), "{msg}");

    // Locally typed `T?`, float target, and `Option<T>` spelling: same rule.
    for (src, what) in [
        ("fn bad() -> u32:\n    val r: u32? = 45064\n    return r as u32\n", "local `u32?`"),
        (
            "fn bad() -> f64:\n    val r: f64? = 1.5\n    return r as f64\n",
            "float target",
        ),
        ("fn bad(r: Option<i64>) -> i64:\n    return r as i64\n", "`Option<i64>` spelling"),
    ] {
        assert!(parse_and_lower(src).is_err(), "{what}: `as` on an optional must be rejected");
    }

    // Narrowing first is fine, and so is the cast inside `unsafe:`.
    parse_and_lower(&format!("{mk}fn ok() -> u64:\n    return (mk(1) ?? 0) as u64\n"))
        .expect("`(mk(1) ?? 0) as u64` must lower");
    parse_and_lower(&format!("{mk}fn ok() -> u64:\n    unsafe:\n        return mk(1) as u64\n"))
        .expect("`mk(1) as u64` inside `unsafe:` must lower");
    // The unsafe depth must be restored after the block: a cast AFTER it is
    // rejected again.
    assert!(
        parse_and_lower(&format!(
            "{mk}fn bad() -> u64:\n    unsafe:\n        val x = mk(1) as u64\n    return mk(2) as u64\n"
        ))
        .is_err(),
        "unsafe depth must not leak past the block"
    );
    // Non-optional casts are untouched.
    parse_and_lower("fn ok(v: i64) -> u8:\n    return v as u8\n").expect("plain numeric cast must lower");
    // `any?` narrowed with `??` is plain `any`, so the recommended idiom
    // `(json_to_number(v) ?? 0) as i64` lowers; left typed `any?`, the
    // narrowing itself was rejected (the three spipe_knowledge_provider
    // callers surfaced by the corpus sweep).
    let module = parse_and_lower(
        "fn j(flag: bool) -> any?:\n    if flag:\n        42\n    else:\n        nil\n\nfn ok() -> i64:\n    return (j(true) ?? 0) as i64\n",
    )
    .expect("`(any? ?? 0) as i64` must lower");
    let ok = module.functions.iter().find(|f| f.name == "ok").unwrap();
    let cast = ok
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Return(Some(expr)) => Some(expr),
            _ => None,
        })
        .unwrap();
    assert!(matches!(&cast.kind, HirExprKind::Cast { expr, .. } if expr.ty == TypeId::ANY), "{:?}", cast.kind);
}

// `if val m = <generic T?>` must bind the PAYLOAD, so `m as i64` is the
// narrowed cast ERR-01 recommends. With `T` uninferred the subject is the
// registry optional over `any`, and the binding used to keep the optional
// type, so the very narrowing the diagnostic suggests was itself rejected.
// The un-narrowed generic cast must still be rejected.
// Bug: doc/08_tracking/bug/if_val_binding_from_generic_optional_stays_optional_err01_2026-11-13.md
#[test]
fn if_val_on_generic_optional_binds_payload_for_numeric_cast() {
    let pick = "fn pick<T>(v: T, ok: bool) -> T?:\n    if ok:\n        v\n    else:\n        nil\n\n";

    // Statement form, expression form, and `elif val`.
    for (body, what) in [
        (
            "fn ok() -> i64:\n    if val m = pick(41, true):\n        return (m as i64) + 1\n    return 0\n",
            "statement `if val`",
        ),
        (
            "fn ok() -> i64:\n    val r = if val m = pick(41, true): (m as i64) + 1 else: 0\n    return r\n",
            "expression `if val`",
        ),
        (
            "fn ok(f: bool) -> i64:\n    if f:\n        return 1\n    elif val m = pick(41, true):\n        return m as i64\n    return 0\n",
            "`elif val`",
        ),
        (
            "fn ok() -> i64:\n    var i = 0\n    var t = 0\n    while val m = pick(i, i < 3):\n        t = t + (m as i64)\n        i = i + 1\n    return t\n",
            "`while val`",
        ),
    ] {
        parse_and_lower(&format!("{pick}{body}"))
            .unwrap_or_else(|e| panic!("{what}: `m as i64` on the narrowed binding must lower: {e}"));
    }

    // Negative: the generic optional itself, un-narrowed, is still ERR-01.
    let err = parse_and_lower(&format!("{pick}fn bad() -> i64:\n    return pick(41, true) as i64\n"))
        .expect_err("`pick(..) as i64` on a generic `T?` must not lower");
    assert!(format!("{err}").contains("SIMPLE_JIT_STRICT:"), "{err}");
    let err = parse_and_lower(&format!(
        "{pick}fn bad() -> i64:\n    val m = pick(41, true)\n    return m as i64\n"
    ))
    .expect_err("a plain `val` of a generic `T?` is not narrowed");
    assert!(format!("{err}").contains("optional"), "{err}");
}

// The PipelineOp LLVM plugin transports an Option word, rather than narrowing
// its payload. Compile its actual production cast through the strict HIR owner.
#[test]
fn llvm_pipeline_optional_destination_keeps_narrow_unsafe_boundary() {
    let plugin = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../plugins/backend_llvm_lib/llvm_lib_translate_expr.spl"
    ))
    .replace("\r\n", "\n");
    let marker = "            val raw_dest_opt = unsafe(capabilities: [ffi]):\n";
    let start = plugin.find(marker).expect("PipelineOp raw destination boundary");
    let block = plugin[start..]
        .lines()
        .take(2)
        .map(|line| line.strip_prefix("        ").expect("match-arm indentation"))
        .collect::<Vec<_>>()
        .join("\n");
    let fixture = format!("fn pipeline(dest_opt: i64?) -> i64:\n{block}\n    raw_dest_opt\n");
    let module = parse_and_lower(&fixture).expect("production raw Option cast must lower");
    let function = module
        .functions
        .iter()
        .find(|function| function.name == "pipeline")
        .unwrap();
    let HirStmt::Let { value: Some(value), .. } = &function.body[0] else {
        panic!("expected raw destination binding");
    };
    assert_eq!(value.ty, TypeId::I64);
    let HirExprKind::UnsafeBlock {
        capabilities,
        statements,
    } = &value.kind
    else {
        panic!("raw conversion must retain its unsafe boundary");
    };
    assert_eq!(capabilities, &["ffi"]);
    assert_eq!(statements.len(), 1, "unsafe must contain only the raw cast");
    let original = "fn pipeline(dest_opt: i64?) -> i64:\n    dest_opt as i64\n";
    let error = parse_and_lower(original).expect_err("original safe optional cast must fail");
    assert!(format!("{error}").contains("SIMPLE_JIT_STRICT:"));
    let escaped = format!("fn pipeline(dest_opt: i64?) -> i64:\n{block}\n    dest_opt as i64\n");
    assert!(
        parse_and_lower(&escaped).is_err(),
        "unsafe scope must not leak to the next cast"
    );
    assert!(plugin.contains("ctx, mod_, builder, tm, raw_dest_opt, func as i64, call_args as i64,"));
}

#[test]
fn string_receiver_to_i32_family_result_is_typed_not_any() {
    // Bug row: jit_to_i32_returns_zero_and_leaks_mistagged_value_2026-08-26.
    // The HIR string-receiver result-type table typed `to_int`/`to_i64` but
    // omitted `to_i8`/`to_i16`/`to_i32`, so those calls fell through to
    // generic dynamic dispatch typed `TypeId::ANY`. MIR print-lowering only
    // BoxInts args with a known int type, so the raw narrowed word reached
    // `rt_println_value` and was decoded by bit pattern (`"42".to_i32()`
    // printed the f64 denormal of bit pattern 42).
    let module = parse_and_lower(
        "fn f():\n    val a = \"42\".to_i32()\n    val b = \"7\".to_i16()\n    val c = \"9\".to_i8()\n    val d = \"42\".to_i64()\n",
    )
    .unwrap();
    let func = module.functions.iter().find(|f| f.name == "f").unwrap();
    let tys: Vec<TypeId> = func
        .body
        .iter()
        .filter_map(|s| match s {
            HirStmt::Let { value: Some(v), .. } => Some(v.ty),
            _ => None,
        })
        .collect();
    assert_eq!(
        tys,
        vec![TypeId::I32, TypeId::I16, TypeId::I8, TypeId::I64],
        "string-receiver to_i32/to_i16/to_i8 must infer their widths like to_i64"
    );
}

// stage2_none_default_not_call_site_constant_2026-11-12: a `= None` default
// on a `T?` parameter is a call-site constant (omitting it must lower, as
// `= nil` always did); a `= None` default on a non-optional parameter is a
// declaration error; and safe code never passes a literal `None` to a
// non-optional parameter (nil/None only inside `unsafe`).
#[test]
fn none_default_is_constant_and_none_never_reaches_non_optional_param() {
    let fo = "fn fo(a: i64, b: i64? = None) -> i64:\n    a\n\n";
    parse_and_lower(&format!("{fo}fn main() -> i64:\n    fo(1) + fo(1, None)\n"))
        .expect("omitted and explicit None on an `i64?` parameter must lower");
    let err = parse_and_lower("fn bad(a: i64 = None) -> i64:\n    0\n")
        .expect_err("`= None` on a non-optional parameter must not lower");
    assert!(format!("{err}").contains("not declared optional"), "{err}");
    let f3 = "fn f3(a: i64, b: i64, c: i64) -> i64:\n    a\n\n";
    let err = parse_and_lower(&format!("{f3}fn main() -> i64:\n    f3(1, None, 3)\n"))
        .expect_err("a literal None at an `i64` parameter must not lower");
    assert!(format!("{err}").contains("passes None to argument 2"), "{err}");
    parse_and_lower(&format!("{f3}fn main() -> i64:\n    unsafe:\n        f3(1, None, 3)\n"))
        .expect("inside `unsafe:` the literal None is admitted");
}

// match_on_callable_scrutinee_silently_takes_first_arm_2026-11-14 (JIT
// residual): a constructor/type or function value bound to an enum-typed slot
// lowered, so the JIT ran `match` over it and fell silently to `case _:` (or
// matched `case Some(I8):` over `Kind?`). It must be a lowering error at every
// boundary the seed types: positional/named/forward-declared call arguments,
// `Kind?` parameters, typed `val`, and same-file class field initialisers.
#[test]
fn callable_or_type_value_never_lowers_into_an_enum_slot() {
    let decls = "class Vec4f:\n    x: i64\n\nenum Kind:\n    I8\n    F32\n\nclass Box:\n    k: Kind\n\nfn helper() -> i64:\n    1\n\n";
    let kind_name = "fn kind_name(k: Kind) -> text:\n    match k:\n        case I8: \"i8\"\n        case _: \"other\"\n\n";
    let kind_opt = "fn kind_opt(k: Kind?) -> text:\n    \"x\"\n\n";
    let rejected = [
        (format!("{decls}{kind_name}fn main():\n    print(kind_name(Vec4f))\n"), "argument 1 of `kind_name`", "the type `Vec4f`"),
        (format!("{decls}{kind_name}fn main():\n    print(kind_name(helper))\n"), "argument 1 of `kind_name`", "the function `helper`"),
        (format!("{decls}{kind_name}fn main():\n    print(kind_name(Kind))\n"), "argument 1 of `kind_name`", "the enum type `Kind`"),
        (format!("{decls}{kind_name}fn main():\n    print(kind_name(k: Vec4f))\n"), "argument 1 of `kind_name`", "the type `Vec4f`"),
        (
            format!("{decls}fn pair(n: i64, k: Kind) -> i64:\n    n\n\nfn main():\n    print(pair(k: Vec4f, n: 1))\n"),
            "argument 2 of `pair`",
            "the type `Vec4f`",
        ),
        (format!("{decls}fn main():\n    print(kind_name(Vec4f))\n\n{kind_name}"), "argument 1 of `kind_name`", "the type `Vec4f`"),
        (format!("{decls}{kind_opt}fn main():\n    print(kind_opt(Vec4f))\n"), "argument 1 of `kind_opt`", "the type `Vec4f`"),
        (format!("{decls}fn main():\n    val k: Kind = Vec4f\n"), "binding `k`", "the type `Vec4f`"),
        (format!("{decls}fn main():\n    val b = Box(k: helper)\n"), "field `Box.k`", "the function `helper`"),
        (
            format!("{decls}class Namer:\n    tag: i64\n    fn name(k: Kind) -> i64:\n        1\n\nfn main():\n    val n = Namer(tag: 1)\n    print(n.name(Vec4f))\n"),
            "argument 1 of `Namer.name`",
            "the type `Vec4f`",
        ),
    ];
    for (source, slot, found) in &rejected {
        let err = parse_and_lower(source).expect_err(&format!("must not lower:\n{source}"));
        let text = format!("{err}");
        assert!(
            text.contains("type mismatch") && text.contains(slot) && text.contains(found) && text.contains("enum `Kind`"),
            "wrong error for:\n{source}\n{text}"
        );
    }
    // Real enum values, a struct instance into a struct slot, and a function
    // into a fn-typed slot keep lowering.
    let admitted = format!(
        "{decls}{kind_name}{kind_opt}fn apply(f: fn() -> i64) -> i64:\n    f()\n\nfn main():\n    val k: Kind = Kind.F32\n    val v: Vec4f = Vec4f(x: 1)\n    val b = Box(k: Kind.I8)\n    print(kind_name(k))\n    print(kind_name(b.k))\n    print(kind_opt(Kind.I8))\n    print(apply(helper))\n    print(v.x)\n"
    );
    parse_and_lower(&admitted).expect("real enum values and matching slots must lower");
    // A variant spelled like its enum (`Token::Token`) is a value, not the
    // type; named arguments in swapped order still bind to the right slot.
    let same_named_variant = "enum Token:\n    Token\n    Other\n\nfn tok(t: Token) -> i64:\n    1\n\nfn pair(n: i64, k: Token) -> i64:\n    n\n\nfn main():\n    val t: Token = Token.Token\n    print(tok(Token.Token))\n    print(pair(k: Token.Other, n: 2))\n";
    parse_and_lower(same_named_variant).expect("a variant named like its enum is not a type reference");
}

/// A one-field record unit (`unit Name: T`) is erased to its scalar for HIR/JIT:
/// `.value` must not hit "cannot infer field type ... struct 'ANY'", and the
/// constructor must lower to the bare scalar rather than a class value.
#[test]
fn record_unit_is_erased_to_scalar() {
    let src = "unit Length: i64\n\nfn dbl(x: Length) -> i64:\n    x.value * 2\n\nfn add(a: Length, b: Length) -> Length:\n    a + b\n\nfn lt(a: Length, b: Length) -> bool:\n    a < b\n\nfn mk() -> Length:\n    Length(value: 3)\n\nfn mk2() -> Length:\n    Length(4)\n";
    let module = parse_and_lower(src).expect("record unit must lower without demotion");
    for name in ["dbl", "add", "lt", "mk", "mk2"] {
        assert!(module.functions.iter().any(|f| f.name == name), "{name} missing");
    }
    let mk = module.functions.iter().find(|f| f.name == "mk").unwrap();
    assert_eq!(mk.return_type, TypeId::I64, "unit return is the scalar type");
    let has_struct_init = mk
        .body
        .iter()
        .any(|s| matches!(s, HirStmt::Return(Some(e)) if matches!(e.kind, HirExprKind::StructInit { .. })));
    assert!(!has_struct_init, "unit constructor must not build a class value");
}

/// SPL-UNIT-002 must survive scalar erasure: HIR keeps unit identity through
/// checking, so the JIT path denies what the interpreter denies.
#[test]
fn record_unit_spl_unit_002_denied_through_hir() {
    let decls = "unit A: i64\nunit B: i64\n\n";
    let denied = [
        "fn f(x: A, y: B) -> i64:\n    (x + y).value\n",
        "fn f(x: A, y: B) -> bool:\n    x < y\n",
        "fn f(x: A) -> A:\n    x + 5\n",
        "fn f(x: A) -> A:\n    x - 1\n",
        "fn f(x: A) -> A:\n    x % 2\n",
        "fn f(x: A) -> bool:\n    x < 5\n",
        "fn f(x: A) -> bool:\n    x == 5\n",
        "fn f(n: i64, x: A) -> A:\n    n + x\n",
        "fn g(y: B) -> i64:\n    y.value\n\nfn f(x: A) -> i64:\n    g(x)\n",
    ];
    for body in denied {
        let err = parse_and_lower(&format!("{decls}{body}")).expect_err(&format!("must deny:\n{body}"));
        let text = format!("{err}");
        assert!(text.contains("SPL-UNIT-002") && text.contains("SIMPLE_JIT_STRICT"), "{body}\n{text}");
    }
    let allowed = [
        "fn f(x: A, y: A) -> A:\n    x + y\n",
        "fn f(x: A, y: A) -> A:\n    x - y\n",
        "fn f(x: A, y: A) -> i64:\n    (x * y).value\n",
        "fn f(x: A, y: A) -> i64:\n    (x / y).value\n",
        "fn f(x: A) -> A:\n    x * 3\n",
        "fn f(x: A) -> A:\n    3 * x\n",
        "fn f(x: A) -> A:\n    x / 2\n",
        "fn f(x: A, y: A) -> bool:\n    x < y\n",
        "fn f(x: A) -> bool:\n    x.value < 5\n",
        "fn f(x: A) -> i64:\n    x.value + 1\n",
        "fn g(y: A) -> i64:\n    y.value\n\nfn f(x: A) -> i64:\n    g(x)\n",
    ];
    for body in allowed {
        parse_and_lower(&format!("{decls}{body}")).unwrap_or_else(|e| panic!("must lower:\n{body}\n{e}"));
    }
}

fn assert_unit_002(decls: &str, denied: &[&str], allowed: &[&str]) {
    for body in denied {
        let err = parse_and_lower(&format!("{decls}{body}")).expect_err(&format!("must deny:\n{body}"));
        let text = format!("{err}");
        assert!(text.contains("SPL-UNIT-002") && text.contains("SIMPLE_JIT_STRICT"), "{body}\n{text}");
    }
    for body in allowed {
        parse_and_lower(&format!("{decls}{body}")).unwrap_or_else(|e| panic!("must lower:\n{body}\n{e}"));
    }
}

const UNIT_002_SHAPES: &str = "unit A: i64\nunit B: i64\n\nstruct P:\n    a: A\n    b: B\n    n: i64\n\nclass C:\n    a: A\n    b: B\n\n    fn get_a() -> A:\n        self.a\n\n    fn get_b() -> B:\n        self.b\n\n    fn take_b(y: B) -> i64:\n        y.value\n\n    static fn zero() -> A:\n        A(0)\n\nstruct Q:\n    p: P\n\nimpl Q:\n    fn inner_a() -> A:\n        self.p.a\n\n";

/// SPL-UNIT-002 follows struct and class field accesses, including `self.f`
/// and nested receivers.
#[test]
fn record_unit_spl_unit_002_field_access() {
    assert_unit_002(
        UNIT_002_SHAPES,
        &[
            "fn f(p: P) -> i64:\n    (p.a + p.b).value\n",
            "fn f(p: P) -> bool:\n    p.a < p.b\n",
            "fn f(p: P) -> A:\n    p.a + p.n\n",
            "fn f(p: P) -> A:\n    p.a + 1\n",
            "fn f(c: C, y: B) -> bool:\n    c.a == y\n",
            "fn f(q: Q, y: B) -> bool:\n    q.p.a == y\n",
            "fn f(x: A, y: B) -> bool:\n    val p = P(a: x, b: y, n: 1)\n    p.a < p.b\n",
        ],
        &[
            "fn f(p: P, x: A) -> A:\n    p.a + x\n",
            "fn f(p: P) -> i64:\n    p.a.value + p.b.value\n",
            "fn f(p: P) -> i64:\n    p.n + 1\n",
            "fn f(p: P) -> A:\n    p.a * p.n\n",
            "fn f(c: C, x: A) -> bool:\n    c.a < x\n",
            "fn f(q: Q, x: A) -> bool:\n    q.p.a == x\n",
        ],
    );
    // `self.a < self.b` inside a method is denied.
    let decls = "unit A: i64\nunit B: i64\n\n";
    assert_unit_002(
        decls,
        &["class C:\n    a: A\n    b: B\n\n    fn bad() -> bool:\n        self.a < self.b\n"],
        &["class C:\n    a: A\n    b: A\n\n    fn ok() -> bool:\n        self.a < self.b\n"],
    );
}

/// SPL-UNIT-002 follows method-call results (instance, static, impl) and
/// checks method arguments.
#[test]
fn record_unit_spl_unit_002_method_call() {
    let shapes = UNIT_002_SHAPES.replace("    fn mixed() -> bool:\n        self.a < self.b\n\n", "");
    assert_unit_002(
        &shapes,
        &[
            "fn f(c: C) -> bool:\n    c.get_a() < c.get_b()\n",
            "fn f(c: C, y: B) -> i64:\n    (c.get_a() + y).value\n",
            "fn f(c: C) -> A:\n    c.get_a() + 1\n",
            "fn f(y: B) -> bool:\n    C.zero() == y\n",
            "fn f(q: Q, y: B) -> bool:\n    q.inner_a() < y\n",
            "fn f(c: C, x: A) -> i64:\n    c.take_b(x)\n",
            "fn f(c: C) -> i64:\n    c.take_b(c.get_a())\n",
            "fn f(c: C, y: B) -> bool:\n    val r = c.get_a()\n    r < y\n",
        ],
        &[
            "fn f(c: C, x: A) -> A:\n    c.get_a() + x\n",
            "fn f(c: C) -> i64:\n    c.get_a().value + c.get_b().value\n",
            "fn f(x: A) -> bool:\n    C.zero() == x\n",
            "fn f(q: Q, x: A) -> bool:\n    q.inner_a() < x\n",
            "fn f(c: C, y: B) -> i64:\n    c.take_b(y)\n",
            "fn f(c: C) -> i64:\n    c.take_b(c.get_b())\n",
        ],
    );
}

/// SPL-UNIT-002 inside a lambda body (typed params) and through a
/// lambda-bound local (params and inferred result).
#[test]
fn record_unit_spl_unit_002_lambda() {
    assert_unit_002(
        "unit A: i64\nunit B: i64\n\n",
        &[
            "fn f() -> i64:\n    val g = fn(x: A, y: B): (x + y).value\n    0\n",
            "fn f(y: B) -> i64:\n    val g = fn(x: A): x < y\n    0\n",
            "fn f(x: A) -> i64:\n    val g = fn(x: B): x.value\n    g(x)\n",
            "fn f(x: A, y: B) -> bool:\n    val g = fn(v: A): v + v\n    g(x) < y\n",
            "fn f(x: A) -> A:\n    val g = fn(v: A): v\n    g(x) + 1\n",
        ],
        &[
            "fn f() -> i64:\n    val g = fn(x: A, y: A): (x + y).value\n    0\n",
            "fn f(x: A) -> i64:\n    val g = fn(v: A): v.value\n    g(x)\n",
            "fn f(x: A, y: A) -> bool:\n    val g = fn(v: A): v + v\n    g(x) < y\n",
            // An untyped lambda param shadows the outer unit local.
            "fn f(x: A, y: B) -> i64:\n    val g = fn(x): x + 1\n    0\n",
            // Lambda params do not leak into the enclosing function.
            "fn f(y: B) -> i64:\n    val g = fn(y: A): y.value\n    y.value\n",
        ],
    );
}

/// SPL-UNIT-002 on named arguments: free functions, methods, lambdas and
/// constructor fields bind by name, not by position.
#[test]
fn record_unit_spl_unit_002_named_args() {
    let decls = format!("{UNIT_002_SHAPES}fn g(p: A, q: B) -> i64:\n    p.value + q.value\n\n")
        .replace("    fn mixed() -> bool:\n        self.a < self.b\n\n", "");
    assert_unit_002(
        &decls,
        &[
            "fn f(x: A, y: B) -> i64:\n    g(p: y, q: x)\n",
            "fn f(x: A, y: B) -> i64:\n    g(q: x, p: x)\n",
            "fn f(x: A, y: B) -> i64:\n    g(x, q: x)\n",
            "fn f(c: C, x: A) -> i64:\n    c.take_b(y: x)\n",
            "fn f(x: A, y: B) -> P:\n    P(a: y, b: y, n: 1)\n",
            "fn f(x: A, y: B) -> P:\n    P(b: x, a: x, n: 1)\n",
            "fn f(p: P, x: A) -> P:\n    P(a: p.b, b: p.b, n: 1)\n",
        ],
        &[
            "fn f(x: A, y: B) -> i64:\n    g(p: x, q: y)\n",
            "fn f(x: A, y: B) -> i64:\n    g(q: y, p: x)\n",
            "fn f(x: A, y: B) -> i64:\n    g(x, q: y)\n",
            "fn f(c: C, y: B) -> i64:\n    c.take_b(y: y)\n",
            "fn f(x: A, y: B) -> P:\n    P(a: x, b: y, n: 1)\n",
            "fn f(x: A, y: B) -> P:\n    P(b: y, a: x, n: 1)\n",
            "fn f(p: P) -> P:\n    P(a: p.a, b: p.b, n: p.n)\n",
        ],
    );
}

/// Two same-named declarations with different signatures are ambiguous by
/// bare name, so neither is checked (no false SPL-UNIT-002).
#[test]
fn record_unit_spl_unit_002_ambiguous_signature_is_unchecked() {
    let mut lowerer = Lowerer::new();
    let parse_fn = |src: &str| {
        let module = simple_parser::Parser::new(src).parse().expect("parse");
        module
            .items
            .into_iter()
            .find_map(|n| match n {
                simple_parser::ast::Node::Function(f) => Some(f),
                _ => None,
            })
            .expect("function")
    };
    let a = parse_fn("fn g(y: A) -> A:\n    y\n");
    let b = parse_fn("fn g(y: B) -> B:\n    y\n");
    lowerer.register_unit_sig("g".to_string(), &a);
    lowerer.register_unit_sig("g".to_string(), &a);
    assert_eq!(lowerer.fn_sig_type_names["g"].1.as_deref(), Some("A"));
    lowerer.register_unit_sig("g".to_string(), &b);
    assert_eq!(lowerer.fn_sig_type_names["g"], (Vec::new(), None));
}

// method_call_on_result_returns_garbage_sentinel_2026-09-06: a method that is
// not a member of `Result` and is declared nowhere must be a strict lowering
// error naming the unwrap/match remedy, not `<value:0xffffffffffffffff>`.
#[test]
fn unknown_method_on_result_is_rejected() {
    let mk = "fn mk(ok: bool) -> Result<i64, text>:\n    if ok:\n        Ok(42)\n    else:\n        Err(\"nope\")\n\n";

    let err = parse_and_lower(&format!("{mk}fn bad() -> i64:\n    val r = mk(true)\n    return r.len()\n"))
        .expect_err("`.len()` on a Result must not lower");
    let msg = format!("{err}");
    assert!(msg.contains("SIMPLE_JIT_STRICT:"), "must not be demotable to the interpreter: {msg}");
    assert!(msg.contains("no method `len`") && msg.contains("unwrap or match"), "{msg}");

    // Real Result members and the unwrap-then-call form stay admitted.
    for body in [
        "return mk(true).unwrap()",
        "return mk(true).unwrap_or(0)",
        "if mk(true).is_ok():\n        return 1\n    return 0",
        "if mk(true).is_err():\n        return 1\n    return 0",
        "return mk(true).map(\\x: x + 1).unwrap_or(0)",
    ] {
        parse_and_lower(&format!("{mk}fn ok() -> i64:\n    {body}\n"))
            .unwrap_or_else(|e| panic!("`{body}` must lower: {e}"));
    }
}

// A free function taking a Result as its first parameter is reachable through
// UFCS (`r.describe()`); the unknown-method check must admit its bare name.
#[test]
fn ufcs_free_function_on_result_is_not_rejected() {
    let src = "fn mk(ok: bool) -> Result<i64, text>:\n    if ok:\n        Ok(42)\n    else:\n        Err(\"nope\")\n\nfn describe(r: Result<i64, text>) -> text:\n    \"result\"\n\nfn use_it() -> text:\n    val r = mk(true)\n    return r.describe()\n";
    parse_and_lower(src).unwrap_or_else(|e| panic!("UFCS free function on a Result must lower: {e}"));
}

#[test]
fn arrow_update_lowers_to_assign_in_stmt_and_block_in_value_position() {
    let src = "class Acc:\n    v: i64\n\nimpl Acc:\n    fn mma(self, a: i64, b: i64) -> Acc:\n        Acc(v: self.v + a * b)\n\nstruct SAcc:\n    v: i64\n\nimpl SAcc:\n    fn mma(self, a: i64, b: i64) -> SAcc:\n        SAcc(v: self.v + a * b)\n\nfn probe() -> i64:\n    var acc = Acc(v: 0)\n    acc->mma(2, 3)\n    var sacc = SAcc(v: 0)\n    val y = sacc->mma(2, 3)\n    acc.v + y.v\n";
    let module = parse_and_lower(src).expect("arrow update must lower");
    let func = module.functions.iter().find(|f| f.name == "probe").unwrap();
    assert!(
        matches!(func.body[1], HirStmt::Assign { .. }),
        "statement arrow update must lower to Assign, got {:?}",
        func.body[1]
    );
    let HirStmt::Let { value: Some(val_expr), .. } = &func.body[3] else {
        panic!("expected Let for value-position arrow update");
    };
    assert!(
        matches!(&val_expr.kind, HirExprKind::Block(stmts) if stmts.len() == 2 && matches!(stmts[0], HirStmt::Assign { .. })),
        "value-position arrow update must lower to Block([Assign, target]), got {:?}",
        val_expr.kind
    );
}

// Bug: compiled_free_len_call_wrong_value_2026-12-22.
#[test]
fn free_len_is_the_len_method_and_an_i64() {
    let returned = |source: &str| {
        let module = parse_and_lower_lenient(source).expect("free len fixture");
        let probe = module.functions.iter().find(|f| f.name == "probe").expect("probe");
        match probe.body.last() {
            Some(HirStmt::Return(Some(value))) => value.clone(),
            other => panic!("expected a return, got {other:?}"),
        }
    };
    for ty in ["[i64]", "[text]", "text", "any"] {
        let free = returned(&format!("fn probe(x: {ty}) -> i64:\n    return len(x)\n"));
        let method = returned(&format!("fn probe(x: {ty}) -> i64:\n    return x.len()\n"));
        assert_eq!(free.ty, TypeId::I64, "len({ty}) returns a raw i64");
        assert_eq!(format!("{:?}", free.kind), format!("{:?}", method.kind), "len({ty})");
    }
    let user = returned("fn len(x: i64) -> bool:\n    return x > 0\n\nfn probe(x: i64) -> bool:\n    return len(x)\n");
    assert_eq!(user.ty, TypeId::BOOL, "a declared len must win over the builtin");
}

// Bug: compiled_optional_len_wrong_value_2026-12-22.
#[test]
fn len_and_length_on_optional_are_rejected_while_unwrapped_forms_lower() {
    for (ty, expr) in [
        ("[i64]?", "len(o)"),
        ("[i64]?", "o.len()"),
        ("[i64]?", "o.length()"),
        ("[i64]?", "o.len"),
        ("[i64]?", "o.length"),
        ("text?", "len(o)"),
        ("text?", "o.len()"),
        ("text?", "o.len"),
        ("text?", "o.length"),
        ("Option<[i64]>", "len(o)"),
        ("Option<[i64]>", "o.len()"),
        ("Option<[i64]>", "o.len"),
        ("Option<[i64]>", "o.length"),
    ] {
        let err = parse_and_lower(&format!(
            "fn bad(o: {ty}) -> i64:\n    return {expr}\n"
        ))
        .expect_err(&format!("{expr} on {ty} must be rejected"));
        let msg = format!("{err}");
        assert!(msg.contains("SIMPLE_JIT_STRICT:"), "{ty} {expr}: {msg}");
        assert!(msg.contains("no method `") && msg.contains("Option<..>"), "{ty} {expr}: {msg}");
    }

    // An unrelated struct defining `len` must not bypass the Option check.
    let shadowed = "struct Box:\n    n: i64\n\nimpl Box:\n    fn len(self) -> i64:\n        self.n\n\nfn bad(o: [i64]?) -> i64:\n    return o.len()\n";
    let err = parse_and_lower(shadowed).expect_err("unrelated Box.len must not bypass Option.len rejection");
    assert!(format!("{err}").contains("Option<..>"), "{err}");

    // Unwrapped / coalesced / matched forms remain admitted.
    for body in [
        "return len(o!)",
        "return o.unwrap().len()",
        "return (o ?? []).len()",
        "if val Some(xs) = o:\n        return len(xs)\n    return 0",
    ] {
        parse_and_lower(&format!("fn ok(o: [i64]?) -> i64:\n    {body}\n"))
            .unwrap_or_else(|e| panic!("`{body}` must lower: {e}"));
    }
}
