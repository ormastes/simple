//! Todo 927 (1): a variant-test body (`rt_is_some` / `rt_is_none` /
//! `rt_enum_check_variant`) defined in one compilation unit must never be the
//! target another unit's variant tests bind to.
//!
//! The wrapped-release planner disables releases only in the unit that
//! defines such a body (`defines_variant_test_body`, todo 898 c): that check
//! sees the unit's own functions, never another unit's. So the invariant is
//! checked on the real per-unit pipeline (`build_import_map`, per-file use
//! map, HIR, MIR, `mangle_mir`): a unit that emits wrapped releases has no
//! variant-test call whose target is a body symbol another unit defines.

use crate::pipeline::native_project::imports::{build_import_map, build_suffix_index, build_use_map_from_ast};
use super::mangle_mir;
use crate::mir::{MirInst, VARIANT_TESTS};
use std::collections::HashSet;

/// Caller unit: releases the wrapped array once its variant test has run.
const CALLER: &str = r#"
struct Memo:
    length: i64

fn find(n: i64) -> [Memo]?:
    if n > 0:
        return Some([Memo(length: n), Memo(length: n + 1)])
    nil

fn load(n: i64) -> Result<[Memo], text>:
    if n > 0:
        return Ok([Memo(length: n), Memo(length: n + 1)])
    Err("bad")

fn probe_some(n: i64) -> bool:
    val r = find(n)
    r.is_some()

fn probe_none(n: i64) -> bool:
    val r = find(n)
    r.is_none()

fn probe_ok(n: i64) -> bool:
    val r = load(n)
    r.is_ok()
"#;

/// (variant test, a body for it that keeps the box it is asked about).
const KEEPING_BODIES: &[(&str, &str)] = &[
    ("rt_is_some", "fn rt_is_some(o: [i64]?) -> bool:\n    KEEP = o\n    true\n"),
    ("rt_is_none", "fn rt_is_none(o: [i64]?) -> bool:\n    KEEP = o\n    false\n"),
    (
        "rt_enum_check_variant",
        "fn rt_enum_check_variant(o: Result<[i64], text>, e: i64, d: i64) -> bool:\n    KEEP_RES = o\n    true\n",
    ),
];

/// Extern declarations matching [`KEEPING_BODIES`].
fn extern_decl(name: &str) -> String {
    match name {
        "rt_enum_check_variant" => "extern fn rt_enum_check_variant(value: i64, e: i64, d: i64) -> bool".to_string(),
        _ => format!("extern fn {name}(value: i64) -> bool"),
    }
}

struct Unit {
    /// Body symbols this unit defines after mangling.
    defines: HashSet<String>,
    /// Variant-test call targets after mangling.
    variant_calls: Vec<String>,
    /// `rt_array_free` calls in the caller's `probe_*` functions.
    releases: usize,
    /// Variant-test `InterpCall` targets after mangling (see [`compile_injected`]).
    interp_calls: Vec<String>,
    /// Variant-test `GlobalLoad` names after mangling (see [`compile_injected`]).
    global_loads: Vec<String>,
    /// Variant-test `global_init_functions` targets after mangling (see [`compile_injected`]).
    init_functions: Vec<String>,
}

fn compile(files: &[(&str, String)]) -> Vec<Unit> {
    compile_injected(files, &[])
}

/// [`compile`], but first appends an interpreter-fallback call and a
/// function-value load of each of `inject` to every unit's first function
/// (todo 1111): those are the `InterpCall` / `GlobalLoad` routes of
/// `mangle_mir`, which source alone does not reliably produce.
fn compile_injected(files: &[(&str, String)], inject: &[&str]) -> Vec<Unit> {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().to_path_buf();
    let sources: Vec<(std::path::PathBuf, String)> = files
        .iter()
        .map(|(name, text)| {
            let path = root.join(name);
            std::fs::write(&path, text).unwrap();
            (path, text.clone())
        })
        .collect();
    crate::test_helpers::forget_probed_listings();
    let imports = build_import_map(&sources, &[root.clone()], &root);
    let suffix_index = build_suffix_index(&imports.all_mangled);
    sources
        .iter()
        .map(|(path, text)| {
            let ast = simple_parser::Parser::new(text).parse().unwrap();
            let use_map = build_use_map_from_ast(&ast, &imports.all_mangled, &imports.re_exports);
            let resolver = crate::module_resolver::ModuleResolver::new(root.clone(), root.clone());
            let mut lowerer = crate::hir::Lowerer::with_module_resolver(resolver, path.clone());
            lowerer.set_strict_mode(false);
            lowerer.set_lenient_types(true);
            let (hir, _) = lowerer.lower_module_with_return_types(&ast).unwrap();
            let mut mir =
                crate::mir::lower_to_mir_with_global_trait_impls_and_word_lane(&hir, &imports.trait_impls, false, false)
                    .unwrap();
            if let Some(block) = mir.functions.iter_mut().find(|f| !f.blocks.is_empty()).map(|f| &mut f.blocks[0]) {
                for name in inject {
                    block.instructions.push(MirInst::InterpCall {
                        dest: None,
                        func_name: name.to_string(),
                        args: vec![],
                        boxed_result: false,
                    });
                    block.instructions.push(MirInst::GlobalLoad {
                        dest: crate::mir::VReg(9999),
                        global_name: name.to_string(),
                        ty: crate::hir::TypeId::I64,
                    });
                }
            }
            for name in inject {
                mir.global_init_functions
                    .insert(format!("__variant_init_{name}"), name.to_string());
            }
            let prefix = crate::codegen::common_backend::module_prefix_from_path(path, &root);
            mangle_mir(
                &mut mir,
                &prefix,
                false,
                &imports.map,
                &imports.ambiguous,
                &use_map,
                &suffix_index,
            );
            let is_variant = |n: &str| VARIANT_TESTS.iter().any(|t| n == *t || n.ends_with(&format!("__{t}")));
            let insts = || mir.functions.iter().flat_map(|f| f.blocks.iter()).flat_map(|b| b.instructions.iter());
            let interp_calls = insts()
                .filter_map(|i| match i {
                    MirInst::InterpCall { func_name, .. } if is_variant(func_name) => Some(func_name.clone()),
                    _ => None,
                })
                .collect();
            let global_loads = insts()
                .filter_map(|i| match i {
                    MirInst::GlobalLoad { global_name, .. } if is_variant(global_name) => Some(global_name.clone()),
                    _ => None,
                })
                .collect();
            let init_functions = mir
                .global_init_functions
                .values()
                .filter(|n| is_variant(n))
                .cloned()
                .collect();
            let calls = |pred: &dyn Fn(&str) -> bool| -> Vec<String> {
                mir.functions
                    .iter()
                    .flat_map(|f| f.blocks.iter())
                    .flat_map(|b| b.instructions.iter())
                    .filter_map(|i| match i {
                        MirInst::Call { target, .. } if pred(target.name()) => Some(target.name().to_string()),
                        _ => None,
                    })
                    .collect()
            };
            let releases = mir
                .functions
                .iter()
                .filter(|f| f.name.contains("probe_"))
                .flat_map(|f| f.blocks.iter())
                .flat_map(|b| b.instructions.iter())
                .filter(|i| matches!(i, MirInst::Call { target, .. } if target.name() == "rt_array_free"))
                .count();
            Unit {
                defines: mir
                    .functions
                    .iter()
                    .filter(|f| !f.blocks.is_empty())
                    .map(|f| f.name.clone())
                    .collect(),
                variant_calls: calls(&|n| VARIANT_TESTS.iter().any(|t| n == *t || n.ends_with(&format!("__{t}")))),
                releases,
                interp_calls,
                global_loads,
                init_functions,
            }
        })
        .collect()
}

/// Panics when a releasing unit's variant test binds another unit's body.
fn assert_no_cross_unit_binding(units: &[Unit], case: &str) {
    for (i, unit) in units.iter().enumerate() {
        if unit.releases == 0 {
            continue;
        }
        for (j, other) in units.iter().enumerate() {
            if i == j {
                continue;
            }
            for call in &unit.variant_calls {
                assert!(
                    !other.defines.contains(call),
                    "{case}: unit {i} frees a wrapped value but its variant test `{call}` binds unit {j}'s body"
                );
            }
        }
    }
}

/// Definer unit: the body plus its own variant tests of every kind.
fn definer(extra: &str) -> String {
    format!(
        "var KEEP: [i64]? = nil\nvar KEEP_RES: Result<[i64], text> = Err(\"none\")\n\n\
         fn own_some(o: [i64]?) -> bool:\n    o.is_some()\n\n\
         fn own_none(o: [i64]?) -> bool:\n    o.is_none()\n\n\
         fn own_ok(r: Result<[i64], text>) -> bool:\n    r.is_ok()\n\n{extra}"
    )
}

/// The definer's own variant tests of `name` bind its own (mangled) body,
/// never the runtime: codegen binds a unit-local body and
/// `defines_variant_test_body` already turned this unit's releases off.
fn assert_definer_binds_own_body(units: &[Unit], name: &str, case: &str) {
    let own = format!("a__{name}");
    assert!(units[0].defines.contains(&own), "{case}: {:?}", units[0].defines);
    assert!(
        units[0].variant_calls.iter().any(|c| *c == own),
        "{case}: the definer's own `{name}` tests must bind its body: {:?}",
        units[0].variant_calls
    );
    assert!(
        !units[0].variant_calls.iter().any(|c| c == name),
        "{case}: no own `{name}` test may stay on the runtime symbol: {:?}",
        units[0].variant_calls
    );
}

#[test]
fn caller_alone_still_releases() {
    let units = compile(&[("b.spl", CALLER.to_string())]);
    assert_eq!(units[0].releases, 3, "sanity: every caller probe frees its wrapped array");
    assert!(
        units[0].variant_calls.iter().all(|c| VARIANT_TESTS.contains(&c.as_str())),
        "{:?}",
        units[0].variant_calls
    );
}

/// `extern fn` beside the body kept the body's raw runtime symbol, which is
/// exactly the symbol the caller's variant test names.
#[test]
fn extern_beside_body_does_not_capture_another_units_variant_test() {
    for (name, body) in KEEPING_BODIES {
        let a = definer(&format!("{}\n\n{body}", extern_decl(name)));
        let units = compile(&[("a.spl", a), ("b.spl", CALLER.to_string())]);
        let case = format!("extern beside {name} body");
        assert_eq!(units[1].releases, 3, "{case}: the caller keeps its releases");
        assert_no_cross_unit_binding(&units, &case);
        assert_definer_binds_own_body(&units, name, &case);
    }
}

/// A mangled body reached through an authored `use` import of the name.
#[test]
fn imported_body_does_not_capture_another_units_variant_test() {
    for (name, body) in KEEPING_BODIES {
        let a = definer(&format!("pub {body}"));
        let b = format!("use a.{{{name}}}\n{CALLER}");
        let units = compile(&[("a.spl", a), ("b.spl", b)]);
        let case = format!("use import of {name}");
        assert_eq!(units[1].releases, 3, "{case}: the caller keeps its releases");
        assert_no_cross_unit_binding(&units, &case);
        assert_definer_binds_own_body(&units, name, &case);
    }
}

/// A plain mangled body that no other unit imports never was a hazard.
#[test]
fn unimported_body_stays_unit_local() {
    for (name, body) in KEEPING_BODIES {
        let a = definer(&format!("pub {body}"));
        let units = compile(&[("a.spl", a), ("b.spl", CALLER.to_string())]);
        let case = format!("unimported {name} body");
        assert_eq!(units[1].releases, 3, "{case}");
        assert_no_cross_unit_binding(&units, &case);
        assert_definer_binds_own_body(&units, name, &case);
    }
}

/// Residual, pinned: an `@export` body is a declared runtime implementation
/// (`os/kernel/arch/arm32/runtime_value_shims.spl`). It keeps the raw runtime
/// symbol on purpose, so other units' variant tests do link to it; it must
/// honour the runtime contract (read the box only).
#[test]
fn exported_body_keeps_the_raw_runtime_symbol() {
    let (name, body) = KEEPING_BODIES[0];
    let a = definer(&format!("@export(\"C\")\n{body}"));
    let units = compile(&[("a.spl", a), ("b.spl", CALLER.to_string())]);
    assert!(units[0].defines.contains(name), "{:?}", units[0].defines);
    assert!(units[1].variant_calls.iter().any(|c| c == name));
}

/// Todo 1111: the interpreter-fallback (`InterpCall`) and function-value
/// (`GlobalLoad`) routes follow the direct-call rule. A `use a.{rt_is_some}`
/// import must not rebind the importer's references to the definer's body:
/// they stay on the runtime symbol, while the definer's own references still
/// bind its own body. `route` picks the [`Unit`] field under test.
fn assert_imported_body_not_captured(route: &str, field: fn(&Unit) -> &Vec<String>) {
    for (name, body) in KEEPING_BODIES {
        let a = definer(&format!("pub {body}"));
        let b = format!("use a.{{{name}}}\n{CALLER}");
        let units = compile_injected(&[("a.spl", a), ("b.spl", b)], &[name]);
        let case = format!("{route} after use import of {name}");
        let own = format!("a__{name}");
        assert!(units[0].defines.contains(&own), "{case}: {:?}", units[0].defines);
        assert_eq!(field(&units[1]), &vec![name.to_string()], "{case}: importer");
        assert_eq!(field(&units[0]), &vec![own], "{case}: definer");
    }
}

#[test]
fn imported_body_does_not_capture_interp_call() {
    assert_imported_body_not_captured("InterpCall", |u| &u.interp_calls);
}

#[test]
fn imported_body_does_not_capture_function_value() {
    assert_imported_body_not_captured("GlobalLoad", |u| &u.global_loads);
}

/// A module global initialised with a variant-test function value
/// (`global_init_functions`) follows the `MirInst::Call` rule too.
#[test]
fn imported_body_does_not_capture_global_init_function() {
    assert_imported_body_not_captured("global_init_functions", |u| &u.init_functions);
}

/// Todo 1111, unchanged behaviour: an `@export` body keeps the raw runtime
/// symbol on every route.
#[test]
fn exported_body_keeps_raw_symbol_for_interp_call_and_function_value() {
    let (name, body) = KEEPING_BODIES[0];
    let a = definer(&format!("@export(\"C\")\n{body}"));
    let units = compile_injected(&[("a.spl", a), ("b.spl", CALLER.to_string())], &[name]);
    for unit in &units {
        assert_eq!(unit.interp_calls, vec![name.to_string()]);
        assert_eq!(unit.global_loads, vec![name.to_string()]);
        assert_eq!(unit.init_functions, vec![name.to_string()]);
    }
}
