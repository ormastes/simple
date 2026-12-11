//! #6953: an enum variant's discriminant must be its OWN enum's declaration
//! index, independent of which other enums declared the same variant name and
//! in what order they were registered in this process.
//!
//! Shape of the incident (integ4 Stage 2, 2026-11-16): `OptimizationLevel`
//! declares `Speed` at 5 and `OptLevel` declares it at 2. The seed's
//! process-global, variant-name-keyed registry answered `Speed` with whatever
//! it saw first (pinned 5, or a name hash once ambiguous), so a natively built
//! `match level: case Speed:` in `mir_opt/mod.spl` tested a hash while the
//! constructor produced 5 -> "match expression exhausted".
use crate::hir::lower::lowerer::Lowerer;
use crate::hir::HirModule;
use crate::module_resolver::ModuleResolver;
use crate::test_helpers::create_test_project;
use simple_parser::Parser;
use std::fs;

/// `backend_types.OptimizationLevel` shape: `Speed6953` at index 5.
const WIDE: &str = "enum Level6953:\n    NoOpt6953\n    Debug6953\n    Basic6953\n    Size6953\n    Standard6953\n    Speed6953\n    Aggressive6953\n";
/// `mir_opt.OptLevel` shape (same enum NAME, different order): `Speed6953` at 2.
const NARROW: &str = "enum Level6953:\n    NoOpt6953\n    Size6953\n    Speed6953\n    Aggressive6953\n";
/// A module that uses the WIDE enum, imported first by the entry.
const WIDE_USER: &str = "use wide.{Level6953}\n\nfn wide_probe() -> Level6953:\n    Level6953.Speed6953\n";

const ENTRY: &str = "use wide_user.{wide_probe}\nuse narrow.{Level6953}\n\n\
fn pick() -> Level6953:\n    Level6953.Speed6953\n\n\
fn rank_qualified(level: Level6953) -> i64:\n    match level:\n        case Level6953.NoOpt6953: 0\n        case Level6953.Size6953: 1\n        case Level6953.Speed6953: 2\n        case Level6953.Aggressive6953: 3\n\n\
fn rank_bare(level: Level6953) -> i64:\n    match level:\n        case NoOpt6953: 0\n        case Size6953: 1\n        case Speed6953: 2\n        case Aggressive6953: 3\n";

fn lower_entry(files: &[(&str, &str)], entry: &str) -> (HirModule, crate::mir::MirModule) {
    let dir = create_test_project();
    let src = dir.path().join("src");
    for (name, text) in files {
        fs::write(src.join(name), text).unwrap();
    }
    let ast = Parser::new(entry).parse().expect("parse entry");
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let hir = Lowerer::with_module_resolver(resolver, src.join("main.spl"))
        .lower_module(&ast)
        .expect("entry must lower to HIR");
    let mir = crate::mir::lower_to_mir(&hir).expect("entry must lower to MIR");
    (hir, mir)
}

/// Integer discriminants that a function's HIR match arms test, in arm order.
/// `rt_enum_check_variant(slot, enum_id, disc)` / `rt_try_is_absent(slot, enum_id, disc)` /
/// `rt_enum_check_discriminant(slot, disc)`.
fn tested_discriminants(hir: &HirModule, function: &str) -> Vec<i64> {
    let body = format!(
        "{:?}",
        hir.functions
            .iter()
            .find(|f| f.name == function)
            .unwrap_or_else(|| panic!("function {function} not lowered"))
            .body
    );
    let mut found = Vec::new();
    for (marker, skip) in [
        ("\"rt_enum_check_variant\"", 1usize),
        ("\"rt_try_is_absent\"", 1usize),
        ("\"rt_enum_check_discriminant\"", 0usize),
    ] {
        let mut rest = body.as_str();
        while let Some(at) = rest.find(marker) {
            rest = &rest[at + marker.len()..];
            let ints: Vec<i64> = rest
                .split("Integer(")
                .skip(1)
                .take(skip + 1)
                .map(|tail| tail[..tail.find(')').unwrap()].parse().unwrap())
                .collect();
            found.push((body.len() - rest.len(), ints[skip]));
        }
    }
    found.sort();
    found.into_iter().map(|(_, disc)| disc).collect()
}

fn pre_resolve_wide_order_in_this_process() {
    // Another module of the same build registered the WIDE order and a site
    // already asked for `Speed6953` by name before NARROW's declaration arrived.
    simple_runtime::value::register_enum_variants(
        ["NoOpt6953", "Debug6953", "Basic6953", "Size6953", "Standard6953", "Speed6953", "Aggressive6953"]
            .into_iter(),
    );
    let _ = simple_runtime::value::hash_variant_discriminant("Speed6953");
}

#[test]
fn match_arms_test_the_owning_enums_declared_indexes() {
    pre_resolve_wide_order_in_this_process();
    let (hir, _mir) = lower_entry(
        &[("wide.spl", WIDE), ("narrow.spl", NARROW), ("wide_user.spl", WIDE_USER)],
        ENTRY,
    );
    assert_eq!(tested_discriminants(&hir, "rank_qualified"), vec![0, 1, 2, 3]);
    assert_eq!(tested_discriminants(&hir, "rank_bare"), vec![0, 1, 2, 3]);
}

/// `case Copy(d) | Move(d):` over a subject whose variant names are also
/// declared, at other indexes, by a sibling enum (`MirInst` vs the many
/// `Copy`/`Move` declarers in the compiler). The arm test resolved the owner
/// through the subject type, but the per-alternative BINDING guard was lowered
/// with an erased slot type and fell back to the name-keyed registry.
const OR_BINDING: &str = "enum Inst6953:\n    Copy6953(v: i64)\n    Move6953(v: i64)\n\n\
enum Shadow6953:\n    Nop6953\n    Pad6953\n    Copy6953(v: i64)\n    Move6953(v: i64)\n\n\
fn dest_of(inst: Inst6953) -> i64:\n    match inst:\n        case Copy6953(d) | Move6953(d): d\n";

#[test]
fn or_pattern_binding_guards_test_the_subjects_declared_indexes() {
    let (hir, _mir) = lower_entry(&[], OR_BINDING);
    let mut tested = tested_discriminants(&hir, "dest_of");
    tested.sort();
    assert_eq!(tested, vec![0, 0, 1, 1], "arm test + binding guard, each for Copy6953(0) and Move6953(1)");
}

#[test]
fn constructor_carries_the_owning_enums_declared_index_into_mir() {
    pre_resolve_wide_order_in_this_process();
    let (_hir, mir) = lower_entry(
        &[("wide.spl", WIDE), ("narrow.spl", NARROW), ("wide_user.spl", WIDE_USER)],
        ENTRY,
    );
    let pick = mir.functions.iter().find(|f| f.name == "pick").expect("pick lowered");
    let carried: Vec<u32> = pick
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter())
        .filter_map(|inst| match inst {
            crate::mir::MirInst::EnumUnit { variant_name, discriminant, .. } if variant_name == "Speed6953" => {
                Some(*discriminant)
            }
            _ => None,
        })
        .collect();
    assert_eq!(carried, vec![2], "construction must agree with the match arms' owner index");
}

/// `case Wrap(Copy(d) | Move(d)):` -- the or-pattern sits in a PAYLOAD slot,
/// so its binding guard must be typed by the payload field type, not erased.
const NESTED_OR_BINDING: &str = "enum Inst6953:\n    Copy6953(v: i64)\n    Move6953(v: i64)\n\n\
enum Shadow6953:\n    Nop6953\n    Pad6953\n    Copy6953(v: i64)\n    Move6953(v: i64)\n\n\
enum Box6953:\n    Wrap6953(inner: Inst6953)\n\n\
fn inner_of(b: Box6953) -> i64:\n    match b:\n        case Wrap6953(Copy6953(d) | Move6953(d)): d\n";

#[test]
fn nested_or_pattern_binding_guards_use_the_payload_field_type() {
    let (hir, _mir) = lower_entry(&[], NESTED_OR_BINDING);
    let tested = tested_discriminants(&hir, "inner_of");
    assert!(!tested.is_empty(), "nested or-pattern must be tested");
    assert!(
        tested.iter().all(|disc| (0..2).contains(disc)),
        "every test must use a declared index (Wrap6953=0, Copy6953=0, Move6953=1), got {tested:?}"
    );
}

/// `backend_types.OptimizationLevel` vs `mir_opt.OptLevel`: DIFFERENTLY named
/// enums sharing `Speed6953` at 5 and 2 -- the actual integ4 pair.
const OPTIMIZATION_LEVEL: &str = "enum OptimizationLevel6953:\n    None6953\n    Debug6953\n    Basic6953\n    Size6953\n    Standard6953\n    Speed6953\n    Aggressive6953\n";
const OPT_LEVEL: &str = "enum OptLevel6953:\n    NoOpt6953\n    Size6953\n    Speed6953\n    Aggressive6953\n";
const TWO_NAMES_ENTRY: &str = "use backend_types.{OptimizationLevel6953}\nuse mir_opt.{OptLevel6953}\n\n\
fn backend_speed() -> OptimizationLevel6953:\n    OptimizationLevel6953.Speed6953\n\n\
fn opt_speed() -> OptLevel6953:\n    OptLevel6953.Speed6953\n\n\
fn pass_rank(level: OptLevel6953) -> i64:\n    match level:\n        case NoOpt6953: 0\n        case Size6953: 1\n        case Speed6953: 2\n        case Aggressive6953: 3\n";

#[test]
fn differently_named_enums_sharing_a_variant_keep_their_own_indexes() {
    pre_resolve_wide_order_in_this_process();
    let (hir, mir) = lower_entry(
        &[("backend_types.spl", OPTIMIZATION_LEVEL), ("mir_opt.spl", OPT_LEVEL)],
        TWO_NAMES_ENTRY,
    );
    assert_eq!(tested_discriminants(&hir, "pass_rank"), vec![0, 1, 2, 3]);
    let carried = |function: &str| -> Vec<u32> {
        mir.functions
            .iter()
            .find(|f| f.name == function)
            .unwrap_or_else(|| panic!("{function} lowered"))
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .filter_map(|inst| match inst {
                crate::mir::MirInst::EnumUnit { discriminant, .. } => Some(*discriminant),
                _ => None,
            })
            .collect()
    };
    assert_eq!(carried("backend_speed"), vec![5]);
    assert_eq!(carried("opt_speed"), vec![2]);
}

/// native_project's merged-name guard: a same-named enum seeded from the
/// global (union) table and marked merged must never answer an index, while
/// the same shape unmarked answers its declared index.
#[test]
fn merged_global_enum_never_answers_an_index() {
    use crate::hir::{HirType, TypeRegistry};
    let union = HirType::Enum {
        name: "Level6953".to_string(),
        variants: ["NoOpt6953", "Debug6953", "Size6953", "Speed6953"].iter().map(|v| (v.to_string(), None)).collect(),
        generic_params: vec![],
        is_generic_template: false,
        type_bindings: std::collections::HashMap::new(),
    };
    let mut registry = TypeRegistry::new();
    let id = registry.register_named("Level6953".to_string(), union);
    assert_eq!(registry.owned_or_unique_variant_discriminant(id, Some("Level6953"), "Speed6953"), Some(3));
    registry.mark_merged_enum(id);
    assert_eq!(registry.owned_or_unique_variant_discriminant(id, Some("Level6953"), "Speed6953"), None);
    assert_eq!(registry.owned_or_unique_variant_discriminant(crate::hir::TypeId::ANY, None, "Speed6953"), None);
}

/// `TraceLevel` (80.driver/trace_config.spl) declares `None` at 0. A user
/// enum's `None` is NOT the builtin Option's 1.
const TRACE: &str = "enum Trace6953:\n    None\n    Functions6953\n";

fn install_interpreter_enum(source: &str) {
    let ast = Parser::new(source).parse().expect("parse enum");
    for item in ast.items {
        if let simple_parser::Node::Enum(def) = item {
            crate::interpreter::GLOBAL_ENUMS.with(|cell| cell.borrow_mut().insert(def.name.clone(), std::sync::Arc::new(def)));
        }
    }
}

fn interp_enum(enum_name: &str, variant: &str) -> crate::value::Value {
    crate::value::Value::Enum { enum_name: enum_name.to_string(), variant: variant.to_string(), payload: None }
}

/// An interpreter-fallback fn returning `OptLevel.Speed` through
/// `compile_interp_call`: the bridge must box the OWNER's index, which the
/// native `case Speed:` tests.
#[test]
fn interpreter_bridge_boxes_the_owning_enums_declared_index() {
    pre_resolve_wide_order_in_this_process();
    install_interpreter_enum(NARROW);
    install_interpreter_enum(TRACE);
    let boxed = crate::runtime_bridge::value_to_runtime(&interp_enum("Level6953", "Speed6953"));
    assert_eq!(simple_runtime::value::rt_enum_discriminant(boxed), 2);
    let boxed = crate::runtime_bridge::value_to_runtime(&interp_enum("Trace6953", "None"));
    assert_eq!(simple_runtime::value::rt_enum_discriminant(boxed), 0, "user `None` is its owner's index");
    let boxed = crate::runtime_bridge::value_to_runtime(&interp_enum("Option", "None"));
    assert_eq!(simple_runtime::value::rt_enum_discriminant(boxed), 1, "builtin Option.None keeps its ABI value");
}

#[test]
fn interpreter_rt_enum_discriminant_answers_the_owning_enums_declared_index() {
    use crate::interpreter::interpreter_extern::enum_sffi::rt_enum_discriminant_fn;
    pre_resolve_wide_order_in_this_process();
    install_interpreter_enum(NARROW);
    install_interpreter_enum(TRACE);
    assert_eq!(rt_enum_discriminant_fn(&[interp_enum("Level6953", "Speed6953")]).unwrap(), crate::value::Value::Int(2));
    assert_eq!(rt_enum_discriminant_fn(&[interp_enum("Trace6953", "None")]).unwrap(), crate::value::Value::Int(0));
}

/// `.is_ok()` on a USER enum that declares `Ok` must test that enum's index,
/// not the builtin Result's 0.
const USER_OK: &str = "enum Probe6953:\n    Pending6953\n    Ok\n    Err\n\n\
fn probe_ok(p: Probe6953) -> bool:\n    p.is_ok()\n";

#[test]
fn is_ok_on_a_user_enum_tests_its_own_declared_index() {
    let (_hir, mir) = lower_entry(&[], USER_OK);
    let function = mir.functions.iter().find(|f| f.name == "probe_ok").expect("probe_ok lowered");
    let consts: Vec<i64> = function
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter())
        .filter_map(|inst| match inst {
            crate::mir::MirInst::ConstInt { value, .. } => Some(*value),
            _ => None,
        })
        .collect();
    // rt_enum_check_variant(p, <Probe6953's enum id>, <discriminant>): the
    // discriminant must be Probe6953.Ok's declared index 1, not Result.Ok's 0.
    let probe_id = i64::from(crate::codegen::shared::enum_runtime_type_id("Probe6953"));
    assert_eq!(consts, vec![probe_id, 1]);
}

/// `quic_udp_socket.UdpResult` declares `Err` at 2. A module that sees it and
/// handles an UNTYPED builtin Result (`r.is_err()`, `case Err(e):`) must still
/// test the builtin Result's 1 -- an erased subject is not a user enum.
const ERASED_BUILTIN_RESULT: &str = "enum UdpResult6953:\n    Pending6953\n    Sent6953\n    Err(code: i64)\n\n\
fn erased_is_err() -> bool:\n    val xs = []\n    val r = xs[0]\n    r.is_err()\n\n\
fn erased_is_ok() -> bool:\n    val xs = []\n    val r = xs[0]\n    r.is_ok()\n\n\
fn erased_case() -> i64:\n    val xs = []\n    val r = xs[0]\n    match r:\n        case Ok(v): 0\n        case Err(e): 1\n";

#[test]
fn erased_subject_with_builtin_variant_names_tests_the_builtin_index() {
    let (hir, _mir) = lower_entry(&[], ERASED_BUILTIN_RESULT);
    assert_eq!(tested_discriminants(&hir, "erased_is_err"), vec![1]);
    assert_eq!(tested_discriminants(&hir, "erased_is_ok"), vec![0]);
    assert_eq!(tested_discriminants(&hir, "erased_case"), vec![0, 1]);
}

/// Round 3 P2(a): `?` on a TYPED user enum must test that enum's own `Err`
/// index (2 here), not the builtin's 1 (which is `Sent6953`, so a sent
/// result propagated as the error).
const TYPED_TRY: &str = "enum UdpResult6953:\n    Pending6953\n    Sent6953\n    Err(code: i64)\n\n\
fn send() -> UdpResult6953:\n    UdpResult6953.Sent6953\n\n\
fn forward() -> UdpResult6953:\n    val r = send()?\n    UdpResult6953.Pending6953\n";

#[test]
fn try_on_a_typed_user_enum_tests_its_own_err_index() {
    let (hir, _mir) = lower_entry(&[], TYPED_TRY);
    assert_eq!(tested_discriminants(&hir, "forward"), vec![2]);
}

/// Regression: Fourth-pass `lower_import` previously re-ran `load_imported_types`
/// *after* Pass 1 and Pass 2 on flattened units, so `reassert_cached_enums`
/// mutated the surviving bare `HttpStatus` (`http_client_types`, variant `OK`)
/// in place back to `http_server/types.spl`'s `Ok` after `status_to_code` had
/// already been lowered against that `TypeId`. Both colliding enums must retain
/// their distinct variant lists through MIR lowering.
#[test]
fn flattened_use_reimport_does_not_overwrite_same_named_enum_after_lowering() {
    let dir = create_test_project();
    let src = dir.path().join("src");
    fs::write(
        src.join("srv_types.spl"),
        "enum HttpStatus:\n    Ok\n    Created\n\nfn srv_status() -> HttpStatus:\n    HttpStatus.Ok\n",
    )
    .unwrap();
    fs::write(
        src.join("srv_facade.spl"),
        "export use srv_types.{HttpStatus, srv_status}\n",
    )
    .unwrap();
    fs::write(
        src.join("cli_types.spl"),
        "enum HttpStatus:\n    OK\n    Created\n\npub fn cli_code(s: HttpStatus) -> i64:\n    if s == HttpStatus.OK:\n        return 200\n    0\n",
    )
    .unwrap();
    let entry_path = src.join("main.spl");
    fs::write(
        &entry_path,
        "use srv_facade.{HttpStatus, srv_status}\nuse cli_types.{cli_code}\n\nfn main() -> i64:\n    val s = HttpStatus.Ok\n    0\n",
    )
    .unwrap();

    let ast = crate::pipeline::module_loader::load_module_with_imports(
        &entry_path,
        &mut std::collections::HashSet::new(),
    )
    .expect("load flattened imports");

    let hir_lenient = crate::hir::lower_with_context_lenient_and_project_hint(&ast, &entry_path, None)
        .expect("lenient HIR lowering");
    crate::mir::lower_to_mir(&hir_lenient).expect("MIR lowering after lenient HIR");

    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src.clone());
    let mut lowerer = Lowerer::with_module_resolver(resolver, entry_path);
    lowerer.set_lenient_types(true);
    let (hir_ret, _) = lowerer.lower_module_with_return_types(&ast).expect("HIR with return types");
    crate::mir::lower_to_mir(&hir_ret).expect("MIR lowering after HIR with return types");
}

/// Regression for Stage 3a ARM64 `mir_lower` SIGSEGV (-139) in
/// `returned_struct_free_v1.spl:compute_struct_return_releases_v1`:
///
/// `case ExprKind.Loop(lb, _) | ExprKind.Block(lb):` in a module that ALSO
/// declares `struct Block { stmts: [i64] }`. Previously `bind_subpattern` and
/// `subpattern_condition_typed` called `is_real_enum_variant_name("Block")`,
/// ignoring both the explicit enum qualifier `ExprKind` and `slot.ty`:
/// - `Block(lb)` fell into `bind_struct_fields("Block", [(0, lb)])`, emitting
///   `FieldAccess` at offset 0 (the RuntimeEnum HeapHeader) instead of
///   `rt_enum_payload`;
/// - `bind_struct_fields` overwrote `ctx.locals[lb].ty` to `[i64]` (field 0 of
///   `struct Block`), causing MIR lowering to emit `rt_array_copy` on `lb` in
///   BOTH `Loop` and `Block` branches, which returned `RuntimeValue::NIL` (0x3)
///   and crashed with NULL deref on `lb.stmts.len()`.
const OR_VARIANT_COLLIDING_WITH_STRUCT: &str = concat!(
    "struct Block:\n",
    "    stmts: [i64]\n\n",
    "struct HirBlock:\n",
    "    stmts: [i64]\n",
    "    tag: i64\n\n",
    "enum ExprKind:\n",
    "    Loop(body: HirBlock, label: i64)\n",
    "    Block(body: HirBlock)\n",
    "    Other\n\n",
    "fn extract_qualified(k: ExprKind) -> i64:\n",
    "    var out: [HirBlock] = []\n",
    "    match k:\n",
    "        case ExprKind.Loop(lb, _) | ExprKind.Block(lb):\n",
    "            out = out.push(lb)\n",
    "        case _: ()\n",
    "    out.len()\n\n",
    "fn extract_unqualified(k: ExprKind) -> i64:\n",
    "    var out: [HirBlock] = []\n",
    "    match k:\n",
    "        case Loop(lb, _) | Block(lb):\n",
    "            out = out.push(lb)\n",
    "        case _: ()\n",
    "    out.len()\n\n",
    "enum Wrapper:\n",
    "    Wrap(inner: ExprKind)\n\n",
    "fn extract_nested(w: Wrapper) -> i64:\n",
    "    var out: [HirBlock] = []\n",
    "    match w:\n",
    "        case Wrapper.Wrap(ExprKind.Block(lb)):\n",
    "            out = out.push(lb)\n",
    "        case _: ()\n",
    "    out.len()\n",
);

#[test]
fn or_pattern_enum_variant_colliding_with_struct_uses_enum_payload_not_struct_field_access() {
    let (hir, mir) = lower_entry(&[], OR_VARIANT_COLLIDING_WITH_STRUCT);
    for fn_name in ["extract_qualified", "extract_unqualified", "extract_nested"] {
        let hir_fn = hir
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap_or_else(|| panic!("{fn_name} not lowered to HIR"));
        let body_dbg = format!("{:?}", hir_fn.body);
        assert!(
            !body_dbg.contains("FieldAccess"),
            "{fn_name}: enum variant `Block` must not be lowered as struct FieldAccess: {body_dbg}"
        );
        assert!(
            body_dbg.contains("\"rt_enum_payload\""),
            "{fn_name}: enum variant `Block` must extract payload via rt_enum_payload: {body_dbg}"
        );

        let lb_local = hir_fn
            .locals
            .iter()
            .find(|l| l.name == "lb")
            .unwrap_or_else(|| panic!("{fn_name}: missing local `lb`"));
        assert!(
            !matches!(hir.types.get(lb_local.ty), Some(crate::hir::HirType::Array { .. })),
            "{fn_name}: local `lb` must not be mistyped as Array (`[i64]` from struct Block), got {:?}",
            hir.types.get(lb_local.ty)
        );
        // `extract_array_or` takes `ks: [ExprKind]`, which legitimately emits
        // `rt_array_copy` for the array match subject itself; every other
        // function has no array subject and must emit zero `rt_array_copy` calls.
        if fn_name != "extract_array_or" {
            let mir_fn = mir
                .functions
                .iter()
                .find(|f| f.name == fn_name)
                .unwrap_or_else(|| panic!("{fn_name} not lowered to MIR"));
            let has_array_copy = mir_fn.blocks.iter().any(|b| {
                b.instructions.iter().any(|inst| {
                    matches!(
                        inst,
                        crate::mir::MirInst::Call { target, .. }
                            if target == &crate::mir::CallTarget::from_name("rt_array_copy")
                    )
                })
            });
            assert!(
                !has_array_copy,
                "{fn_name}: HirBlock binding `lb` must not be mistyped as [i64] and passed to rt_array_copy"
            );
        }
    }
    // Both qualified and unqualified Or-patterns must test Loop(0) and Block(1) in their binding guards.
    for fn_name in ["extract_qualified", "extract_unqualified"] {
        let mut tested = tested_discriminants(&hir, fn_name);
        tested.sort();
        assert_eq!(
            tested,
            vec![0, 0, 1, 1],
            "{fn_name}: arm test + binding guard must each test Loop(0) and Block(1), got {tested:?}"
        );
    }
    let mut nested_tested = tested_discriminants(&hir, "extract_nested");
    nested_tested.sort();
    assert_eq!(
        nested_tested,
        vec![0, 1],
        "extract_nested: must test Wrap(0) and Block(1), got {nested_tested:?}"
    );
}

#[test]
fn colliding_variant_in_expr_match_sequences_optional_and_any_uses_enum_payload() {
    const SRC: &str = concat!(
        "struct Block:\n",
        "    stmts: [i64]\n\n",
        "struct HirBlock:\n",
        "    stmts: [i64]\n",
        "    tag: i64\n\n",
        "enum ExprKind:\n",
        "    Loop(body: HirBlock, label: i64)\n",
        "    Block(body: HirBlock)\n",
        "    Other\n\n",
        "enum Wrapper:\n",
        "    Wrap(inner: ExprKind)\n",
        "    Items(items: [ExprKind])\n",
        "    Opt(opt_inner: ExprKind?)\n\n",
        "fn extract_expr_any(k: Any) -> i64:\n",
        "    val r = match k:\n",
        "        case ExprKind.Block(lb): lb.tag\n",
        "        case _: 0\n",
        "    r\n\n",
        "fn extract_any_or(k: Any) -> i64:\n",
        "    var out: [HirBlock] = []\n",
        "    match k:\n",
        "        case Block(lb) | Loop(lb, _):\n",
        "            out = out.push(lb)\n",
        "        case _: ()\n",
        "    out.len()\n\n",
        "fn extract_array_or(ks: [ExprKind]) -> i64:\n",
        "    var out: [HirBlock] = []\n",
        "    match ks:\n",
        "        case [Loop(lb, _) | Block(lb)]:\n",
        "            out = out.push(lb)\n",
        "        case _: ()\n",
        "    out.len()\n\n",
        "fn extract_tuple_or(pair: (ExprKind, i64)) -> i64:\n",
        "    var out: [HirBlock] = []\n",
        "    match pair:\n",
        "        case (Loop(lb, _) | Block(lb), _):\n",
        "            out = out.push(lb)\n",
        "        case _: ()\n",
        "    out.len()\n\n",
        "fn extract_nested_array(w: Wrapper) -> i64:\n",
        "    var out: [HirBlock] = []\n",
        "    match w:\n",
        "        case Wrapper.Items([Block(lb)]):\n",
        "            out = out.push(lb)\n",
        "        case _: ()\n",
        "    out.len()\n\n",
        "fn extract_opt_or(w: Wrapper) -> i64:\n",
        "    var out: [HirBlock] = []\n",
        "    match w:\n",
        "        case Wrapper.Opt(Loop(lb, _) | Block(lb)):\n",
        "            out = out.push(lb)\n",
        "        case _: ()\n",
        "    out.len()\n\n",
        "fn extract_nested_unqual(w: Wrapper) -> i64:\n",
        "    var out: [HirBlock] = []\n",
        "    match w:\n",
        "        case Wrapper.Wrap(Block(lb)):\n",
        "            out = out.push(lb)\n",
        "        case _: ()\n",
        "    out.len()\n\n",
        "fn extract_nested_or(w: Wrapper) -> i64:\n",
        "    var out: [HirBlock] = []\n",
        "    match w:\n",
        "        case Wrapper.Wrap(Loop(lb, _) | Block(lb)):\n",
        "            out = out.push(lb)\n",
        "        case _: ()\n",
        "    out.len()\n",
    );
    let (hir, mir) = lower_entry(&[], SRC);
    // Expression-form match on `Any` with qualified `ExprKind.Block(lb)` must
    // test discriminant 1 (not treat Block as an irrefutable class pattern) and
    // extract payload via `rt_enum_payload` without `rt_array_copy`.
    let expr_any_tested = tested_discriminants(&hir, "extract_expr_any");
    assert_eq!(
        expr_any_tested,
        vec![1],
        "extract_expr_any: qualified ExprKind.Block on Any must emit discriminant test 1, got {expr_any_tested:?}"
    );
    let expr_any_hir = hir.functions.iter().find(|f| f.name == "extract_expr_any").unwrap();
    let expr_any_dbg = format!("{:?}", expr_any_hir.body);
    assert!(
        expr_any_dbg.contains("\"rt_enum_payload\""),
        "extract_expr_any: must extract payload via rt_enum_payload: {expr_any_dbg}"
    );

    // Every statement-form case below pushes `lb: HirBlock` without reading fields
    // off `lb`, so ZERO FieldAccess expressions and ZERO rt_array_copy calls may appear.
    for fn_name in [
        "extract_any_or",
        "extract_array_or",
        "extract_tuple_or",
        "extract_nested_array",
        "extract_opt_or",
        "extract_nested_unqual",
        "extract_nested_or",
    ] {
        let hir_fn = hir
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap_or_else(|| panic!("{fn_name} not lowered to HIR"));
        let body_dbg = format!("{:?}", hir_fn.body);
        assert!(
            !body_dbg.contains("FieldAccess"),
            "{fn_name}: enum variant `Block` must not be lowered as struct FieldAccess: {body_dbg}"
        );
        assert!(
            body_dbg.contains("\"rt_enum_payload\""),
            "{fn_name}: enum variant `Block` must extract payload via rt_enum_payload: {body_dbg}"
        );
        let lb_local = hir_fn
            .locals
            .iter()
            .find(|l| l.name == "lb")
            .unwrap_or_else(|| panic!("{fn_name}: missing local `lb`"));
        assert!(
            !matches!(hir.types.get(lb_local.ty), Some(crate::hir::HirType::Array { .. })),
            "{fn_name}: local `lb` must not be mistyped as Array (`[i64]` from struct Block), got {:?}",
            hir.types.get(lb_local.ty)
        );
        // `extract_array_or` takes `ks: [ExprKind]`, which legitimately emits
        // `rt_array_copy` for the array match subject itself; every other
        // function has no array subject and must emit zero `rt_array_copy` calls.
        if fn_name != "extract_array_or" {
            let mir_fn = mir
                .functions
                .iter()
                .find(|f| f.name == fn_name)
                .unwrap_or_else(|| panic!("{fn_name} not lowered to MIR"));
            let has_array_copy = mir_fn.blocks.iter().any(|b| {
                b.instructions.iter().any(|inst| {
                    matches!(
                        inst,
                        crate::mir::MirInst::Call { target, .. }
                            if target == &crate::mir::CallTarget::from_name("rt_array_copy")
                    )
                })
            });
            assert!(
                !has_array_copy,
                "{fn_name}: HirBlock binding `lb` must not be mistyped as [i64] and passed to rt_array_copy"
            );
        }
    }
    let mut any_or_tested = tested_discriminants(&hir, "extract_any_or");
    any_or_tested.sort();
    assert_eq!(
        any_or_tested,
        vec![0, 0, 1, 1],
        "extract_any_or: must test Loop(0) and Block(1) in both arm and binder guards, got {any_or_tested:?}"
    );
}

#[test]
fn positional_struct_subpattern_still_binds_struct_fields() {
    const SRC: &str = concat!(
        "struct Pt6953:\n",
        "    x: i64\n",
        "    y: i64\n\n",
        "enum Bag6953:\n",
        "    Items(pts: [Pt6953])\n\n",
        "fn first_sum(b: Bag6953) -> i64:\n",
        "    match b:\n",
        "        case Items([Pt6953(a, c)]): a + c\n",
        "        case _: 0\n",
    );
    let (hir, _mir) = lower_entry(&[], SRC);
    let hir_fn = hir.functions.iter().find(|f| f.name == "first_sum").expect("first_sum lowered");
    let body_dbg = format!("{:?}", hir_fn.body);
    assert!(
        body_dbg.contains("FieldAccess"),
        "positional struct subpattern Pt6953(a, c) must still bind via FieldAccess: {body_dbg}"
    );
}

#[test]
fn aliased_cross_module_enum_patterns_test_canonical_enum_ids() {
    let types = "pub enum Literal:\n    Float(f64)\n    Int(i64)\n\n\
                 pub enum Pattern:\n    Literal(Literal)\n    Wild\n\n\
                 pub fn make() -> Result<Pattern, text>:\n    Ok(Pattern.Literal(Literal.Float(2.5)))\n";
    let entry = "use types.{Pattern as IPattern, Literal as ILiteral, make}\n\n\
                 fn check() -> f64:\n    match make():\n        case Ok(IPattern.Literal(ILiteral.Float(x))): x\n        case _: -1.0\n";
    let (hir, mir) = lower_entry(&[("types.spl", types)], entry);
    let enum_name = |suffix: &str| {
        hir.types
            .iter()
            .find_map(|(_, ty)| match ty {
                crate::hir::HirType::Enum { name, .. }
                    if name == suffix || name.ends_with(&format!("__{suffix}")) || name.ends_with(&format!(".{suffix}")) =>
                {
                    Some(name.clone())
                }
                _ => None,
            })
            .unwrap_or_else(|| panic!("{suffix} enum registered"))
    };
    let pattern_name = enum_name("Pattern");
    let literal_name = enum_name("Literal");
    let function = mir.functions.iter().find(|f| f.name == "check").expect("check lowered");
    let mut consts = std::collections::HashMap::new();
    let mut checked_ids = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst {
                crate::mir::MirInst::ConstInt { dest, value } => {
                    consts.insert(*dest, *value);
                }
                crate::mir::MirInst::Call { target, args, .. } if target.name() == "rt_enum_check_variant" => {
                    checked_ids.push(*consts.get(&args[1]).expect("enum id operand must be a ConstInt"));
                }
                _ => {}
            }
        }
    }
    let pattern_id = i64::from(crate::codegen::shared::enum_runtime_type_id(&pattern_name));
    let literal_id = i64::from(crate::codegen::shared::enum_runtime_type_id(&literal_name));
    assert!(
        checked_ids.contains(&pattern_id),
        "Ok(IPattern.Literal(...)) must test canonical Pattern id {pattern_id}, got {checked_ids:?}"
    );
    assert!(
        checked_ids.contains(&literal_id),
        "nested ILiteral.Float must test canonical Literal id {literal_id}, got {checked_ids:?}"
    );
}
