use super::mangle_mir;
use crate::hir::TypeId;
use crate::mir::{MirFunction, MirInst, MirModule, VReg, Visibility};
use std::collections::{HashMap, HashSet};

fn function(name: &str) -> MirFunction {
    MirFunction::new(name.to_string(), TypeId::I64, Visibility::Private)
}

fn load(name: &str) -> MirInst {
    MirInst::GlobalLoad {
        dest: VReg(0),
        global_name: name.to_string(),
        ty: TypeId::I64,
    }
}

fn bind(module: &mut MirModule, suffixes: HashMap<String, Vec<String>>) {
    mangle_mir(
        module,
        "probe__ports",
        false,
        &HashMap::new(),
        &HashSet::new(),
        &HashMap::new(),
        &suffixes,
    );
}

fn reference_name(instruction: &MirInst) -> &str {
    match instruction {
        MirInst::GlobalLoad { global_name, .. } | MirInst::GlobalStore { global_name, .. } => global_name,
        _ => panic!("expected global function/value reference"),
    }
}

#[test]
fn local_function_values_resolve_before_ambiguous_imported_suffixes() {
    let mut module = MirModule::new();
    let mut caller = function("make_port");
    caller.blocks[0].instructions.push(load("_gpu"));
    caller.blocks[0].instructions.push(MirInst::GlobalStore {
        global_name: "_gpu".to_string(),
        value: VReg(0),
        ty: TypeId::I64,
    });
    module.functions = vec![function("_gpu"), caller];
    // Imported bindings also populate the per-module suffix index. A global
    // suffix map alone would leave the local suffix unique and miss the bug.
    mangle_mir(
        &mut module,
        "probe__ports",
        false,
        &HashMap::from([
            ("one_gpu".to_string(), "one___gpu".to_string()),
            ("two_gpu".to_string(), "two___gpu".to_string()),
        ]),
        &HashSet::new(),
        &HashMap::new(),
        &HashMap::from([(
            "_gpu".to_string(),
            vec!["one___gpu".to_string(), "two___gpu".to_string()],
        )]),
    );
    assert_eq!(module.functions[0].name, "probe__ports___gpu");
    for instruction in &module.functions[1].blocks[0].instructions {
        assert_eq!(reference_name(instruction), module.functions[0].name);
    }
}

#[test]
fn private_spl_function_definitions_keep_their_module_owner() {
    let mut module = MirModule::new();
    let mut caller = function("make_manifest");
    caller.blocks[0].instructions.push(load("spl_language_manifest"));
    module.functions = vec![function("spl_language_manifest"), caller];
    bind(&mut module, HashMap::new());
    assert_eq!(module.functions[0].name, "probe__ports__spl_language_manifest");
    assert_eq!(
        reference_name(&module.functions[1].blocks[0].instructions[0]),
        module.functions[0].name
    );
}

#[test]
fn local_rt_function_values_resolve_before_runtime_prefix_classification() {
    let mut module = MirModule::new();
    let mut caller = function("make_executor");
    caller.blocks[0].instructions.push(load("rt_hal_unavailable_spawn"));
    module.functions = vec![function("rt_hal_unavailable_spawn"), caller];
    bind(&mut module, HashMap::new());
    assert_eq!(module.functions[0].name, "probe__ports__rt_hal_unavailable_spawn");
    assert_eq!(
        reference_name(&module.functions[1].blocks[0].instructions[0]),
        module.functions[0].name
    );
}

#[test]
fn real_local_global_precedes_a_same_named_function() {
    let mut module = MirModule::new();
    // ABI globals are intentionally not in local_global_mangled. Ownership
    // still protects them from the newly module-owned private function name.
    module.globals.push(("spl_reserved".to_string(), TypeId::I64, true));
    module.local_globals.insert("spl_reserved".to_string());
    let mut caller = function("read_reserved");
    caller.blocks[0].instructions.push(load("spl_reserved"));
    module.functions = vec![function("spl_reserved"), caller];
    bind(&mut module, HashMap::new());
    assert_eq!(module.functions[0].name, "probe__ports__spl_reserved");
    assert_eq!(module.globals[0].0, "spl_reserved");
    assert_eq!(
        reference_name(&module.functions[1].blocks[0].instructions[0]),
        "spl_reserved"
    );
}

#[test]
fn explicit_exports_globals_and_extern_abi_symbols_remain_bare() {
    let mut module = MirModule::new();
    let mut exported = function("spl_exported");
    exported.attributes.push("export".to_string());
    let mut global = function("spl_global");
    global.attributes.push("global".to_string());
    let mut foreign = function("spl_ordered_key_cmp");
    foreign.blocks.clear();
    module.extern_fn_names.insert(foreign.name.clone());
    let mut caller = function("abi_refs");
    caller.blocks[0].instructions = vec![load("spl_exported"), load("spl_global"), load("spl_ordered_key_cmp")];
    module.functions = vec![exported, global, foreign, caller];
    bind(&mut module, HashMap::new());
    let expected = ["spl_exported", "spl_global", "spl_ordered_key_cmp"];
    for (index, name) in expected.iter().enumerate() {
        assert_eq!(module.functions[index].name, *name);
        assert_eq!(
            reference_name(&module.functions[3].blocks[0].instructions[index]),
            *name
        );
    }
}

#[test]
fn entry_main_keeps_the_canonical_spl_main_abi() {
    let mut module = MirModule::new();
    module.functions.push(function("main"));
    mangle_mir(
        &mut module,
        "probe",
        true,
        &HashMap::new(),
        &HashSet::new(),
        &HashMap::new(),
        &HashMap::new(),
    );
    assert_eq!(module.functions[0].name, "spl_main");
}

#[test]
fn actual_callback_fixture_function_metadata_does_not_shadow_lexical_owners() {
    use crate::hir::Lowerer;
    use crate::mir::lower_to_mir;
    use simple_parser::Parser;

    let source = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../test/fixtures/native/symbol_owner_binding/probe/ports.spl");
    let text = std::fs::read_to_string(source).unwrap();
    let ast = Parser::new(&text).parse().unwrap();
    let hir = Lowerer::new().lower_module(&ast).unwrap();
    let mut mir = lower_to_mir(&hir).unwrap();
    for name in ["_gpu", "rt_hal_unavailable_spawn"] {
        assert!(mir.local_globals.contains(name), "real HIR registers function metadata");
        assert!(
            !mir.globals.iter().any(|(global, _, _)| global == name),
            "function metadata is not a data declaration"
        );
    }
    bind(&mut mir, HashMap::new());
    for name in ["_gpu", "rt_hal_unavailable_spawn"] {
        let owner = format!("probe__ports__{name}");
        assert!(mir.functions.iter().any(|function| function.name == owner));
        let loads: Vec<_> = mir
            .functions
            .iter()
            .flat_map(|function| &function.blocks)
            .flat_map(|block| &block.instructions)
            .filter_map(|instruction| match instruction {
                MirInst::GlobalLoad { global_name, .. } if global_name.ends_with(name) => Some(global_name),
                _ => None,
            })
            .collect();
        assert_eq!(loads.len(), 2, "real make_gpu_port/maybe_port must reference {name}");
        assert!(
            loads.iter().all(|target| *target == &owner),
            "actual callback refs: {loads:?}"
        );
    }
}

// ---- Sibling split-part facade calls (bug mangler_bare_extern_sibling_split_part) ----
//
// A free helper defined in one `_CamelCase/` split-part file and called from a
// sibling split-part file reaches the caller only through the parent facade's
// wildcard re-export, so use_map/import_map carry no entry for it. The only
// resolution path is the closure-wide suffix index; when the name is defined
// several times in the closure the mangler must pick the definition whose module
// path shares the longest prefix with the caller, and must never emit it bare.

const SIMD_CALLER: &str = "semantics__lint___SimdOpportunityLint__arithmetic_checks";
const SIMD_SIBLING: &str = "semantics__lint___SimdOpportunityLint__loop_analysis";

fn call(name: &str) -> MirInst {
    MirInst::Call {
        dest: None,
        target: crate::mir::CallTarget::Pure(name.to_string()),
        args: vec![],
    }
}

fn called_name(instruction: &MirInst) -> &str {
    match instruction {
        MirInst::Call { target, .. } => target.name(),
        _ => panic!("expected call"),
    }
}

/// Run `mangle_mir` for a caller in `prefix` that calls each of `callees`.
/// Returns (resolved call names, unresolved count).
fn mangle_calls(
    prefix: &str,
    callees: &[&str],
    ambiguous: &[&str],
    suffixes: &[(&str, Vec<&str>)],
) -> (Vec<String>, usize) {
    let mut module = MirModule::new();
    let mut caller = function("lint_simd_elementwise_add");
    caller.blocks[0].instructions = callees.iter().map(|c| call(c)).collect();
    module.functions = vec![caller];
    let ambiguous: HashSet<String> = ambiguous.iter().map(|s| s.to_string()).collect();
    let suffix_index: HashMap<String, Vec<String>> = suffixes
        .iter()
        .map(|(k, v)| (k.to_string(), v.iter().map(|s| s.to_string()).collect()))
        .collect();
    let unresolved = mangle_mir(
        &mut module,
        prefix,
        false,
        &HashMap::new(),
        &ambiguous,
        &HashMap::new(),
        &suffix_index,
    );
    let names = module.functions[0].blocks[0]
        .instructions
        .iter()
        .map(|i| called_name(i).to_string())
        .collect();
    (names, unresolved)
}

#[test]
fn ambiguous_private_helper_resolves_to_sibling_split_part() {
    let sibling = format!("{SIMD_SIBLING}___find_substr");
    let (names, unresolved) = mangle_calls(
        SIMD_CALLER,
        &["_find_substr"],
        &["_find_substr"],
        &[(
            "_find_substr",
            vec![
                "gc_async_mut__gpu__browser_engine__html_tokenizer___find_substr",
                sibling.as_str(),
                "tools__duplicate_check__math_utils___find_substr",
            ],
        )],
    );
    assert_eq!(names, vec![sibling]);
    assert_eq!(unresolved, 0);
}

#[test]
fn ambiguous_public_helper_resolves_to_sibling_split_part() {
    // Same shape as the private case but without the leading underscore: the
    // facade-crossing defect is not specific to `_`-prefixed names
    // (`run_test_api_server_with_inject` failed the same way).
    let sibling = format!("{SIMD_SIBLING}__strip_manifest_blocks");
    let (names, unresolved) = mangle_calls(
        SIMD_CALLER,
        &["strip_manifest_blocks"],
        &["strip_manifest_blocks"],
        &[(
            "strip_manifest_blocks",
            vec!["tools__coverage__manifest__strip_manifest_blocks", sibling.as_str()],
        )],
    );
    assert_eq!(names, vec![sibling]);
    assert_eq!(unresolved, 0);
}

#[test]
fn unique_sibling_helper_resolves_through_suffix_index() {
    let sibling = format!("{SIMD_SIBLING}__only_here");
    let (names, unresolved) = mangle_calls(
        SIMD_CALLER,
        &["only_here"],
        &[],
        &[("only_here", vec![sibling.as_str()])],
    );
    assert_eq!(names, vec![sibling]);
    assert_eq!(unresolved, 0);
}

#[test]
fn ambiguous_helper_without_a_closer_sibling_is_not_guessed() {
    // Two unrelated definitions, neither sharing a module prefix with the
    // caller: there is no sound pick, so the call must stay unresolved (and be
    // counted) rather than bind to an arbitrary owner.
    let (names, unresolved) = mangle_calls(
        "app__cli__main",
        &["_find_substr"],
        &["_find_substr"],
        &[(
            "_find_substr",
            vec!["lib__text___find_substr", "tools__dup__math___find_substr"],
        )],
    );
    assert_eq!(names, vec!["_find_substr".to_string()]);
    assert_eq!(unresolved, 1);
}

#[test]
fn ambiguous_helper_with_tied_siblings_is_not_guessed() {
    let (names, unresolved) = mangle_calls(
        SIMD_CALLER,
        &["_find_substr"],
        &["_find_substr"],
        &[(
            "_find_substr",
            vec![
                "semantics__lint___SimdOpportunityLint__loop_analysis___find_substr",
                "semantics__lint___SimdOpportunityLint__byte_checks___find_substr",
            ],
        )],
    );
    assert_eq!(names, vec!["_find_substr".to_string()]);
    assert_eq!(unresolved, 1);
}

/// Todo 1128: run the real per-unit pipeline (`build_import_map`, per-file
/// use map, HIR, MIR, `mangle_mir`) over a two-file project and return each
/// unit's mangled MIR.
fn compile_units(files: &[(&str, &str)]) -> Vec<MirModule> {
    use crate::pipeline::native_project::imports::{build_import_map, build_suffix_index, build_use_map_from_ast};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().to_path_buf();
    let sources: Vec<(std::path::PathBuf, String)> = files
        .iter()
        .map(|(name, text)| {
            let path = root.join(name);
            std::fs::write(&path, text).unwrap();
            (path, text.to_string())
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
            mir
        })
        .collect()
}

fn call_targets(module: &MirModule) -> Vec<String> {
    module
        .functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter_map(|i| match i {
            MirInst::Call { target, .. } => Some(target.name().to_string()),
            _ => None,
        })
        .collect()
}

/// Todo 1128: `@extern("runtime", "rt_getpid")` is parsed as an attribute
/// (`extern` is a known attribute name), so a bodied stub must bind the
/// runtime symbol: no module-mangled body in the definer, and both the
/// definer's own call and the importer's call target `rt_getpid`.
#[test]
fn bodied_extern_runtime_attribute_binds_runtime_symbol_across_units() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64:\n    7\n\nfn local_pid() -> i64:\n    my_pid()\n";
    let main = "use defs.{my_pid}\n\nfn main():\n    val a = my_pid()\n    print \"{a}\"\n";
    let units = compile_units(&[("defs.spl", defs), ("main.spl", main)]);
    let (definer, importer) = (&units[0], &units[1]);
    let bodies: Vec<&str> = definer
        .functions
        .iter()
        .filter(|f| !f.blocks.is_empty())
        .map(|f| f.name.as_str())
        .collect();
    assert!(!bodies.iter().any(|n| n.ends_with("my_pid")), "stub body kept: {bodies:?}");
    assert!(!bodies.contains(&"rt_getpid"), "runtime symbol defined as a body: {bodies:?}");
    assert!(definer.extern_fn_names.contains("rt_getpid"), "{:?}", definer.extern_fn_names);
    assert!(call_targets(definer).iter().any(|t| t == "rt_getpid"), "{:?}", call_targets(definer));
    let importer_calls = call_targets(importer);
    assert!(importer_calls.iter().any(|t| t == "rt_getpid"), "{importer_calls:?}");
    assert!(!importer_calls.iter().any(|t| t.ends_with("my_pid")), "{importer_calls:?}");
}

/// The named form `@extern(name: "rt_getpid")` binds the same way.
#[test]
fn bodied_extern_named_attribute_binds_runtime_symbol() {
    let defs = "@extern(name: \"rt_getpid\")\nfn my_pid() -> i64:\n    7\n";
    let main = "use defs.{my_pid}\n\nfn main():\n    val a = my_pid()\n    print \"{a}\"\n";
    let units = compile_units(&[("defs.spl", defs), ("main.spl", main)]);
    assert!(units[0].functions.iter().all(|f| f.blocks.is_empty() || !f.name.ends_with("my_pid")));
    assert!(call_targets(&units[1]).iter().any(|t| t == "rt_getpid"), "{:?}", call_targets(&units[1]));
}

/// A non-runtime ABI kind with `name:` is not a runtime binding, exactly as on
/// the decorator path: `@extern("bare", name: "rt_getpid")` keeps its body.
#[test]
fn bodied_extern_non_runtime_kind_with_name_keeps_its_body() {
    let defs = "@extern(\"bare\", name: \"rt_getpid\")\nfn my_pid() -> i64:\n    7\n";
    let main = "use defs.{my_pid}\n\nfn main():\n    val a = my_pid()\n    print \"{a}\"\n";
    let units = compile_units(&[("defs.spl", defs), ("main.spl", main)]);
    assert!(
        units[0].functions.iter().any(|f| !f.blocks.is_empty() && f.name.ends_with("my_pid")),
        "body dropped: {:?}",
        units[0].functions.iter().map(|f| &f.name).collect::<Vec<_>>()
    );
    assert!(!call_targets(&units[1]).iter().any(|t| t == "rt_getpid"), "{:?}", call_targets(&units[1]));
}

/// Todo 1128 part 2: a BODY-LESS `@extern("runtime", "rt_getpid") fn my_pid()`
/// parses to `Node::Extern`; the alias target must reach the call/link symbol
/// in both the declaring unit and an importer, never the self-named `my_pid`
/// (which native-build backs with a weak unresolved-symbol stub).
#[test]
fn bodyless_extern_runtime_alias_binds_target_symbol_across_units() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64\n\nfn local_pid() -> i64:\n    my_pid()\n";
    let main = "use defs.{my_pid}\n\nfn main():\n    val a = my_pid()\n    print \"{a}\"\n";
    let units = compile_units(&[("defs.spl", defs), ("main.spl", main)]);
    let (definer, importer) = (&units[0], &units[1]);
    assert!(definer.extern_fn_names.contains("rt_getpid"), "{:?}", definer.extern_fn_names);
    let definer_calls = call_targets(definer);
    assert!(definer_calls.iter().any(|t| t == "rt_getpid"), "{definer_calls:?}");
    assert!(!definer_calls.iter().any(|t| t.ends_with("my_pid")), "{definer_calls:?}");
    assert!(importer.extern_fn_names.contains("rt_getpid"), "{:?}", importer.extern_fn_names);
    let importer_calls = call_targets(importer);
    assert!(importer_calls.iter().any(|t| t == "rt_getpid"), "{importer_calls:?}");
    assert!(!importer_calls.iter().any(|t| t.ends_with("my_pid")), "{importer_calls:?}");
}

/// The named form `@extern(name: "rt_getpid")` on a body-less declaration.
#[test]
fn bodyless_extern_named_alias_binds_target_symbol() {
    let defs = "@extern(name: \"rt_getpid\")\nfn my_pid() -> i64\n";
    let main = "use defs.{my_pid}\n\nfn main():\n    val a = my_pid()\n    print \"{a}\"\n";
    let units = compile_units(&[("defs.spl", defs), ("main.spl", main)]);
    let calls = call_targets(&units[1]);
    assert!(calls.iter().any(|t| t == "rt_getpid"), "{calls:?}");
    assert!(!calls.iter().any(|t| t.ends_with("my_pid")), "{calls:?}");
}

/// A non-runtime ABI kind is not an alias: `@extern("bare", "rt_getpid")`
/// keeps calling the declared name, as does a plain `@extern` with no target.
#[test]
fn bodyless_extern_non_runtime_kind_or_no_target_keeps_declared_name() {
    for attr in ["@extern(\"bare\", \"rt_getpid\")", "@extern(\"bare\", name: \"rt_getpid\")", "@extern"] {
        let defs = format!("{attr}\nfn my_pid() -> i64\n\nfn local_pid() -> i64:\n    my_pid()\n");
        let main = "use defs.{my_pid}\n\nfn main():\n    val a = my_pid()\n    print \"{a}\"\n";
        let units = compile_units(&[("defs.spl", &defs), ("main.spl", main)]);
        for unit in &units {
            let calls = call_targets(unit);
            assert!(!calls.iter().any(|t| t == "rt_getpid"), "{attr}: {calls:?}");
            assert!(calls.iter().any(|t| t == "my_pid"), "{attr}: {calls:?}");
        }
    }
}

/// The `extern fn` keyword form carries the same `@extern(...)` attribute.
#[test]
fn bodyless_extern_keyword_form_alias_binds_target_symbol() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nextern fn my_pid() -> i64\n";
    let main = "use defs.{my_pid}\n\nfn main():\n    val a = my_pid()\n    print \"{a}\"\n";
    let units = compile_units(&[("defs.spl", defs), ("main.spl", main)]);
    let calls = call_targets(&units[1]);
    assert!(calls.iter().any(|t| t == "rt_getpid"), "{calls:?}");
    assert!(!calls.iter().any(|t| t.ends_with("my_pid")), "{calls:?}");
}

/// An import rename (`use defs.{my_pid as p}`) reaches the link symbol in
/// both units. (Extern function VALUES, `val f = my_pid; f()`, are rejected by
/// HIR lowering for every extern, aliased or not, so they are not covered.)
#[test]
fn bodyless_extern_alias_via_import_rename() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64\n\nfn local_pid() -> i64:\n    my_pid()\n";
    let main = "use defs.{my_pid as p}\n\nfn main():\n    val a = p()\n    print \"{a}\"\n";
    let units = compile_units(&[("defs.spl", defs), ("main.spl", main)]);
    for unit in &units {
        assert!(unit.extern_fn_names.contains("rt_getpid"), "{:?}", unit.extern_fn_names);
    }
    let calls = call_targets(&units[1]);
    assert!(calls.iter().any(|t| t == "rt_getpid"), "{calls:?}");
    assert!(!calls.iter().any(|t| t == "p" || t.ends_with("my_pid")), "{calls:?}");
}

/// Review of todo 1128 part 2: a bodied local function that shadows a
/// glob-imported alias keeps its own body; the alias rename must not hijack
/// it (a plain `extern fn my_pid` import behaves the same way).
#[test]
fn bodyless_extern_alias_does_not_hijack_shadowing_local_function() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64\n";
    let main = "use defs.*\n\nfn my_pid() -> i64:\n    42\n\nfn main():\n    val a = my_pid()\n    print \"{a}\"\n";
    let units = compile_units(&[("defs.spl", defs), ("main.spl", main)]);
    let calls = call_targets(&units[1]);
    assert!(!calls.iter().any(|t| t == "rt_getpid"), "{calls:?}");
    assert!(calls.iter().any(|t| t.ends_with("my_pid")), "{calls:?}");
    assert!(
        units[1].functions.iter().any(|f| !f.blocks.is_empty() && f.name.ends_with("my_pid")),
        "local body dropped: {:?}",
        units[1].functions.iter().map(|f| &f.name).collect::<Vec<_>>()
    );
}

/// An aliased extern used as a VALUE keeps the declared name, so codegen
/// gives the same "used as a value" refusal as a plain extern instead of an
/// unresolved-identifier error on the link symbol. Only calls are renamed.
#[test]
fn bodyless_extern_alias_value_use_keeps_declared_name() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64\n\nfn apply(f: fn() -> i64) -> i64:\n    f()\n\nfn use_it() -> i64:\n    apply(my_pid)\n";
    let units = compile_units(&[("defs.spl", defs)]);
    let loads: Vec<String> = units[0]
        .functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|b| b.instructions.iter())
        .filter_map(|i| match i {
            MirInst::GlobalLoad { global_name, .. } => Some(global_name.clone()),
            _ => None,
        })
        .collect();
    assert!(!loads.iter().any(|t| t == "rt_getpid"), "{loads:?}");
    assert!(loads.iter().any(|t| t.ends_with("my_pid")), "{loads:?}");
}

#[test]
fn native_explicit_abi_names_survive_hir_runtime_target_isolation() {
    for attr in ["export", "global"] {
        let mut module = MirModule::new();
        let target = "rt_exported_target_1141";
        let isolated = crate::interpreter::flatten_owner_mangled_name("<entry>", target);
        let mut exported = function(&isolated);
        exported.attributes.push(attr.into());
        let mut alias = function("explicit_runtime_import");
        alias.attributes.push(format!("extern_runtime_name={target}"));
        alias.blocks.clear();
        let mut caller = function("ref_owner");
        caller.blocks[0].instructions = vec![load(&isolated)];
        module.functions = vec![exported, alias, caller];
        bind(&mut module, HashMap::new());
        assert_eq!(module.functions[0].name, target);
        assert_eq!(reference_name(&module.functions[2].blocks[0].instructions[0]), target);
    }
}
