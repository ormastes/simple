// An explicit (selective) import binding outranks any glob layer, in either
// `use` order; two glob layers offering one name report every distinct
// binding so the caller can refuse the ambiguous call.
// doc/08_tracking/bug/seed_interp_glob_evicts_selective_import_and_option_arg_unchecked_2026-12-08.md

fn gp_surface(names: &[&str]) -> Arc<ModuleTable> {
    let mut own = DictMap::new();
    for name in names {
        own.insert((*name).to_string(), Value::Int(1));
    }
    Arc::new(ModuleTable::new(Arc::new(own), Vec::new()))
}

fn gp_get(bindings: &ModuleBindings, name: &str) -> Option<(Arc<str>, String)> {
    bindings.get(name).map(|b| b.into_owned())
}

#[test]
fn explicit_import_survives_a_later_glob_layer() {
    let mut b = ModuleBindings::default();
    b.insert("probe".to_string(), (Arc::from("text_mod"), "probe".to_string()));
    b.push_layer(Arc::from("opt_mod"), gp_surface(&["probe", "other"]), None);
    assert_eq!(gp_get(&b, "probe"), Some((Arc::from("text_mod"), "probe".to_string())));
    // A name only the glob provides still resolves through it.
    assert_eq!(gp_get(&b, "other"), Some((Arc::from("opt_mod"), "other".to_string())));
    assert!(b.layer_bindings("probe").is_empty());
}

#[test]
fn explicit_import_beats_an_earlier_glob_layer() {
    let mut b = ModuleBindings::default();
    b.push_layer(Arc::from("opt_mod"), gp_surface(&["probe"]), None);
    b.insert("probe".to_string(), (Arc::from("text_mod"), "probe".to_string()));
    assert_eq!(gp_get(&b, "probe"), Some((Arc::from("text_mod"), "probe".to_string())));
}

#[test]
fn glob_expanded_entry_never_replaces_an_explicit_one_and_a_layer_evicts_it() {
    let mut b = ModuleBindings::default();
    b.insert("probe".to_string(), (Arc::from("text_mod"), "probe".to_string()));
    b.insert_from_glob("probe".to_string(), (Arc::from("opt_mod"), "probe".to_string()));
    assert_eq!(gp_get(&b, "probe"), Some((Arc::from("text_mod"), "probe".to_string())));
    // A glob-expanded entry is still last-glob-wins against a later layer.
    b.insert_from_glob("g".to_string(), (Arc::from("first_glob"), "g".to_string()));
    b.push_layer(Arc::from("second_glob"), gp_surface(&["g"]), None);
    assert_eq!(gp_get(&b, "g"), Some((Arc::from("second_glob"), "g".to_string())));
}

#[test]
fn two_glob_layers_offering_one_name_report_both_bindings() {
    let mut b = ModuleBindings::default();
    b.push_layer(Arc::from("a_mod"), gp_surface(&["probe", "only_a"]), None);
    b.push_layer(Arc::from("b_mod"), gp_surface(&["probe"]), None);
    let offered = b.layer_bindings("probe");
    assert_eq!(
        offered,
        vec![(Arc::from("b_mod"), "probe".to_string()), (Arc::from("a_mod"), "probe".to_string())]
    );
    assert_eq!(b.layer_bindings("only_a").len(), 1);
    // Two layers over one source binding the name identically are one answer.
    let mut src = ModuleBindings::default();
    src.insert("probe".to_string(), (Arc::from("root"), "probe".to_string()));
    let src = Arc::new(src);
    let names = gp_surface(&["probe"]);
    let mut diamond = ModuleBindings::default();
    diamond.push_layer(Arc::from("left"), Arc::clone(&names), Some(Arc::clone(&src)));
    diamond.push_layer(Arc::from("right"), names, Some(src));
    assert_eq!(diamond.layer_bindings("probe"), vec![(Arc::from("root"), "probe".to_string())]);
}

#[test]
fn module_table_contains_key_and_fn_bloom_track_layers() {
    let parsed = simple_parser::Parser::new("fn main():\n    1\nfn helper() -> i64:\n    2\n")
        .parse()
        .expect("parse");
    let mut fns = HashMap::new();
    for item in parsed.items {
        if let simple_parser::ast::Node::Function(f) = item {
            fns.insert(f.name.clone(), Arc::new(f));
        }
    }
    let mut child_own = DictMap::new();
    child_own.insert(
        "main".to_string(),
        Value::Function {
            name: "main".to_string(),
            def: Arc::clone(&fns["main"]),
            captured_env: Env::shared_empty(),
        },
    );
    child_own.insert(
        "helper".to_string(),
        Value::Function {
            name: "helper".to_string(),
            def: Arc::clone(&fns["helper"]),
            captured_env: Env::shared_empty(),
        },
    );
    child_own.insert("const_val".to_string(), Value::Int(7));
    let child = Arc::new(ModuleTable::new(Arc::new(child_own), Vec::new()));

    // `own_functions` excludes `"main"` and non-function values.
    let child_fns = child.own_functions();
    assert_eq!(child_fns.len(), 1);
    assert_eq!(child_fns[0].0, "helper");
    assert_ne!(child.own_fn_bloom(), 0);
    assert_eq!(child.own_fn_bloom(), fn_name_bloom_bit("helper"));

    let mut parent_own = DictMap::new();
    parent_own.insert("parent_key".to_string(), Value::Int(9));
    let parent = ModuleTable::new(Arc::new(parent_own), vec![Arc::clone(&child)]);

    // `own_fn_bloom` stays 0 while `fn_bloom` inherits child's bits.
    assert_eq!(parent.own_fn_bloom(), 0);
    assert_eq!(parent.fn_bloom(), child.fn_bloom());
    assert!(parent.contains_key("parent_key"));
    assert!(parent.contains_key("helper"));
    assert!(parent.contains_key("const_val"));
    assert!(!parent.contains_key("missing_symbol"));
}
