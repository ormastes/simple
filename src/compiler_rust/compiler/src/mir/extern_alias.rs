//! Runtime symbol binding for seed MIR. Both JIT and native-build call
//! the named target of an extern declaration, including a bodied declaration.

use std::collections::HashMap;

use super::{MirInst, MirModule};

/// Consume `mir.extern_link_names` and return the alias -> link-symbol map
/// that CALL sites must use. A body-less extern alias binds its link symbol
/// at call sites only; a value use (`GlobalLoad`) keeps the declared name so
/// codegen refuses it exactly as it refuses a plain extern used as a value.
/// The alias stays in `extern_fn_names` (as the bodied form's name does); the
/// target is added. A bodied function of the same name in this module (a
/// local fn shadowing a glob-imported alias) wins: no rename. Sorted so an
/// `@abi("system")` signature shared by two aliases of one target resolves
/// deterministically (first alias by name).
pub fn take_extern_alias_call_renames(mir: &mut MirModule) -> HashMap<String, String> {
    let mut call_renames: HashMap<String, String> = HashMap::new();
    let mut aliases: Vec<(String, String)> = std::mem::take(&mut mir.extern_link_names).into_iter().collect();
    aliases.sort();
    for (alias, target) in aliases {
        if mir.functions.iter().any(|f| f.name == alias && !f.blocks.is_empty()) {
            continue;
        }
        if let Some(sig) = mir.extern_system_abi.remove(&alias) {
            mir.extern_system_abi.entry(target.clone()).or_insert(sig);
        }
        mir.extern_fn_names.insert(target.clone());
        call_renames.insert(alias, target);
    }
    call_renames
}

fn runtime_symbol(func: &crate::mir::MirFunction) -> Option<&str> {
    func.attributes.iter().find_map(|attr| attr.strip_prefix("extern_runtime_name="))
}

pub(crate) fn bodied_runtime_symbol(func: &crate::mir::MirFunction) -> Option<&str> {
    runtime_symbol(func)
}

/// Apply runtime bindings at the HIR-to-MIR boundary for every seed backend.
/// Body-less aliases retain the per-backend binding they already use.
pub(crate) fn bind_bodied_runtime_declarations(mir: &mut MirModule) {
    bind_runtime_declarations(mir, true);
}

fn bind_runtime_declarations(mir: &mut MirModule, bodied_only: bool) {
    let mut renames = HashMap::new();
    for func in &mut mir.functions {
        let symbol = if bodied_only && !func.attributes.iter().any(|attr| attr == "extern_runtime_bodied") {
            None
        } else {
            runtime_symbol(func)
        };
        if let Some(c_sym) = symbol.map(str::to_owned) {
            if func.name != c_sym {
                renames.insert(func.name.clone(), c_sym.clone());
                func.name = c_sym.clone();
            }
            func.blocks.clear();
            mir.extern_fn_names.insert(c_sym);
        }
    }
    rewrite_symbol_references(mir, &renames, &HashMap::new());
}

/// Body-less aliases in the JIT only rename call sites.
pub fn apply_extern_alias_call_renames(mir: &mut MirModule) {
    let calls = take_extern_alias_call_renames(mir);
    rewrite_symbol_references(mir, &HashMap::new(), &calls);
}

pub(crate) fn apply_native_abi_symbol_overrides(mir: &mut MirModule, rewrite_entry_main: bool) {
    // Native-build also accepts MIR supplied directly, outside lower_module.
    bind_runtime_declarations(mir, false);
    let call_renames = take_extern_alias_call_renames(mir);
    let mut renames = HashMap::new();
    for func in &mut mir.functions {
        if func.blocks.is_empty() && func.attributes.iter().any(|attr| attr.starts_with("extern_runtime_name=")) {
            continue;
        }
        if let Some(custom) = func
            .attributes
            .iter()
            .find_map(|a| a.strip_prefix("export_c_name="))
            .map(str::to_string)
        {
            if func.name != custom {
                renames.insert(func.name.clone(), custom.clone());
                func.name = custom;
            }
        } else if rewrite_entry_main && func.name == "main" {
            func.name = "spl_main".to_string();
        }
    }
    rewrite_symbol_references(mir, &renames, &call_renames);
}

pub(crate) fn rewrite_symbol_references(
    mir: &mut MirModule,
    renames: &HashMap<String, String>,
    call_renames: &HashMap<String, String>,
) {
    if renames.is_empty() && call_renames.is_empty() {
        return;
    }
    for func in &mut mir.functions {
        for block in &mut func.blocks {
            for inst in &mut block.instructions {
                match inst {
                    MirInst::Call { target, .. } => {
                        if let Some(mapped) = renames.get(target.name()).or_else(|| call_renames.get(target.name())) {
                            *target = target.with_name(mapped.clone());
                        }
                    }
                    MirInst::InterpCall { func_name, .. } => {
                        if let Some(mapped) =
                            renames.get(func_name.as_str()).or_else(|| call_renames.get(func_name.as_str()))
                        {
                            *func_name = mapped.clone();
                        }
                    }
                    MirInst::GlobalLoad { global_name, .. } | MirInst::GlobalStore { global_name, .. } => {
                        if let Some(mapped) = renames.get(global_name.as_str()) {
                            *global_name = mapped.clone();
                        }
                    }
                    MirInst::ClosureCreate { func_name, .. } => {
                        for (old_prefix, new_prefix) in renames {
                            let old_out = format!("{old_prefix}_outlined_");
                            if let Some(suffix) = func_name.strip_prefix(&old_out) {
                                *func_name = format!("{new_prefix}_outlined_{suffix}");
                                break;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}
