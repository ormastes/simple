//! Body-less `@extern("runtime", "rt_x") fn alias(...)` call binding (todos
//! 1128 part 2 and 1138). One rule for every seed lane that executes MIR: the
//! native-build (`pipeline::native_project::mangle::apply_abi_symbol_overrides`)
//! and the Cranelift JIT behind `simple run` (`driver/src/exec_core.rs`).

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

/// JIT lane: apply the alias call renames to `Call` and `InterpCall` sites.
/// Must run before the JIT decides which externs are unresolvable, so the
/// target (not the alias) is what gets resolved against the runtime.
pub fn apply_extern_alias_call_renames(mir: &mut MirModule) {
    let renames = take_extern_alias_call_renames(mir);
    if renames.is_empty() {
        return;
    }
    for func in &mut mir.functions {
        for block in &mut func.blocks {
            for inst in &mut block.instructions {
                match inst {
                    MirInst::Call { target, .. } => {
                        if let Some(mapped) = renames.get(target.name()) {
                            *target = target.with_name(mapped.clone());
                        }
                    }
                    MirInst::InterpCall { func_name, .. } => {
                        if let Some(mapped) = renames.get(func_name.as_str()) {
                            *func_name = mapped.clone();
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}
