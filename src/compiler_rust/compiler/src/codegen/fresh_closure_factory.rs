//! JIT-only ownership proof for a fresh closure returned directly to its sole caller.
use std::collections::{HashMap, HashSet};

use cranelift_module::{FuncId, Linkage, Module};

use super::{boxed_entry_name, closure_boxed_entry::is_outlined_lambda, func_id_table::FuncIdTable};
use crate::hir::TypeId;
use crate::mir::{MirFunction, MirInst, MirModule, Terminator};

const CLOSURE_RUNTIME: &[&str] = &[
    "rt_closure_new",
    "rt_closure_new_text_borrow",
    "rt_closure_set_capture",
    "rt_closure_set_boundary_facts",
    "rt_closure_get_capture",
    "rt_closure_func_ptr",
    "rt_closure_boundary_facts",
    "rt_closure_unscoped",
    "rt_closure_release_fresh",
];

pub(super) fn trusted_runtime(symbols: &[(&str, *const u8)]) -> bool {
    CLOSURE_RUNTIME.iter().all(|&name| {
        let Some(expected) = crate::elf_utils::resolve_runtime_symbol(name) else {
            return false;
        };
        // The JIT binds the registered symbol, then its elf_utils fallback.
        symbols
            .iter()
            .rev()
            .find(|(n, _)| *n == name)
            .map_or(!cfg!(windows), |(_, addr)| *addr as usize == expected)
    })
}

/// Check the binding used by call_runtime_N after all declarations have been
/// resolved. A reused JIT can still contain a definition from an older module.
pub(super) fn imports_are_canonical<M: Module>(module: &M, ids: &FuncIdTable, imports: &HashMap<&str, FuncId>) -> bool {
    CLOSURE_RUNTIME.iter().all(|&name| {
        let Some(&import) = imports.get(name) else {
            return false;
        };
        let effective = ids.get(name).copied().unwrap_or(import);
        let declaration = module.declarations().get_function_decl(effective);
        effective == import && declaration.linkage == Linkage::Import && declaration.name.as_deref() == Some(name)
    })
}

pub(super) struct Factory {
    name: String,
    id: FuncId,
    outlined: String,
    outlined_id: FuncId,
}

// No control transfer, runtime call, publication or scope change may intervene
// between allocation and return. The caller may then sample the owner at return.
fn returned_lambda(f: &MirFunction) -> Option<&str> {
    let entry = f.block(f.entry_block)?;
    let (last, prefix) = entry.instructions.split_last()?;
    let MirInst::ClosureCreate {
        dest,
        func_name,
        lambda_params,
        body_block: Some(body),
        ..
    } = last
    else {
        return None;
    };
    if !matches!(entry.terminator, Terminator::Return(Some(v)) if v == *dest)
        || !lambda_params.is_empty()
        || !f.outlined_bodies.get(body).is_some_and(|info| info.is_lambda)
        || !prefix.iter().all(|i| {
            matches!(i, MirInst::LocalAddr { local_index, .. } if *local_index < f.params.len())
                || matches!(i, MirInst::Load { .. })
        })
    {
        return None;
    }
    Some(func_name)
}

pub(super) fn candidates(functions: &[MirFunction], ids: &FuncIdTable, mir: &MirModule) -> Vec<Factory> {
    if functions
        .iter()
        .any(|f| !f.blocks.is_empty() && CLOSURE_RUNTIME.contains(&f.name.as_str()))
    {
        return Vec::new();
    }
    if !functions
        .iter()
        .any(|f| f.fresh_closure_call_ids.is_some() && returned_lambda(f).is_some())
    {
        return Vec::new();
    }
    let mut unique_ids = HashSet::new();
    let mut duplicates = HashSet::new();
    for id in functions.iter().filter_map(|f| ids.get(&f.name)) {
        if !unique_ids.insert(*id) {
            duplicates.insert(*id);
        }
    }
    let outlines: HashSet<_> = functions
        .iter()
        .filter(|f| {
            is_outlined_lambda(f)
                && f.params.len() == 1
                && f.return_type == TypeId::I64
                && f.blocks.iter().all(|b| {
                    b.instructions.iter().all(|i| match i {
                        // Slot zero is the implicit closure handle. A user expression
                        // can read captures but must never publish the handle itself.
                        MirInst::LocalAddr { local_index, .. } => *local_index != 0,
                        MirInst::Load { .. } | MirInst::ConstInt { .. } | MirInst::BinOp { .. } => true,
                        MirInst::Call { target, .. } => {
                            matches!(target.name(), "rt_array_len" | "rt_typed_words_i64_at")
                        }
                        _ => false,
                    })
                })
        })
        .map(|f| f.name.as_str())
        .collect();

    let source_names: HashSet<_> = mir.functions.iter().map(|source| source.name.as_str()).collect();
    let globals: HashSet<_> = mir.globals.iter().map(|(name, _, _)| name.as_str()).collect();
    functions
        .iter()
        .filter_map(|f| {
            if f.fresh_closure_call_ids.is_none()
                || f.is_public()
                || f.name.contains(['.', '$'])
                || mir.extern_fn_names.contains(&f.name)
                || globals.contains(f.name.as_str())
            {
                return None;
            }
            let outlined = returned_lambda(f)?;
            if !outlines.contains(outlined)
                || ids.contains_key(&boxed_entry_name(outlined))
                || source_names.contains(outlined)
            {
                return None;
            }
            let id = *ids.get(&f.name)?;
            let outlined_id = *ids.get(outlined)?;
            if duplicates.contains(&id) || duplicates.contains(&outlined_id) {
                return None;
            }
            Some(Factory {
                name: f.name.clone(),
                id,
                outlined: outlined.to_owned(),
                outlined_id,
            })
        })
        .collect()
}

pub(super) fn record_calls(functions: &mut [MirFunction], ids: &FuncIdTable, candidates: Vec<Factory>) {
    if candidates.is_empty() {
        return;
    }
    // Only the generated boxed entry may receive the implicit handle. This
    // symbol was absent before boxed entries were emitted for the known body.
    let factories: HashMap<_, _> = candidates
        .into_iter()
        .filter(|f| {
            ids.get(&f.name) == Some(&f.id)
                && ids.get(&f.outlined) == Some(&f.outlined_id)
                && ids.contains_key(&boxed_entry_name(&f.outlined))
        })
        .map(|f| (f.name, f.id))
        .collect();
    for f in functions {
        let Some(calls) = &mut f.fresh_closure_call_ids else {
            continue;
        };
        for instruction in f.blocks.iter().flat_map(|b| &b.instructions) {
            if let MirInst::Call {
                dest: Some(d), target, ..
            } = instruction
            {
                if let Some(id) = factories.get(target.name()) {
                    calls.insert(*d, id.as_u32());
                }
            }
        }
    }
}
