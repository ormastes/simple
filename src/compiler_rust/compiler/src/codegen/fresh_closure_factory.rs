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
    trusted_helpers(symbols, CLOSURE_RUNTIME)
}

const READER_RUNTIME: &[&str] = &[
    "rt_array_new",
    "rt_array_push",
    "rt_value_int",
    "rt_value_unbox_int",
    "rt_typed_words_i64_at",
    "rt_trap_index_oob",
];

pub(super) fn trusted_reader_runtime(symbols: &[(&str, *const u8)]) -> bool {
    trusted_helpers(symbols, READER_RUNTIME)
}

const DISPOSAL_RUNTIME: &[&str] = &["rt_typed_words_i64_set", "rt_array_free"];
const COPY_RUNTIME: &[&str] = &["rt_array_copy"];
const FREE_RUNTIME: &[&str] = &["rt_array_free"];

pub(super) fn trusted_disposal_runtime(symbols: &[(&str, *const u8)]) -> bool {
    trusted_helpers(symbols, DISPOSAL_RUNTIME)
}

pub(super) fn trusted_copy_runtime(symbols: &[(&str, *const u8)]) -> bool {
    trusted_helpers(symbols, COPY_RUNTIME)
}

pub(super) fn trusted_free_runtime(symbols: &[(&str, *const u8)]) -> bool {
    trusted_helpers(symbols, FREE_RUNTIME)
}

pub(super) fn disposal_imports_are_canonical<M: Module>(
    module: &M,
    ids: &FuncIdTable,
    imports: &HashMap<&str, FuncId>,
) -> bool {
    canonical_helpers(module, ids, imports, DISPOSAL_RUNTIME)
}

pub(super) fn copy_imports_are_canonical<M: Module>(
    module: &M,
    ids: &FuncIdTable,
    imports: &HashMap<&str, FuncId>,
) -> bool {
    canonical_helpers(module, ids, imports, COPY_RUNTIME)
}

pub(super) fn free_imports_are_canonical<M: Module>(
    module: &M,
    ids: &FuncIdTable,
    imports: &HashMap<&str, FuncId>,
) -> bool {
    canonical_helpers(module, ids, imports, FREE_RUNTIME)
}

fn trusted_helpers(symbols: &[(&str, *const u8)], names: &[&str]) -> bool {
    names.iter().all(|&name| {
        let expected = match name {
            "rt_value_unbox_int" => Some(simple_runtime::rt_value_unbox_int as *const () as usize),
            "rt_array_copy" => Some(simple_runtime::value::rt_array_copy as *const () as usize),
            _ => crate::elf_utils::resolve_runtime_symbol(name),
        };
        let Some(expected) = expected else {
            return false;
        };
        // The JIT binds the registered symbol, then its elf_utils fallback.
        symbols.iter().rev().find(|(n, _)| *n == name).map_or(
            !cfg!(windows) && crate::elf_utils::resolve_runtime_symbol(name) == Some(expected),
            |(_, addr)| *addr as usize == expected,
        )
    })
}

/// Check the binding used by call_runtime_N after all declarations have been
/// resolved. A reused JIT can still contain a definition from an older module.
pub(super) fn imports_are_canonical<M: Module>(module: &M, ids: &FuncIdTable, imports: &HashMap<&str, FuncId>) -> bool {
    canonical_helpers(module, ids, imports, CLOSURE_RUNTIME)
}

pub(super) fn reader_imports_are_canonical<M: Module>(
    module: &M,
    ids: &FuncIdTable,
    imports: &HashMap<&str, FuncId>,
) -> bool {
    canonical_helpers(module, ids, imports, READER_RUNTIME)
}

fn canonical_helpers<M: Module>(
    module: &M,
    ids: &FuncIdTable,
    imports: &HashMap<&str, FuncId>,
    names: &[&str],
) -> bool {
    names.iter().all(|&name| {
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
    reader: bool,
}

// No control transfer, runtime call, publication or scope change may intervene
// between allocation and return. The caller may then sample the owner at return.
fn returned_lambda(f: &MirFunction) -> Option<(&str, bool)> {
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
        || lambda_params.len() > 1
        || !f.outlined_bodies.get(body).is_some_and(|info| info.is_lambda)
        || !prefix.iter().all(|i| {
            matches!(i, MirInst::LocalAddr { local_index, .. } if *local_index < f.params.len())
                || matches!(i, MirInst::Load { .. })
        })
    {
        return None;
    }
    Some((func_name, !lambda_params.is_empty()))
}

fn is_codegen_intercepted_factory_name(name: &str) -> bool {
    name.starts_with("rt_")
        || name.starts_with("__")
        || name.starts_with("spl_")
        || name.contains("ctype")
        || matches!(
            name,
            "Ok" | "Err"
                | "Some"
                | "None"
                | "_adler_reduce"
                | "digit"
                | "is_digit"
                | "upper"
                | "is_upper"
                | "lower"
                | "is_lower"
                | "alpha"
                | "is_alpha"
                | "alnum"
                | "is_alnum"
                | "xdigit"
                | "is_xdigit"
                | "space"
                | "is_space"
                | "to_lower"
                | "to_upper"
        )
        || crate::interpreter::PRELUDE_UNSHADOWABLE.contains(&name)
}

pub(super) fn candidates(functions: &[MirFunction], ids: &FuncIdTable, mir: &MirModule) -> Vec<Factory> {
    candidates_with_source_names(functions, ids, mir, None)
}

pub(super) fn candidates_with_source_names(
    functions: &[MirFunction],
    ids: &FuncIdTable,
    mir: &MirModule,
    precomputed_source_names: Option<&HashSet<String>>,
) -> Vec<Factory> {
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

    let reader_outlines: HashMap<_, _> = functions
        .iter()
        .filter(|f| f.params.len() == 2 && is_outlined_lambda(f))
        .map(|f| (f.name.as_str(), f))
        .collect();
    let owned_source_names: Option<HashSet<&str>> = precomputed_source_names
        .is_none()
        .then(|| mir.functions.iter().map(|source| source.name.as_str()).collect());
    let has_source_name = |name: &str| -> bool {
        if let Some(names) = precomputed_source_names {
            names.contains(name)
        } else {
            owned_source_names.as_ref().is_some_and(|names| names.contains(name))
        }
    };
    let globals: HashSet<_> = mir.globals.iter().map(|(name, _, _)| name.as_str()).collect();
    functions
        .iter()
        .filter_map(|f| {
            if f.fresh_closure_call_ids.is_none()
                || f.is_public()
                || f.name.contains(['.', '$'])
                || is_codegen_intercepted_factory_name(&f.name)
                || mir.extern_fn_names.contains(&f.name)
                || globals.contains(f.name.as_str())
            {
                return None;
            }
            let (outlined, reader) = returned_lambda(f)?;
            if ids.contains_key(&boxed_entry_name(outlined)) || has_source_name(outlined) {
                return None;
            }
            if reader {
                if !reader_outlines.get(outlined).is_some_and(|g| indexed_reader(f, g, mir)) {
                    return None;
                }
            } else if !outlines.contains(outlined) {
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
                reader,
            })
        })
        .collect()
}

pub(super) fn record_calls(
    functions: &mut [MirFunction],
    ids: &FuncIdTable,
    candidates: Vec<Factory>,
    readers: bool,
    disposal: bool,
    copy_canonical: bool,
    free_canonical: bool,
) {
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
        .filter(|f| !f.reader || readers)
        .map(|f| (f.name, (f.id, f.reader)))
        .collect();
    for f in functions {
        let Some(calls) = &mut f.fresh_closure_call_ids else {
            continue;
        };
        for block in &f.blocks {
            for (index, instruction) in block.instructions.iter().enumerate() {
                if let MirInst::Call {
                    dest: Some(d), target, ..
                } = instruction
                {
                    if let Some(&(id, reader)) = factories.get(target.name()) {
                        let len = if reader {
                            if f.blocks.len() != 1 || !matches!(block.terminator, Terminator::Return(_)) {
                                continue;
                            }
                            let Some((len, deferred_copy)) =
                                private_literal(block, index, f.params.len(), copy_canonical)
                            else {
                                continue;
                            };
                            if let Some((copy_dest, src_vreg)) = deferred_copy {
                                f.deferred_reader_copies
                                    .insert(*d, (copy_dest, src_vreg, free_canonical));
                            }
                            if disposal && source_dies_here(block, index, deferred_copy.is_some()) {
                                f.dead_reader_sources.insert(*d);
                            }
                            Some(len)
                        } else {
                            None
                        };
                        calls.insert(*d, (id.as_u32(), len));
                    }
                }
            }
        }
    }
}

/// The caller just initialized its own local. No code may have observed the
/// array or the address of the slot before the factory reads it.
///
/// Accepts either the direct `Load -> Call(factory, [arg])` shape or the
/// `stored_array_copy` shape `Load -> Call(copy, rt_array_copy, [arg]) -> Call(factory, [copy])`
/// when `rt_array_copy` is canonical and `copy` is single-def, single-use.
fn private_literal(
    block: &crate::mir::MirBlock,
    factory_index: usize,
    params: usize,
    copy_canonical: bool,
) -> Option<(u32, Option<(crate::mir::VReg, crate::mir::VReg)>)> {
    use MirInst::*;
    let prefix = &block.instructions[..=factory_index];
    if let [prior @ .., ArrayLit { dest: array, elements }, LocalAddr {
        dest: store_addr,
        local_index,
    }, Store { addr, value, .. }, LocalAddr {
        dest: load_addr,
        local_index: read_local,
    }, Load {
        dest: argument,
        addr: read_addr,
        ..
    }, Call { args, .. }] = prefix
    {
        if *local_index < params
            || local_index != read_local
            || addr != store_addr
            || read_addr != load_addr
            || value != array
            || args.as_slice() != [*argument]
            || elements.len() > 32
            || prior
                .iter()
                .any(|i| matches!(i, LocalAddr {local_index: l, ..} if l == local_index))
        {
            return None;
        }
        return Some((elements.len() as u32, None));
    }
    if !copy_canonical {
        return None;
    }
    let [prior @ .., ArrayLit { dest: array, elements }, LocalAddr {
        dest: store_addr,
        local_index,
    }, Store { addr, value, .. }, LocalAddr {
        dest: load_addr,
        local_index: read_local,
    }, Load {
        dest: argument,
        addr: read_addr,
        ..
    }, Call {
        dest: Some(copy_dest),
        target: copy_target,
        args: copy_args,
    }, Call { args, .. }] = prefix
    else {
        return None;
    };
    if copy_target.name() != "rt_array_copy"
        || *local_index < params
        || local_index != read_local
        || addr != store_addr
        || read_addr != load_addr
        || value != array
        || copy_args.as_slice() != [*argument]
        || args.as_slice() != [*copy_dest]
        || copy_dest == argument
        || copy_dest == array
        || copy_dest == store_addr
        || copy_dest == load_addr
        || elements.len() > 32
        || prior
            .iter()
            .any(|i| matches!(i, LocalAddr {local_index: l, ..} if l == local_index))
    {
        return None;
    }
    // `copy_dest` must be defined once (at factory_index - 1) and used once (at factory_index).
    let mut def_count = 0usize;
    let mut use_count = 0usize;
    for inst in &block.instructions {
        inst.for_each_def(|v| {
            if v == *copy_dest {
                def_count += 1;
            }
        });
        inst.for_each_use(|v| {
            if v == *copy_dest {
                use_count += 1;
            }
        });
    }
    for v in block.terminator.uses() {
        if v == *copy_dest {
            use_count += 1;
        }
    }
    if def_count != 1 || use_count != 1 {
        return None;
    }
    Some((elements.len() as u32, Some((*copy_dest, *argument))))
}

fn indexed_reader(factory: &MirFunction, outline: &MirFunction, mir: &MirModule) -> bool {
    use crate::hir::HirType;
    use MirInst::*;
    let [parameter] = factory.params.as_slice() else {
        return false;
    };
    if !matches!(mir.type_registry.get(parameter.ty), Some(HirType::Array {element, ..}) if *element == TypeId::I64)
        || !matches!(mir.type_registry.get(factory.return_type), Some(HirType::Function {params, ret}) if params.as_slice() == [TypeId::I64] && *ret == TypeId::I64)
        || !is_outlined_lambda(outline)
        || outline.return_type != TypeId::I64
        || outline.params.len() != 2
        || outline.blocks.len() != 1
    {
        return false;
    }
    let Some(entry) = factory.block(factory.entry_block) else {
        return false;
    };
    let [LocalAddr {
        dest: address,
        local_index: 0,
    }, Load {
        dest: captured, addr, ..
    }, ClosureCreate {
        captures,
        lambda_params,
        body_block: Some(body),
        return_type,
        ..
    }] = entry.instructions.as_slice()
    else {
        return false;
    };
    if address != addr
        || captures.as_slice() != [*captured]
        || *return_type != TypeId::I64
        || !matches!(lambda_params.as_slice(), [p] if p.ty == TypeId::ANY && p.local_index == 1)
    {
        return false;
    }
    let Some(meta) = outline.outlined_bodies.get(body) else {
        return false;
    };
    let [slot] = meta.lambda_capture_local_indices.as_slice() else {
        return false;
    };
    let block = &outline.blocks[0];
    let [LocalAddr {
        dest: array_addr,
        local_index,
    }, Load { dest: array, addr, ty }, LocalAddr {
        dest: index_addr,
        local_index: 1,
    }, Load {
        dest: boxed,
        addr: index_source,
        ty: index_ty,
    }, UnboxInt { dest: index, value }, Call {
        dest: Some(result),
        target,
        args,
    }] = block.instructions.as_slice()
    else {
        return false;
    };
    !meta.lambda_returns_bool
        && *slot > 1
        && local_index == slot
        && *ty == parameter.ty
        && *index_ty == TypeId::ANY
        && array_addr == addr
        && index_addr == index_source
        && value == boxed
        && args.as_slice() == [*array, *index]
        && target.name() == "rt_typed_words_i64_at"
        && matches!(block.terminator, Terminator::Return(Some(v)) if v == *result)
}

/// Called only after private_literal established the allocation and its sole
/// initial local. A scalar writer may borrow it. An alias, copy-out, opaque
/// call or direct use of the local's address gives ownership back to the caller.
fn source_dies_here(block: &crate::mir::MirBlock, factory: usize, has_deferred_copy: bool) -> bool {
    use crate::mir::MirInst::*;
    let (prior, literal, first_addr, source, second_addr, argument, copy_dest) = if has_deferred_copy {
        let [prior @ .., ArrayLit { dest: literal, .. }, LocalAddr {
            dest: first_addr,
            local_index: source,
        }, Store { .. }, LocalAddr { dest: second_addr, .. }, Load { dest: argument, .. }, Call {
            dest: Some(copy_dest), ..
        }, Call { .. }] = &block.instructions[..=factory]
        else {
            return false;
        };
        (prior, literal, first_addr, source, second_addr, argument, Some(*copy_dest))
    } else {
        let [prior @ .., ArrayLit { dest: literal, .. }, LocalAddr {
            dest: first_addr,
            local_index: source,
        }, Store { .. }, LocalAddr { dest: second_addr, .. }, Load { dest: argument, .. }, Call { .. }] =
            &block.instructions[..=factory]
        else {
            return false;
        };
        (prior, literal, first_addr, source, second_addr, argument, None)
    };
    if !prior.iter().all(|inst| matches!(inst, ConstInt { .. } | BoxInt { .. })) {
        return false;
    }
    let mut addresses = HashSet::from([*first_addr, *second_addr]);
    let mut arrays = HashSet::from([*literal, *argument]);
    if let Some(copy) = copy_dest {
        arrays.insert(copy);
    }
    // Only inline integer stores preserve the scalar-only source layout.
    let mut immediate = HashSet::new();
    for inst in &block.instructions[factory + 1..] {
        match inst {
            ConstInt { dest, value } if simple_runtime::value::RuntimeValue::fits_inline_int(*value) => {
                immediate.insert(*dest);
            }
            LocalAddr { dest, local_index } if local_index == source => {
                addresses.insert(*dest);
            }
            Load { dest, addr, .. } if addresses.contains(addr) => {
                arrays.insert(*dest);
            }
            Call {
                dest: None,
                target,
                args,
            } if target.name() == "rt_typed_words_i64_set" => {
                let [array, index, value] = args.as_slice() else {
                    return false;
                };
                if !arrays.contains(array)
                    || !immediate.contains(value)
                    || [index, value]
                        .iter()
                        .any(|v| arrays.contains(*v) || addresses.contains(*v))
                {
                    return false;
                }
            }
            LocalAddr { .. }
            | Load { .. }
            | Store { .. }
            | ConstInt { .. }
            | UnaryOp { .. }
            | BinOp { .. }
            | IndirectCall { .. } => {
                let mut aliases_source = false;
                inst.for_each_use(|v| aliases_source |= arrays.contains(&v) || addresses.contains(&v));
                if aliases_source {
                    return false;
                }
            }
            _ => return false,
        }
    }
    !block
        .terminator
        .uses()
        .iter()
        .any(|v| arrays.contains(v) || addresses.contains(v))
}
