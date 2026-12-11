//! Todo 1125: decide a released string's ownership at its creation.
//!
//! The JIT release lane frees strings the compiler proved dead with
//! `Drop { STRING }`. A string made while a transient scope or session is
//! live is owned by that scope: its end may free it mid-block and the
//! address be reused by a kept string, and a release-time check cannot tell
//! the two apart (a block-end free of `val t = w.replace(..)` freed a kept
//! string after `rt_transient_array_scope_end`).
//!
//! This pass, the last over the lane's MIR, rewrites every
//! `Drop { STRING }` into `rt_string_release_fresh(v, unscoped)`, where
//! `unscoped` is `rt_string_unscoped(v)` asked right after the instruction
//! that made `v`. A value read from a local carries the answer taken when
//! the local was written, in a companion `i64` local (0 until written). A
//! local whose address flows anywhere but a `Load`/`Store` gets no
//! companion and its values are not released (a leak, never a wrong free);
//! nor is any string in a generator or async function, or when either
//! runtime name is co-compiled.
//! Same shape as `rt_closure_unscoped` (todo 1124).

use std::collections::{HashMap, HashSet};

use super::effects::{CallTarget, LocalKind};
use super::function::{MirFunction, MirLocal};
use super::instructions::{MirInst, VReg};
use crate::hir::TypeId;

const UNSCOPED: &str = "rt_string_unscoped";
const RELEASE: &str = "rt_string_release_fresh";

/// Apply to every function; `shadowed(name)` is true when a co-compiled
/// function binds that name.
pub fn guard_string_releases(functions: &mut [MirFunction], shadowed: &dyn Fn(&str) -> bool) {
    let disabled = shadowed(UNSCOPED) || shadowed(RELEASE);
    for func in functions.iter_mut() {
        if disabled || func.generator_states.is_some() || func.async_states.is_some() {
            drop_string_drops(func);
        } else {
            guard_function(func);
        }
    }
}

fn is_string_drop(inst: &MirInst) -> bool {
    matches!(inst, MirInst::Drop { ty, .. } if *ty == TypeId::STRING)
}

fn drop_string_drops(func: &mut MirFunction) {
    for block in &mut func.blocks {
        block.instructions.retain(|inst| !is_string_drop(inst));
    }
}

fn guard_function(func: &mut MirFunction) {
    if !func.blocks.iter().any(|b| b.instructions.iter().any(is_string_drop)) {
        return;
    }
    // Defining instruction of each vreg, and the local behind each `LocalAddr`.
    let mut addr_local: HashMap<VReg, usize> = HashMap::new();
    let mut load_of_local: HashMap<VReg, usize> = HashMap::new();
    let mut defined: HashSet<VReg> = HashSet::new();
    for block in &func.blocks {
        for inst in &block.instructions {
            if let MirInst::LocalAddr { dest, local_index } = inst {
                addr_local.insert(*dest, *local_index);
            }
            if let Some(d) = inst.dest() {
                defined.insert(d);
            }
        }
    }
    // A local is trackable when its address is only ever a Load/Store addr.
    let mut escaped: HashSet<usize> = HashSet::new();
    let mut stores: Vec<(usize, VReg)> = Vec::new();
    for block in &func.blocks {
        for inst in &block.instructions {
            match inst {
                MirInst::Load { dest, addr, .. } => {
                    if let Some(&l) = addr_local.get(addr) {
                        load_of_local.insert(*dest, l);
                    }
                }
                MirInst::Store { addr, value, .. } => {
                    if let Some(&l) = addr_local.get(addr) {
                        stores.push((l, *value));
                    }
                    if let Some(&l) = addr_local.get(value) {
                        escaped.insert(l);
                    }
                }
                MirInst::LocalAddr { .. } => {}
                other => {
                    for u in other.uses() {
                        if let Some(&l) = addr_local.get(&u) {
                            escaped.insert(l);
                        }
                    }
                }
            }
        }
        for u in block.terminator.uses() {
            if let Some(&l) = addr_local.get(&u) {
                escaped.insert(l);
            }
        }
    }
    let trackable = |l: usize| !escaped.contains(&l) && l >= func.params.len();
    // Locals that need a companion: those a dropped value is read from, and
    // (transitively) those whose values are stored into such a local.
    let drops: Vec<VReg> = func
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter_map(|inst| match inst {
            MirInst::Drop { value, ty } if *ty == TypeId::STRING => Some(*value),
            _ => None,
        })
        .collect();
    let mut tracked: HashSet<usize> = drops
        .iter()
        .filter_map(|v| load_of_local.get(v).copied())
        .filter(|&l| trackable(l))
        .collect();
    loop {
        let more: Vec<usize> = stores
            .iter()
            .filter(|(l, _)| tracked.contains(l))
            .filter_map(|(_, x)| load_of_local.get(x).copied())
            .filter(|&l| trackable(l) && !tracked.contains(&l))
            .collect();
        if more.is_empty() {
            break;
        }
        tracked.extend(more);
    }
    // Values whose answer is asked right after their definition.
    let mut query: HashSet<VReg> = HashSet::new();
    let need = |v: VReg, query: &mut HashSet<VReg>| {
        if !load_of_local.contains_key(&v) && defined.contains(&v) {
            query.insert(v);
        }
    };
    for &v in &drops {
        need(v, &mut query);
    }
    for (l, x) in &stores {
        if tracked.contains(l) {
            need(*x, &mut query);
        }
    }
    let mut companion: HashMap<usize, usize> = HashMap::new();
    let mut sorted: Vec<usize> = tracked.iter().copied().collect();
    sorted.sort_unstable();
    for l in sorted {
        let index = func.params.len() + func.locals.len();
        func.locals.push(MirLocal {
            name: format!("$text_unscoped_{l}"),
            ty: TypeId::I64,
            kind: LocalKind::Local,
            is_ghost: false,
        });
        companion.insert(l, index);
    }
    // The answer per vreg, allocated before the rewrite emits it.
    let mut flag: HashMap<VReg, VReg> = HashMap::new();
    let mut zero_init = Vec::new();
    for &c in companion.values() {
        let (addr, zero) = (func.new_vreg(), func.new_vreg());
        zero_init.push(MirInst::ConstInt { dest: zero, value: 0 });
        zero_init.push(MirInst::LocalAddr { dest: addr, local_index: c });
        zero_init.push(MirInst::Store { addr, value: zero, ty: TypeId::I64 });
    }
    // Pre-allocate answers so a use in a block laid out before its
    // definition's block still names the right vreg.
    for &v in &query {
        let f = func.new_vreg();
        flag.insert(v, f);
    }
    // Reads of a tracked local whose value is released or stored into a
    // tracked local load the companion right after.
    let read_loads: HashSet<VReg> = drops
        .iter()
        .copied()
        .chain(stores.iter().filter(|(l, _)| tracked.contains(l)).map(|(_, x)| *x))
        .filter(|v| load_of_local.get(v).is_some_and(|l| tracked.contains(l)))
        .collect();
    for &v in &read_loads {
        let f = func.new_vreg();
        flag.insert(v, f);
    }
    let entry = func.entry_block;
    for bi in 0..func.blocks.len() {
        let old = std::mem::take(&mut func.blocks[bi].instructions);
        let mut out = Vec::with_capacity(old.len() + 4);
        if func.blocks[bi].id == entry {
            out.extend(zero_init.iter().cloned());
        }
        for inst in old {
            match &inst {
                MirInst::Drop { value, ty } if *ty == TypeId::STRING => {
                    // No answer: an untracked local's value or an undefined
                    // vreg. Not released.
                    if let Some(&f) = flag.get(value) {
                        out.push(MirInst::Call {
                            dest: None,
                            target: CallTarget::from_name(RELEASE),
                            args: vec![*value, f],
                        });
                    }
                    continue;
                }
                MirInst::Store { addr, value, .. } => {
                    let target = addr_local.get(addr).and_then(|l| companion.get(l)).copied();
                    let value = *value;
                    out.push(inst);
                    if let Some(c) = target {
                        let f = match flag.get(&value) {
                            Some(&f) => f,
                            None => {
                                let z = func.new_vreg();
                                out.push(MirInst::ConstInt { dest: z, value: 0 });
                                z
                            }
                        };
                        let a = func.new_vreg();
                        out.push(MirInst::LocalAddr { dest: a, local_index: c });
                        out.push(MirInst::Store { addr: a, value: f, ty: TypeId::I64 });
                    }
                    continue;
                }
                _ => {}
            }
            let dest = inst.dest();
            out.push(inst);
            let Some(d) = dest else { continue };
            if query.contains(&d) {
                out.push(MirInst::Call {
                    dest: Some(flag[&d]),
                    target: CallTarget::from_name(UNSCOPED),
                    args: vec![d],
                });
            } else if let Some(c) = read_loads.get(&d).and_then(|_| load_of_local.get(&d)).and_then(|l| companion.get(l)) {
                let a = func.new_vreg();
                out.push(MirInst::LocalAddr { dest: a, local_index: *c });
                out.push(MirInst::Load { dest: flag[&d], addr: a, ty: TypeId::I64 });
            }
        }
        func.blocks[bi].instructions = out;
    }
}

/// The string a JIT-lane string release frees: a guarded
/// `rt_string_release_fresh` call, or a `Drop { STRING }` of another lane.
#[cfg(test)]
pub(crate) fn released_string(inst: &MirInst) -> Option<VReg> {
    match inst {
        MirInst::Drop { value, ty } if *ty == TypeId::STRING => Some(*value),
        MirInst::Call { target, args, .. } if target.name() == RELEASE => args.first().copied(),
        _ => None,
    }
}
