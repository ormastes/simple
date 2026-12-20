//! Checked ownership for a private substring passed to a pinned core-C reader.
use std::collections::{HashMap, HashSet};

use cranelift_codegen::ir::Value;
use cranelift_module::Module;
use cranelift_frontend::FunctionBuilder;

pub(super) fn call<M: Module>(
    ctx: &mut super::InstrContext<'_, M>,
    builder: &mut FunctionBuilder,
    name: &'static str,
    args: &[Value],
) -> Value {
    // These imports were declared with the capsule's seed signatures before source resolution.
    let symbol = ctx.module.declare_func_in_func(ctx.runtime_funcs[name], builder.func);
    let result = super::helpers::adapted_call(builder, symbol, args);
    builder.inst_results(result)[0]
}

use crate::hir::{BinOp, TypeId};
use crate::mir::{MirFunction, MirInst, Terminator, VReg};

pub(crate) fn is_reader(func: &MirFunction) -> bool {
    let [block] = func.blocks.as_slice() else { return false };
    let [_, param] = func.params.as_slice() else {
        return false;
    };
    let Some(meta) = func.outlined_bodies.get(&block.id) else {
        return false;
    };
    if !meta.is_lambda || meta.lambda_returns_bool || param.ty != TypeId::STRING || func.return_type != TypeId::I64 {
        return false;
    }
    let [MirInst::LocalAddr {
        dest: arg_addr,
        local_index: 1,
    }, MirInst::Load {
        dest: text,
        addr: from_arg,
        ty: TypeId::STRING,
    }, MirInst::MethodCallStatic {
        dest: Some(length),
        receiver,
        func_name,
        args,
    }, MirInst::LocalAddr {
        dest: captured_addr,
        local_index: captured,
    }, MirInst::Load {
        dest: offset,
        addr: from_capture,
        ty: TypeId::I64,
    }, MirInst::BinOp {
        dest: sum,
        op: BinOp::Add,
        left,
        right,
    }] = block.instructions.as_slice()
    else {
        return false;
    };
    arg_addr == from_arg
        && receiver == text
        && func_name == "str.len"
        && args.is_empty()
        && *captured > 1
        && meta.lambda_capture_local_indices.contains(captured)
        && captured_addr == from_capture
        && length == left
        && offset == right
        && matches!(block.terminator, Terminator::Return(Some(v)) if v == *sum)
}

#[derive(Default)]
pub struct FreshSlices {
    candidates: HashSet<VReg>,
    tokens: HashMap<VReg, Value>,
}

impl FreshSlices {
    pub(super) fn new(func: &MirFunction, enabled: bool) -> Self {
        if !enabled || func.builtin_text_slices.is_empty() {
            return Self::default();
        }
        let mut uses = HashMap::<VReg, usize>::new();
        let mut definitions = HashMap::new();
        let mut addresses = HashMap::new();
        let mut ambiguous = HashSet::new();
        for block in &func.blocks {
            for (pos, inst) in block.instructions.iter().enumerate() {
                if let Some(reg) = inst.dest() {
                    if definitions.insert(reg, (block.id, pos, inst)).is_some() {
                        ambiguous.insert(reg);
                    }
                }
                if let MirInst::LocalAddr { dest, local_index } = inst {
                    addresses.insert(*dest, *local_index);
                }
                inst.for_each_use(|reg| *uses.entry(reg).or_default() += 1);
            }
            block.terminator.for_each_use(|reg| *uses.entry(reg).or_default() += 1);
        }
        // Only a literal, or a private local set to a literal in the entry
        // block, proves that the C slice's receiver is a core-C string.
        let mut literal_slots = HashMap::new();
        let mut written = HashSet::new();
        let mut escaped = HashSet::new();
        let literal = |reg: &VReg| {
            !ambiguous.contains(reg) && matches!(definitions.get(reg), Some((_, _, MirInst::ConstString { .. })))
        };
        let mut reject_address = |reg: VReg| {
            if let Some(&slot) = addresses.get(&reg) {
                escaped.insert(slot);
            }
        };
        for block in &func.blocks {
            for (pos, inst) in block.instructions.iter().enumerate() {
                match inst {
                    MirInst::Store { addr, value, ty } => {
                        reject_address(*value);
                        if let Some(&slot) = addresses.get(addr) {
                            if !written.insert(slot) {
                                literal_slots.remove(&slot);
                            } else if block.id == func.entry_block
                                && *ty == TypeId::STRING
                                && !ambiguous.contains(addr)
                                && slot >= func.params.len()
                                && literal(value)
                            {
                                literal_slots.insert(slot, pos);
                            }
                        }
                    }
                    MirInst::Load { .. } | MirInst::LocalAddr { .. } => {}
                    other => other.for_each_use(&mut reject_address),
                }
            }
            block.terminator.for_each_use(&mut reject_address);
        }
        let literal_source = |reg: &VReg| {
            if literal(reg) {
                return true;
            }
            if ambiguous.contains(reg) {
                return false;
            }
            let Some((
                block,
                pos,
                MirInst::Load {
                    addr,
                    ty: TypeId::STRING,
                    ..
                },
            )) = definitions.get(reg)
            else {
                return false;
            };
            let Some(slot) = addresses.get(addr) else { return false };
            !ambiguous.contains(addr)
                && !escaped.contains(slot)
                && literal_slots
                    .get(slot)
                    .is_some_and(|store| *block != func.entry_block || store < pos)
        };
        let mut candidates = HashSet::new();
        for block in &func.blocks {
            for (pos, inst) in block.instructions.iter().enumerate() {
                let MirInst::IndirectCall {
                    args,
                    param_types,
                    return_type: TypeId::I64,
                    ..
                } = inst
                else {
                    continue;
                };
                let ([value], [TypeId::STRING]) = (args.as_slice(), param_types.as_slice()) else {
                    continue;
                };
                if !func.builtin_text_slices.contains(value) || uses.get(value) != Some(&1) || ambiguous.contains(value)
                {
                    continue;
                }
                let Some((producer, idx, MirInst::Call { target, args, .. })) = definitions.get(value) else {
                    continue;
                };
                let [source, _, _, step] = args.as_slice() else {
                    continue;
                };
                if *producer == block.id
                    && *idx < pos
                    && target.name() == "rt_slice_text_bytes"
                    && literal_source(source)
                    && !ambiguous.contains(step)
                    && matches!(definitions.get(step), Some((_, _, MirInst::ConstInt { value: 1, .. })))
                {
                    candidates.insert(*value);
                }
            }
        }
        Self {
            candidates,
            tokens: HashMap::new(),
        }
    }

    pub(super) fn contains(&self, value: VReg) -> bool {
        self.candidates.contains(&value)
    }

    pub(super) fn record(&mut self, value: VReg, token: Value) {
        self.tokens.insert(value, token);
    }

    pub(super) fn token(&self, value: VReg) -> Option<Value> {
        self.tokens.get(&value).copied()
    }
}
