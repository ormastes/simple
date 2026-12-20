//! Sole-use float boxes passed to an exact erased addition entry in a verified C capsule.
use crate::hir::TypeId;
use crate::mir::{CallTarget, MirFunction, MirInst, Terminator, VReg};
use cranelift_codegen::ir::Value;
use std::collections::{HashMap, HashSet};

pub(crate) fn is_unary_add(func: &MirFunction) -> bool {
    let [block] = func.blocks.as_slice() else { return false };
    let [_, arg] = func.params.as_slice() else { return false };
    let Some(meta) = func.outlined_bodies.get(&block.id) else {
        return false;
    };
    if !meta.is_lambda || meta.lambda_returns_bool || arg.ty != TypeId::ANY || func.return_type != TypeId::ANY {
        return false;
    }
    if !meta.lambda_capture_local_indices.is_empty() {
        return false;
    }
    // Only this straight-line private copy can carry the incoming handle.
    // The operator sees it twice, and no other call or store can retain it.
    matches!((&block.instructions[..], &block.terminator), ([
        MirInst::LocalAddr { dest: parameter, local_index: 1 },
        MirInst::Load { dest: incoming, addr: source, ty: TypeId::ANY },
        MirInst::LocalAddr { dest: local, local_index: slot },
        MirInst::Store { addr: target, value, ty: TypeId::ANY },
        MirInst::LocalAddr { dest: a, local_index: left_slot },
        MirInst::Load { dest: x, addr: p, ty: TypeId::ANY },
        MirInst::LocalAddr { dest: b, local_index: right_slot },
        MirInst::Load { dest: y, addr: q, ty: TypeId::ANY },
        MirInst::Call { dest: Some(sum), target: CallTarget::Pure(name), args },
    ], Terminator::Return(Some(result))) if parameter == source && incoming == value && local == target
        && *slot >= func.params.len() && left_slot == slot && right_slot == slot
        && a == p && b == q && name == "rt_any_add" && args.as_slice() == [*x, *y] && result == sum)
}

#[derive(Default)]
pub(crate) struct FreshArguments {
    boxes: HashSet<VReg>,
    tokens: HashMap<VReg, Value>,
    decoded_results: HashSet<VReg>,
    result_tokens: HashMap<VReg, Value>,
}

impl FreshArguments {
    pub(super) fn new(func: &MirFunction, enabled: bool) -> Self {
        if !enabled {
            return Self::default();
        }
        let mut boxes = HashSet::new();
        let mut decoded_results = HashSet::new();
        for block in &func.blocks {
            for pair in block.instructions.windows(2) {
                if let [MirInst::BoxFloat { dest, .. }, MirInst::IndirectCall {
                    args,
                    param_types,
                    return_type: TypeId::ANY,
                    ..
                }] = pair
                {
                    if args.as_slice() == [*dest] && param_types.as_slice() == [TypeId::ANY] {
                        boxes.insert(*dest);
                    }
                }
                if let [MirInst::IndirectCall { dest: Some(result), .. }, MirInst::Call {
                    target: CallTarget::Pure(name),
                    args,
                    ..
                }] = pair
                {
                    if name == "rt_value_as_float" && args.as_slice() == [*result] {
                        decoded_results.insert(*result);
                    }
                }
            }
        }
        if boxes.is_empty() {
            return Self::default();
        }
        let mut defs = HashMap::<VReg, usize>::new();
        let mut uses = HashMap::<VReg, usize>::new();
        for block in &func.blocks {
            for inst in &block.instructions {
                inst.for_each_def(|reg| *defs.entry(reg).or_default() += 1);
                inst.for_each_use(|reg| *uses.entry(reg).or_default() += 1);
            }
            for reg in block.terminator.uses() {
                *uses.entry(reg).or_default() += 1;
            }
        }
        boxes.retain(|r| defs.get(r) == Some(&1) && uses.get(r) == Some(&1));
        decoded_results.retain(|r| defs.get(r) == Some(&1) && uses.get(r) == Some(&1));
        Self {
            decoded_results,
            result_tokens: HashMap::new(),
            boxes,
            tokens: HashMap::new(),
        }
    }

    pub(super) fn decoded_result(&self, reg: VReg) -> bool {
        self.decoded_results.contains(&reg)
    }

    pub(super) fn record_result(&mut self, reg: VReg, token: Value) {
        self.result_tokens.insert(reg, token);
    }

    pub(super) fn take_result(&mut self, reg: VReg) -> Option<Value> {
        self.result_tokens.remove(&reg)
    }

    pub(super) fn is_fresh(&self, reg: VReg) -> bool {
        self.boxes.contains(&reg)
    }
    pub(super) fn record(&mut self, reg: VReg, token: Value) {
        self.tokens.insert(reg, token);
    }
    pub(super) fn token(&self, reg: VReg) -> Option<Value> {
        self.tokens.get(&reg).copied()
    }
}
