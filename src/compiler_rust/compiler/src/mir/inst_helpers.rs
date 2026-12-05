// =============================================================================
// Helper methods for MIR instructions
// =============================================================================
//
// This section contains utility methods for querying instruction properties:
// - dest(): Get destination register
// - uses(): Get source registers
// - is_async(): Check if instruction is async
// - is_nogc(): Check if instruction doesn't allocate

impl MirInst {
    /// Check if this instruction is async (non-blocking).
    pub fn is_async(&self) -> bool {
        self.effect().is_async()
    }

    /// Check if this instruction is nogc.
    pub fn is_nogc(&self) -> bool {
        self.effect().is_nogc()
    }

    /// Visit every register this instruction defines without allocating.
    #[inline]
    pub fn for_each_def(&self, mut f: impl FnMut(VReg)) {
        match self {
            MirInst::InlineAsm { outputs, .. } => {
                for (v, _) in outputs {
                    f(*v);
                }
            }
            _ => {
                if let Some(d) = self.dest() {
                    f(d);
                }
            }
        }
    }

    /// Every register this instruction defines. `dest()` covers the
    /// single-result instructions; `InlineAsm` is the one instruction that can
    /// define several (one per `out(reg)` operand).
    pub fn defs(&self) -> Vec<VReg> {
        match self {
            MirInst::InlineAsm { outputs, .. } => outputs.iter().map(|(v, _)| *v).collect(),
            _ => self.dest().into_iter().collect(),
        }
    }

    /// Destination register if this instruction defines one.
    pub fn dest(&self) -> Option<VReg> {
        match self {
            MirInst::ConstInt { dest, .. }
            | MirInst::ConstFloat { dest, .. }
            | MirInst::ConstBool { dest, .. }
            | MirInst::ConstString { dest, .. }
            | MirInst::ConstSymbol { dest, .. }
            | MirInst::Copy { dest, .. }
            | MirInst::AggregateCopy { dest, .. }
            | MirInst::BinOp { dest, .. }
            | MirInst::UnaryOp { dest, .. }
            | MirInst::Cast { dest, .. }
            | MirInst::Load { dest, .. }
            | MirInst::LocalAddr { dest, .. }
            | MirInst::GetElementPtr { dest, .. }
            | MirInst::GcAlloc { dest, .. }
            | MirInst::ArrayLit { dest, .. }
            | MirInst::TupleLit { dest, .. }
            | MirInst::VecLit { dest, .. }
            | MirInst::VecSum { dest, .. }
            | MirInst::VecProduct { dest, .. }
            | MirInst::VecMin { dest, .. }
            | MirInst::VecMax { dest, .. }
            | MirInst::VecAll { dest, .. }
            | MirInst::VecAny { dest, .. }
            | MirInst::VecExtract { dest, .. }
            | MirInst::VecWith { dest, .. }
            | MirInst::VecSqrt { dest, .. }
            | MirInst::VecAbs { dest, .. }
            | MirInst::VecFloor { dest, .. }
            | MirInst::VecCeil { dest, .. }
            | MirInst::VecRound { dest, .. }
            | MirInst::VecShuffle { dest, .. }
            | MirInst::VecBlend { dest, .. }
            | MirInst::VecSelect { dest, .. }
            | MirInst::VecLoad { dest, .. }
            | MirInst::VecGather { dest, .. }
            | MirInst::VecFma { dest, .. }
            | MirInst::VecRecip { dest, .. }
            | MirInst::VecMaskedLoad { dest, .. }
            | MirInst::VecMinVec { dest, .. }
            | MirInst::VecMaxVec { dest, .. }
            | MirInst::VecClamp { dest, .. }
            | MirInst::GpuAtomic { dest, .. }
            | MirInst::GpuAtomicCmpXchg { dest, .. }
            | MirInst::DictLit { dest, .. }
            | MirInst::IndexGet { dest, .. }
            | MirInst::SliceOp { dest, .. }
            | MirInst::Spread { dest, .. }
            | MirInst::FStringFormat { dest, .. }
            | MirInst::ClosureCreate { dest, .. }
            | MirInst::StructInit { dest, .. }
            | MirInst::FieldGet { dest, .. }
            | MirInst::PatternTest { dest, .. }
            | MirInst::PatternBind { dest, .. }
            | MirInst::EnumDiscriminant { dest, .. }
            | MirInst::EnumPayload { dest, .. }
            | MirInst::EnumUnit { dest, .. }
            | MirInst::EnumWith { dest, .. }
            | MirInst::UnionDiscriminant { dest, .. }
            | MirInst::UnionPayload { dest, .. }
            | MirInst::UnionWrap { dest, .. }
            | MirInst::FutureCreate { dest, .. }
            | MirInst::Await { dest, .. }
            | MirInst::ActorSpawn { dest, .. }
            | MirInst::ActorRecv { dest, .. }
            | MirInst::ActorJoin { dest, .. }
            | MirInst::GeneratorCreate { dest, .. }
            | MirInst::GeneratorNext { dest, .. }
            | MirInst::TryUnwrap { dest, .. }
            | MirInst::OptionSome { dest, .. }
            | MirInst::OptionNone { dest, .. }
            | MirInst::ResultOk { dest, .. }
            | MirInst::ResultErr { dest, .. }
            | MirInst::InterpEval { dest, .. }
            | MirInst::ContractOldCapture { dest, .. }
            | MirInst::GlobalLoad { dest, .. }
            | MirInst::PointerNew { dest, .. }
            | MirInst::PointerRef { dest, .. }
            | MirInst::PointerDeref { dest, .. }
            | MirInst::GpuGlobalId { dest, .. }
            | MirInst::GpuLocalId { dest, .. }
            | MirInst::GpuGroupId { dest, .. }
            | MirInst::GpuGlobalSize { dest, .. }
            | MirInst::GpuLocalSize { dest, .. }
            | MirInst::GpuNumGroups { dest, .. }
            | MirInst::GpuSharedAlloc { dest, .. }
            | MirInst::GpuLoadF64 { dest, .. }
            | MirInst::GpuLoadI64 { dest, .. }
            | MirInst::NeighborLoad { dest, .. }
            | MirInst::ParMap { dest, .. }
            | MirInst::ParReduce { dest, .. }
            | MirInst::ParFilter { dest, .. }
            | MirInst::UnitWiden { dest, .. }
            | MirInst::UnitNarrow { dest, .. }
            | MirInst::UnitSaturate { dest, .. }
            | MirInst::BoxInt { dest, .. }
            | MirInst::BoxFloat { dest, .. }
            | MirInst::UnboxInt { dest, .. }
            | MirInst::UnboxFloat { dest, .. } => Some(*dest),
            MirInst::ParForEach { .. } => None,
            MirInst::Call { dest, .. }
            | MirInst::IndirectCall { dest, .. }
            | MirInst::Wait { dest, .. }
            | MirInst::InterpCall { dest, .. }
            | MirInst::MethodCallStatic { dest, .. }
            | MirInst::MethodCallVirtual { dest, .. }
            | MirInst::BuiltinMethod { dest, .. }
            | MirInst::ExternMethodCall { dest, .. } => *dest,
            _ => None,
        }
    }

    /// Registers used by this instruction (excluding destination).
    pub fn uses(&self) -> Vec<VReg> {
        match self {
            MirInst::ConstInt { .. }
            | MirInst::ConstFloat { .. }
            | MirInst::ConstBool { .. }
            | MirInst::ConstString { .. }
            | MirInst::ConstSymbol { .. }
            | MirInst::GcAlloc { .. } => vec![],
            MirInst::InlineAsm { inputs, .. } => inputs.clone(),
            MirInst::Copy { src, .. } => vec![*src],
            MirInst::AggregateCopy { src, .. } => vec![*src],
            MirInst::BinOp { left, right, .. } => vec![*left, *right],
            MirInst::UnaryOp { operand, .. } => vec![*operand],
            MirInst::Cast { source, .. } => vec![*source],
            MirInst::Load { addr, .. } => vec![*addr],
            MirInst::Store { addr, value, .. } => vec![*addr, *value],
            MirInst::GlobalLoad { .. } => vec![],
            MirInst::GlobalStore { value, .. } => vec![*value],
            MirInst::LocalAddr { .. } => vec![],
            MirInst::GetElementPtr { base, index, .. } => vec![*base, *index],
            MirInst::Call { args, .. } => args.clone(),
            MirInst::IndirectCall { callee, args, .. } => {
                let mut v = Vec::with_capacity(1 + args.len());
                v.push(*callee);
                v.extend(args.iter().copied());
                v
            }
            MirInst::Wait { target, .. } => vec![*target],
            MirInst::PatternTest { subject, .. } => vec![*subject],
            MirInst::PatternBind { subject, .. } => vec![*subject],
            MirInst::EnumDiscriminant { value, .. } => vec![*value],
            MirInst::EnumPayload { value, .. } => vec![*value],
            MirInst::EnumUnit { .. } => vec![],
            MirInst::EnumWith { payload, .. } => vec![*payload],
            MirInst::UnionDiscriminant { value, .. } => vec![*value],
            MirInst::UnionPayload { value, .. } => vec![*value],
            MirInst::UnionWrap { value, .. } => vec![*value],
            MirInst::FutureCreate { .. } => vec![],
            MirInst::Await { future, .. } => vec![*future],
            MirInst::ActorSpawn { .. } => vec![],
            MirInst::ActorSend { actor, message } => vec![*actor, *message],
            MirInst::ActorRecv { .. } => vec![],
            MirInst::ActorJoin { actor, .. } => vec![*actor],
            MirInst::ActorReply { message } => vec![*message],
            MirInst::GeneratorCreate { .. } => vec![],
            MirInst::Yield { value } => vec![*value],
            MirInst::GeneratorNext { generator, .. } => vec![*generator],
            MirInst::TryUnwrap {
                value, error_dest, ..
            } => vec![*value, *error_dest],
            MirInst::OptionSome { value, .. } => vec![*value],
            MirInst::OptionNone { .. } => vec![],
            MirInst::ResultOk { value, .. } => vec![*value],
            MirInst::ResultErr { value, .. } => vec![*value],
            MirInst::TupleLit { elements, .. }
            | MirInst::ArrayLit { elements, .. }
            | MirInst::VecLit { elements, .. } => elements.clone(),
            MirInst::VecSum { source, .. }
            | MirInst::VecProduct { source, .. }
            | MirInst::VecMin { source, .. }
            | MirInst::VecMax { source, .. }
            | MirInst::VecAll { source, .. }
            | MirInst::VecAny { source, .. }
            | MirInst::VecSqrt { source, .. }
            | MirInst::VecAbs { source, .. }
            | MirInst::VecFloor { source, .. }
            | MirInst::VecCeil { source, .. }
            | MirInst::VecRound { source, .. } => vec![*source],
            MirInst::VecExtract { vector, index, .. } => vec![*vector, *index],
            MirInst::VecWith {
                vector,
                index,
                value,
                ..
            } => vec![*vector, *index, *value],
            MirInst::VecShuffle {
                source, indices, ..
            } => vec![*source, *indices],
            MirInst::VecBlend {
                first,
                second,
                indices,
                ..
            } => vec![*first, *second, *indices],
            MirInst::VecSelect {
                mask,
                if_true,
                if_false,
                ..
            } => vec![*mask, *if_true, *if_false],
            MirInst::VecLoad { array, offset, .. } => vec![*array, *offset],
            MirInst::VecStore {
                source,
                array,
                offset,
            } => vec![*source, *array, *offset],
            MirInst::VecGather { array, indices, .. } => vec![*array, *indices],
            MirInst::VecScatter {
                source,
                array,
                indices,
            } => vec![*source, *array, *indices],
            MirInst::VecFma { a, b, c, .. } => vec![*a, *b, *c],
            MirInst::VecRecip { source, .. } => vec![*source],
            MirInst::VecMaskedLoad {
                array,
                offset,
                mask,
                default,
                ..
            } => vec![*array, *offset, *mask, *default],
            MirInst::VecMaskedStore {
                source,
                array,
                offset,
                mask,
            } => vec![*source, *array, *offset, *mask],
            MirInst::VecMinVec { a, b, .. } => vec![*a, *b],
            MirInst::VecMaxVec { a, b, .. } => vec![*a, *b],
            MirInst::VecClamp { source, lo, hi, .. } => vec![*source, *lo, *hi],
            MirInst::GpuAtomic { ptr, value, .. } => vec![*ptr, *value],
            MirInst::GpuAtomicCmpXchg {
                ptr,
                expected,
                desired,
                ..
            } => vec![*ptr, *expected, *desired],
            MirInst::DictLit { keys, values, .. } => {
                let mut v = Vec::with_capacity(keys.len() + values.len());
                v.extend(keys.iter().copied());
                v.extend(values.iter().copied());
                v
            }
            MirInst::IndexGet {
                collection, index, ..
            } => vec![*collection, *index],
            MirInst::IndexSet {
                collection,
                index,
                value,
            } => vec![*collection, *index, *value],
            MirInst::SliceOp {
                collection,
                start,
                end,
                step,
                ..
            } => {
                let mut v = vec![*collection];
                if let Some(s) = start {
                    v.push(*s);
                }
                if let Some(e) = end {
                    v.push(*e);
                }
                if let Some(s) = step {
                    v.push(*s);
                }
                v
            }
            MirInst::Spread { source, .. } => vec![*source],
            MirInst::StructInit { field_values, .. } => field_values.clone(),
            MirInst::FieldGet { object, .. } => vec![*object],
            MirInst::FieldSet { object, value, .. } => vec![*object, *value],
            MirInst::MethodCallStatic { receiver, args, .. }
            | MirInst::MethodCallVirtual { receiver, args, .. } => {
                let mut v = Vec::with_capacity(1 + args.len());
                v.push(*receiver);
                v.extend(args.iter().copied());
                v
            }
            MirInst::BuiltinMethod { receiver, args, .. } => {
                let mut v = Vec::with_capacity(1 + args.len());
                v.push(*receiver);
                v.extend(args.iter().copied());
                v
            }
            MirInst::ExternMethodCall {
                receiver, args, ..
            } => {
                let mut v = Vec::with_capacity(1 + args.len());
                if let Some(r) = receiver {
                    v.push(*r);
                }
                v.extend(args.iter().copied());
                v
            }
            MirInst::FStringFormat { parts, .. } => {
                let mut v = Vec::new();
                for part in parts {
                    match part {
                        FStringPart::Literal(_) => {}
                        FStringPart::Expr(reg) | FStringPart::ExprWithFormat(reg, _) => v.push(*reg),
                    }
                }
                v
            }
            MirInst::ClosureCreate { captures, .. } => captures.clone(),
            MirInst::InterpCall { args, .. } => args.clone(),
            MirInst::InterpEval { .. } => vec![],
            MirInst::ContractCheck { condition, .. } => vec![*condition],
            MirInst::ContractOldCapture { value, .. } => vec![*value],
            // Coverage probes
            MirInst::DecisionProbe { result, .. } => vec![*result],
            MirInst::ConditionProbe { result, .. } => vec![*result],
            MirInst::PathProbe { .. } => vec![], // No register uses
            MirInst::UnitBoundCheck { value, .. } => vec![*value],
            MirInst::UnitWiden { value, .. } => vec![*value],
            MirInst::UnitNarrow { value, .. } => vec![*value],
            MirInst::UnitSaturate { value, .. } => vec![*value],
            MirInst::PointerNew { value, .. } => vec![*value],
            MirInst::PointerRef { source, .. } => vec![*source],
            MirInst::PointerDeref { pointer, .. } => vec![*pointer],
            // GPU instructions
            MirInst::GpuGlobalId { .. }
            | MirInst::GpuLocalId { .. }
            | MirInst::GpuGroupId { .. }
            | MirInst::GpuGlobalSize { .. }
            | MirInst::GpuLocalSize { .. }
            | MirInst::GpuNumGroups { .. }
            | MirInst::GpuBarrier
            | MirInst::GpuMemFence { .. }
            | MirInst::GpuSharedAlloc { .. } => vec![],
            MirInst::GpuLoadF64 { ptr, index, .. }
            | MirInst::GpuLoadI64 { ptr, index, .. } => vec![*ptr, *index],
            MirInst::GpuStoreF64 { ptr, index, value }
            | MirInst::GpuStoreI64 { ptr, index, value } => vec![*ptr, *index, *value],
            MirInst::NeighborLoad { array, .. } => vec![*array],
            // Parallel iterator instructions
            MirInst::ParMap { input, closure, .. } => vec![*input, *closure],
            MirInst::ParReduce {
                input,
                initial,
                closure,
                ..
            } => vec![*input, *initial, *closure],
            MirInst::ParFilter {
                input, predicate, ..
            } => vec![*input, *predicate],
            MirInst::ParForEach { input, closure, .. } => vec![*input, *closure],
            // Memory safety instructions
            MirInst::Drop { value, .. } => vec![*value],
            MirInst::EndScope { .. } => vec![], // No register uses
            // Value boxing instructions
            MirInst::BoxInt { value, .. } => vec![*value],
            MirInst::BoxFloat { value, .. } => vec![*value],
            MirInst::UnboxInt { value, .. } => vec![*value],
            MirInst::UnboxFloat { value, .. } => vec![*value],
        }
    }

    /// Visit every register used by this instruction (excluding destination) without allocating.
    pub fn for_each_use(&self, mut f: impl FnMut(VReg)) {
        match self {
            MirInst::ConstInt { .. }
            | MirInst::ConstFloat { .. }
            | MirInst::ConstBool { .. }
            | MirInst::ConstString { .. }
            | MirInst::ConstSymbol { .. }
            | MirInst::GcAlloc { .. }
            | MirInst::GlobalLoad { .. }
            | MirInst::LocalAddr { .. }
            | MirInst::EnumUnit { .. }
            | MirInst::FutureCreate { .. }
            | MirInst::ActorSpawn { .. }
            | MirInst::ActorRecv { .. }
            | MirInst::GeneratorCreate { .. }
            | MirInst::OptionNone { .. }
            | MirInst::InterpEval { .. }
            | MirInst::PathProbe { .. }
            | MirInst::GpuGlobalId { .. }
            | MirInst::GpuLocalId { .. }
            | MirInst::GpuGroupId { .. }
            | MirInst::GpuGlobalSize { .. }
            | MirInst::GpuLocalSize { .. }
            | MirInst::GpuNumGroups { .. }
            | MirInst::GpuBarrier
            | MirInst::GpuMemFence { .. }
            | MirInst::GpuSharedAlloc { .. }
            | MirInst::EndScope { .. } => {}
            MirInst::InlineAsm { inputs, .. } => {
                for r in inputs {
                    f(*r);
                }
            }
            MirInst::Copy { src, .. }
            | MirInst::AggregateCopy { src, .. }
            | MirInst::Spread { source: src, .. } => f(*src),
            MirInst::BinOp { left, right, .. } => {
                f(*left);
                f(*right);
            }
            MirInst::UnaryOp { operand, .. } => f(*operand),
            MirInst::Cast { source, .. } => f(*source),
            MirInst::Load { addr, .. } => f(*addr),
            MirInst::Store { addr, value, .. } => {
                f(*addr);
                f(*value);
            }
            MirInst::GlobalStore { value, .. } => f(*value),
            MirInst::GetElementPtr { base, index, .. } => {
                f(*base);
                f(*index);
            }
            MirInst::Call { args, .. } | MirInst::InterpCall { args, .. } => {
                for r in args {
                    f(*r);
                }
            }
            MirInst::IndirectCall { callee, args, .. } => {
                f(*callee);
                for r in args {
                    f(*r);
                }
            }
            MirInst::Wait { target, .. } => f(*target),
            MirInst::PatternTest { subject, .. } | MirInst::PatternBind { subject, .. } => f(*subject),
            MirInst::EnumDiscriminant { value, .. }
            | MirInst::EnumPayload { value, .. }
            | MirInst::UnionDiscriminant { value, .. }
            | MirInst::UnionPayload { value, .. }
            | MirInst::UnionWrap { value, .. }
            | MirInst::OptionSome { value, .. }
            | MirInst::ResultOk { value, .. }
            | MirInst::ResultErr { value, .. }
            | MirInst::Yield { value }
            | MirInst::ContractOldCapture { value, .. }
            | MirInst::UnitBoundCheck { value, .. }
            | MirInst::UnitWiden { value, .. }
            | MirInst::UnitNarrow { value, .. }
            | MirInst::UnitSaturate { value, .. }
            | MirInst::PointerNew { value, .. }
            | MirInst::BoxInt { value, .. }
            | MirInst::BoxFloat { value, .. }
            | MirInst::UnboxInt { value, .. }
            | MirInst::UnboxFloat { value, .. }
            | MirInst::Drop { value, .. } => f(*value),
            MirInst::EnumWith { payload, .. } => f(*payload),
            MirInst::Await { future, .. } => f(*future),
            MirInst::ActorSend { actor, message } => {
                f(*actor);
                f(*message);
            }
            MirInst::ActorJoin { actor, .. } => f(*actor),
            MirInst::ActorReply { message } => f(*message),
            MirInst::GeneratorNext { generator, .. } => f(*generator),
            MirInst::TryUnwrap {
                value, error_dest, ..
            } => {
                f(*value);
                f(*error_dest);
            }
            MirInst::TupleLit { elements, .. }
            | MirInst::ArrayLit { elements, .. }
            | MirInst::VecLit { elements, .. } => {
                for r in elements {
                    f(*r);
                }
            }
            MirInst::VecSum { source, .. }
            | MirInst::VecProduct { source, .. }
            | MirInst::VecMin { source, .. }
            | MirInst::VecMax { source, .. }
            | MirInst::VecAll { source, .. }
            | MirInst::VecAny { source, .. }
            | MirInst::VecSqrt { source, .. }
            | MirInst::VecAbs { source, .. }
            | MirInst::VecFloor { source, .. }
            | MirInst::VecCeil { source, .. }
            | MirInst::VecRound { source, .. }
            | MirInst::VecRecip { source, .. } => f(*source),
            MirInst::VecExtract { vector, index, .. } => {
                f(*vector);
                f(*index);
            }
            MirInst::VecWith {
                vector, index, value, ..
            } => {
                f(*vector);
                f(*index);
                f(*value);
            }
            MirInst::VecShuffle { source, indices, .. } => {
                f(*source);
                f(*indices);
            }
            MirInst::VecBlend {
                first, second, indices, ..
            } => {
                f(*first);
                f(*second);
                f(*indices);
            }
            MirInst::VecSelect {
                mask, if_true, if_false, ..
            } => {
                f(*mask);
                f(*if_true);
                f(*if_false);
            }
            MirInst::VecLoad { array, offset, .. } => {
                f(*array);
                f(*offset);
            }
            MirInst::VecStore { source, array, offset } => {
                f(*source);
                f(*array);
                f(*offset);
            }
            MirInst::VecGather { array, indices, .. } => {
                f(*array);
                f(*indices);
            }
            MirInst::VecScatter {
                source, array, indices,
            } => {
                f(*source);
                f(*array);
                f(*indices);
            }
            MirInst::VecFma { a, b, c, .. } => {
                f(*a);
                f(*b);
                f(*c);
            }
            MirInst::VecMaskedLoad {
                array,
                offset,
                mask,
                default,
                ..
            } => {
                f(*array);
                f(*offset);
                f(*mask);
                f(*default);
            }
            MirInst::VecMaskedStore {
                source,
                array,
                offset,
                mask,
            } => {
                f(*source);
                f(*array);
                f(*offset);
                f(*mask);
            }
            MirInst::VecMinVec { a, b, .. } | MirInst::VecMaxVec { a, b, .. } => {
                f(*a);
                f(*b);
            }
            MirInst::VecClamp { source, lo, hi, .. } => {
                f(*source);
                f(*lo);
                f(*hi);
            }
            MirInst::GpuAtomic { ptr, value, .. } => {
                f(*ptr);
                f(*value);
            }
            MirInst::GpuAtomicCmpXchg {
                ptr, expected, desired, ..
            } => {
                f(*ptr);
                f(*expected);
                f(*desired);
            }
            MirInst::DictLit { keys, values, .. } => {
                for r in keys {
                    f(*r);
                }
                for r in values {
                    f(*r);
                }
            }
            MirInst::IndexGet { collection, index, .. } => {
                f(*collection);
                f(*index);
            }
            MirInst::IndexSet {
                collection, index, value,
            } => {
                f(*collection);
                f(*index);
                f(*value);
            }
            MirInst::SliceOp {
                collection,
                start,
                end,
                step,
                ..
            } => {
                f(*collection);
                if let Some(s) = start {
                    f(*s);
                }
                if let Some(e) = end {
                    f(*e);
                }
                if let Some(s) = step {
                    f(*s);
                }
            }
            MirInst::StructInit { field_values, .. } => {
                for r in field_values {
                    f(*r);
                }
            }
            MirInst::FieldGet { object, .. } => f(*object),
            MirInst::FieldSet { object, value, .. } => {
                f(*object);
                f(*value);
            }
            MirInst::MethodCallStatic { receiver, args, .. }
            | MirInst::MethodCallVirtual { receiver, args, .. }
            | MirInst::BuiltinMethod { receiver, args, .. } => {
                f(*receiver);
                for r in args {
                    f(*r);
                }
            }
            MirInst::ExternMethodCall { receiver, args, .. } => {
                if let Some(r) = receiver {
                    f(*r);
                }
                for r in args {
                    f(*r);
                }
            }
            MirInst::FStringFormat { parts, .. } => {
                for part in parts {
                    match part {
                        FStringPart::Literal(_) => {}
                        FStringPart::Expr(reg) | FStringPart::ExprWithFormat(reg, _) => f(*reg),
                    }
                }
            }
            MirInst::ClosureCreate { captures, .. } => {
                for r in captures {
                    f(*r);
                }
            }
            MirInst::ContractCheck { condition, .. } => f(*condition),
            MirInst::DecisionProbe { result, .. } | MirInst::ConditionProbe { result, .. } => f(*result),
            MirInst::PointerRef { source, .. } => f(*source),
            MirInst::PointerDeref { pointer, .. } => f(*pointer),
            MirInst::GpuLoadF64 { ptr, index, .. } | MirInst::GpuLoadI64 { ptr, index, .. } => {
                f(*ptr);
                f(*index);
            }
            MirInst::GpuStoreF64 { ptr, index, value } | MirInst::GpuStoreI64 { ptr, index, value } => {
                f(*ptr);
                f(*index);
                f(*value);
            }
            MirInst::NeighborLoad { array, .. } => f(*array),
            MirInst::ParMap { input, closure, .. } | MirInst::ParForEach { input, closure, .. } => {
                f(*input);
                f(*closure);
            }
            MirInst::ParReduce {
                input, initial, closure, ..
            } => {
                f(*input);
                f(*initial);
                f(*closure);
            }
            MirInst::ParFilter { input, predicate, .. } => {
                f(*input);
                f(*predicate);
            }
        }
    }
}
