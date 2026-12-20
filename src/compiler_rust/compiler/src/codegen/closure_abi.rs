//! Compiler-generated closure operations. Authored calls retain their declared linkage.
use std::collections::HashMap;

use cranelift_codegen::ir::{types, AbiParam, FuncRef, InstBuilder, MemFlags, SigRef, Value};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{FuncId, Linkage, Module};

use super::common_backend::{BackendError, BackendResult};
use super::instr::{
    helpers::{adapt_call_args, adapted_call, resolve_runtime_func},
    InstrContext,
};

// Internal map key, never imported or obtained from an authored declaration.
pub(super) const PINNED_GETTER: &str = "$verified-core-c-closure-abi-v1";

pub(super) fn register<M: Module>(module: &mut M, funcs: &mut HashMap<&'static str, FuncId>) -> BackendResult<()> {
    let mut sig = module.make_signature();
    sig.returns.push(AbiParam::new(types::I64));
    let getter = module
        .declare_function("rt_seed_closure_abi_v1", Linkage::Import, &sig)
        .map_err(|e| BackendError::ModuleError(e.to_string()))?;
    funcs.insert(PINNED_GETTER, getter);
    for name in ["rt_string_slice_fresh", "rt_string_unscoped", "rt_string_release_fresh"] {
        let sig = super::runtime_sffi::spec_for(name)
            .expect("pinned text helper requires a seed runtime signature")
            .build_signature(module.isa().default_call_conv());
        let id = module.declare_function(name, Linkage::Import, &sig)
            .map_err(|e| BackendError::ModuleError(e.to_string()))?;
        funcs.insert(name, id);
    }
    Ok(())
}

pub(super) fn check_definitions(
    funcs: &HashMap<&'static str, FuncId>,
    defined: &std::collections::HashSet<String>,
) -> BackendResult<()> {
    if funcs.contains_key(PINNED_GETTER) {
        for name in [
            "rt_seed_closure_abi_v1",
            "rt_trap_div_zero",
            "rt_closure_new",
            "rt_closure_new_text_borrow",
            "rt_closure_set_capture",
            "rt_closure_get_capture",
            "rt_closure_func_ptr",
            "rt_string_new_literal",
            "rt_string_char_count",
            "rt_slice_text_bytes",
            "rt_string_slice_fresh",
            "rt_string_unscoped",
            "rt_string_release_fresh",
        ] {
            if defined.contains(name) {
                return Err(BackendError::ModuleError(format!(
                    "module defines a capsule-owned function {name}"
                )));
            }
        }
    }
    Ok(())
}

// Field order of RtSeedClosureAbiV1 in runtime.h. Admission supports 64-bit hosts.
#[derive(Clone, Copy)]
pub(super) enum ClosureOp {
    Create,
    CreateTextBorrow,
    SetCapture,
    GetCapture,
}

impl ClosureOp {
    fn name(self) -> &'static str {
        match self {
            Self::Create => "rt_closure_new",
            Self::CreateTextBorrow => "rt_closure_new_text_borrow",
            Self::SetCapture => "rt_closure_set_capture",
            Self::GetCapture => "rt_closure_get_capture",
        }
    }

    pub(super) fn bind<M: Module>(
        self,
        module: &mut M,
        builder: &mut FunctionBuilder,
        funcs: &HashMap<&'static str, FuncId>,
        legacy: FuncId,
    ) -> ClosureCall {
        if let Some(&getter) = funcs.get(PINNED_GETTER) {
            let sig = module
                .declarations()
                .get_function_decl(funcs[self.name()])
                .signature
                .clone();
            ClosureCall::Pinned {
                getter: module.declare_func_in_func(getter, builder.func),
                signature: builder.import_signature(sig),
                offset: self as i32 * 8,
            }
        } else {
            ClosureCall::Direct(module.declare_func_in_func(legacy, builder.func))
        }
    }

    pub(super) fn emit<M: Module>(
        self,
        ctx: &mut InstrContext<'_, M>,
        builder: &mut FunctionBuilder,
        args: &[Value],
    ) -> Value {
        let legacy = resolve_runtime_func(ctx, self.name());
        self.bind(ctx.module, builder, ctx.runtime_funcs, legacy)
            .emit(builder, args)
    }
}

pub(super) enum ClosureCall {
    Direct(FuncRef),
    Pinned {
        getter: FuncRef,
        signature: SigRef,
        offset: i32,
    },
}

impl ClosureCall {
    pub(super) fn emit(&self, builder: &mut FunctionBuilder, args: &[Value]) -> Value {
        let inst = match *self {
            Self::Direct(func) => adapted_call(builder, func, args),
            Self::Pinned {
                getter,
                signature,
                offset,
            } => {
                let get = builder.ins().call(getter, &[]);
                let table = builder.inst_results(get)[0];
                let entry = builder.ins().load(types::I64, MemFlags::new(), table, offset);
                let args = adapt_call_args(builder, signature, args);
                builder.ins().call_indirect(signature, entry, &args)
            }
        };
        builder.inst_results(inst)[0]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::common_backend::{create_isa_and_flags, BackendSettings};
    use super::super::runtime_sffi::spec_for;
    use cranelift_frontend::FunctionBuilderContext;
    use cranelift_object::{ObjectBuilder, ObjectModule};
    use simple_common::target::Target;

    #[test]
    fn pinned_descriptor_members_match_the_seed_call_signatures() {
        let (_, isa) = create_isa_and_flags(&BackendSettings::aot_for_target(Target::host())).unwrap();
        let obj = ObjectBuilder::new(isa, "seed_closure_abi", cranelift_module::default_libcall_names()).unwrap();
        let mut module = ObjectModule::new(obj);
        let mut funcs = HashMap::new();
        register(&mut module, &mut funcs).unwrap();
        let mut context = module.make_context();
        let mut builder_context = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
        for (op, offset, params, result) in [
            (ClosureOp::Create, 0, &[types::I64, types::I32][..], types::I64),
            (
                ClosureOp::CreateTextBorrow,
                8,
                &[types::I64, types::I32, types::I64][..],
                types::I64,
            ),
            (
                ClosureOp::SetCapture,
                16,
                &[types::I64, types::I32, types::I64][..],
                types::I8,
            ),
            (ClosureOp::GetCapture, 24, &[types::I64, types::I32][..], types::I64),
        ] {
            let sig = spec_for(op.name())
                .unwrap()
                .build_signature(module.isa().default_call_conv());
            let legacy = module.declare_function(op.name(), Linkage::Import, &sig).unwrap();
            funcs.insert(op.name(), legacy);
            let ClosureCall::Pinned {
                signature,
                offset: actual,
                ..
            } = op.bind(&mut module, &mut builder, &funcs, legacy)
            else {
                panic!("capsule member fell back to a direct call");
            };
            assert_eq!(actual, offset);
            let sig = &builder.func.dfg.signatures[signature];
            assert_eq!(sig.params.iter().map(|p| p.value_type).collect::<Vec<_>>(), params);
            assert_eq!(sig.returns[0].value_type, result);
        }
    }
}
