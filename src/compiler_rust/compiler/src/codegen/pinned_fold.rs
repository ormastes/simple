//! Private managed callback for a verified C packed fold. The actual C reduce
//! loop owns item tokens. Only this wrapper owns superseded accumulator tokens.
use super::closure_abi::ClosureOp;
use super::common_backend::{BackendError, BackendResult, CodegenBackend};
use crate::hir::TypeId;
use crate::mir::{CallTarget, MirFunction, MirInst, Terminator};
use cranelift_codegen::ir::{types, InstBuilder, UserFuncName};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Module};

pub(super) fn is_erased_add(func: &MirFunction) -> bool {
    let [block] = func.blocks.as_slice() else { return false };
    let [_, acc, item] = func.params.as_slice() else {
        return false;
    };
    let Some(meta) = func.outlined_bodies.get(&block.id) else {
        return false;
    };
    if !meta.is_lambda
        || meta.lambda_returns_bool
        || !meta.lambda_capture_local_indices.is_empty()
        || acc.ty != TypeId::ANY
        || item.ty != TypeId::ANY
        || func.return_type != TypeId::ANY
    {
        return false;
    }
    matches!((&block.instructions[..], &block.terminator), ([
        MirInst::LocalAddr { dest: a, local_index: 1 },
        MirInst::Load { dest: left, addr: p, ty: TypeId::ANY },
        MirInst::LocalAddr { dest: b, local_index: 2 },
        MirInst::Load { dest: right, addr: q, ty: TypeId::ANY },
        MirInst::Call { dest: Some(sum), target: CallTarget::Pure(name), args },
    ], Terminator::Return(Some(result))) if a == p && b == q && name == "rt_any_add"
        && args.as_slice() == [*left, *right] && result == sum)
}

impl<M: Module> CodegenBackend<M> {
    pub(super) fn emit_fold_wrapper(&mut self, real_entry: FuncId) -> BackendResult<()> {
        let sig = self
            .module
            .declarations()
            .get_function_decl(real_entry)
            .signature
            .clone();
        let wrapper = self
            .module
            .declare_anonymous_function(&sig)
            .map_err(|e| BackendError::ModuleError(e.to_string()))?;
        self.module.clear_context(&mut self.ctx);
        self.ctx.func.signature = sig;
        self.ctx.func.name = UserFuncName::user(0, wrapper.as_u32());
        let mut frontend = FunctionBuilderContext::new();
        {
            let mut b = FunctionBuilder::new(&mut self.ctx.func, &mut frontend);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            b.seal_block(entry);
            let get = ClosureOp::bind_get_capture(
                &mut self.module,
                &mut b,
                &self.runtime_funcs,
                self.runtime_funcs["rt_closure_get_capture"],
                self.func_ids.closure_fast_layout(),
            );
            let set = ClosureOp::SetCapture.bind(
                &mut self.module,
                &mut b,
                &self.runtime_funcs,
                self.runtime_funcs["rt_closure_set_capture"],
            );
            let callback = self.module.declare_func_in_func(real_entry, b.func);
            let token = self
                .module
                .declare_func_in_func(self.runtime_funcs["rt_float_unscoped_token"], b.func);
            let release = self
                .module
                .declare_func_in_func(self.runtime_funcs["rt_float_release_fresh_unless_returned"], b.func);
            let wrapper = b.block_params(entry)[0];
            let acc = b.block_params(entry)[1];
            let item = b.block_params(entry)[2];
            let zero = b.ins().iconst(types::I64, 0);
            let one = b.ins().iconst(types::I64, 1);
            let real = get.emit(&mut b, &[wrapper, zero]);
            let previous = get.emit(&mut b, &[wrapper, one]);
            let call = b.ins().call(callback, &[real, acc, item]);
            let result = b.inst_results(call)[0];
            let sampled = b.ins().call(token, &[result]);
            let owned = b.inst_results(sampled)[0];
            let stored = set.emit(&mut b, &[wrapper, one, owned]);
            let safe_previous = b.ins().select(stored, previous, zero);
            b.ins().call(release, &[safe_previous, result]);
            b.ins().return_(&[result]);
            b.finalize();
        }
        super::shared::define_function_aligned(&mut self.module, wrapper, &mut self.ctx)
            .map_err(|e| BackendError::ModuleError(format!("define private fold wrapper: {e}")))?;
        self.module.clear_context(&mut self.ctx);
        self.func_ids.fold_wrappers.push((real_entry, wrapper));
        Ok(())
    }
}
