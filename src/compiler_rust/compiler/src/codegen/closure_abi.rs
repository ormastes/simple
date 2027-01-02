//! Compiler-generated closure operations. Authored calls retain their declared linkage.
use std::cell::Cell;
use std::collections::HashMap;

use cranelift_codegen::ir::{
    condcodes::IntCC, types, AbiParam, Block, FuncRef, GlobalValue, InstBuilder, MemFlags, SigRef, Value,
};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::{DataDescription, FuncId, FuncOrDataId, Linkage, Module};

use crate::linker::PinnedClosureLayout;

use super::common_backend::{BackendError, BackendResult};
use super::instr::{
    helpers::{adapt_call_args, adapted_call, resolve_runtime_func},
    InstrContext,
};

// Internal map key, never imported or obtained from an authored declaration.
pub(super) const PINNED_GETTER: &str = "$verified-core-c-closure-abi-v1";
const ABI_CACHE_DATA: &str = "$verified-core-c-closure-abi-v1-cache";
const FAST_RECENT_SYM: &str = "rt_seed_closure_st_recent_v1";
const SINGLE_THREADED_SYM: &str = "__libc_single_threaded";

fn declare_zeroinit_cache<M: Module>(module: &mut M, name: &str, bytes: usize) -> BackendResult<()> {
    let mut desc = DataDescription::new();
    desc.define_zeroinit(bytes);
    desc.set_align(8);
    let id = module
        .declare_data(name, Linkage::Local, true, false)
        .map_err(|e| BackendError::ModuleError(e.to_string()))?;
    module
        .define_data(id, &desc)
        .map_err(|e| BackendError::ModuleError(e.to_string()))?;
    Ok(())
}

pub(super) fn register<M: Module>(
    module: &mut M,
    funcs: &mut HashMap<&'static str, FuncId>,
    fast_abi: bool,
) -> BackendResult<()> {
    let mut sig = module.make_signature();
    sig.returns.push(AbiParam::new(types::I64));
    let getter = module
        .declare_function("rt_seed_closure_abi_v1", Linkage::Import, &sig)
        .map_err(|e| BackendError::ModuleError(e.to_string()))?;
    funcs.insert(PINNED_GETTER, getter);
    declare_zeroinit_cache(module, ABI_CACHE_DATA, 8)?;
    if fast_abi {
        module
            .declare_data(FAST_RECENT_SYM, Linkage::Import, true, false)
            .map_err(|e| BackendError::ModuleError(e.to_string()))?;
        module
            .declare_data(SINGLE_THREADED_SYM, Linkage::Import, false, false)
            .map_err(|e| BackendError::ModuleError(e.to_string()))?;
    }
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
            "rt_seed_closure_layout_v1",
            "rt_seed_closure_st_recent_v1",
            "__libc_single_threaded",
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
#[derive(Clone, Copy, PartialEq, Eq)]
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
        self.bind_impl(module, builder, funcs, legacy, None)
    }

    pub(super) fn bind_get_capture<M: Module>(
        module: &mut M,
        builder: &mut FunctionBuilder,
        funcs: &HashMap<&'static str, FuncId>,
        legacy: FuncId,
        fast_layout: Option<PinnedClosureLayout>,
    ) -> ClosureCall {
        Self::GetCapture.bind_impl(module, builder, funcs, legacy, fast_layout)
    }

    fn bind_impl<M: Module>(
        self,
        module: &mut M,
        builder: &mut FunctionBuilder,
        funcs: &HashMap<&'static str, FuncId>,
        legacy: FuncId,
        fast_layout: Option<PinnedClosureLayout>,
    ) -> ClosureCall {
        if let Some(&getter) = funcs.get(PINNED_GETTER) {
            let sig = module
                .declarations()
                .get_function_decl(funcs[self.name()])
                .signature
                .clone();
            let cache = match module.get_name(ABI_CACHE_DATA) {
                Some(FuncOrDataId::Data(id)) => Some(module.declare_data_in_func(id, builder.func)),
                _ => None,
            };
            let fast_get = if self == Self::GetCapture {
                let data_gv = |name: &str, builder: &mut FunctionBuilder| -> Option<GlobalValue> {
                    match module.get_name(name) {
                        Some(FuncOrDataId::Data(id)) => Some(module.declare_data_in_func(id, builder.func)),
                        _ => None,
                    }
                };
                fast_layout.and_then(|layout| {
                    let recent_gv = data_gv(FAST_RECENT_SYM, builder)?;
                    let st_gv = data_gv(SINGLE_THREADED_SYM, builder)?;
                    Some(FastGetCapture {
                        recent_gv,
                        st_gv,
                        layout,
                        validated: Cell::new(None),
                    })
                })
            } else {
                None
            };
            ClosureCall::Pinned {
                getter: module.declare_func_in_func(getter, builder.func),
                cache,
                signature: builder.import_signature(sig),
                offset: self as i32 * 8,
                fast_get,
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

#[derive(Clone, Copy)]
struct ValidatedClosure {
    block: Block,
    closure_val: Value,
    ptr: Value,
    cap_cnt: Value,
}

pub(super) struct FastGetCapture {
    recent_gv: GlobalValue,
    st_gv: GlobalValue,
    layout: PinnedClosureLayout,
    validated: Cell<Option<ValidatedClosure>>,
}

pub(super) enum ClosureCall {
    Direct(FuncRef),
    Pinned {
        getter: FuncRef,
        cache: Option<GlobalValue>,
        signature: SigRef,
        offset: i32,
        fast_get: Option<FastGetCapture>,
    },
}

fn load_cached_table(builder: &mut FunctionBuilder, getter: FuncRef, cache: Option<GlobalValue>, cold: bool) -> Value {
    let Some(cache_gv) = cache else {
        let get = builder.ins().call(getter, &[]);
        return builder.inst_results(get)[0];
    };
    let cache_addr = builder.ins().global_value(types::I64, cache_gv);
    let cached = builder.ins().load(types::I64, MemFlags::new(), cache_addr, 0);
    let init_block = builder.create_block();
    let ready_block = builder.create_block();
    builder.set_cold_block(init_block);
    if cold {
        builder.set_cold_block(ready_block);
    }
    builder.append_block_param(ready_block, types::I64);
    let is_zero = builder.ins().icmp_imm(IntCC::Equal, cached, 0);
    builder.ins().brif(is_zero, init_block, &[], ready_block, &[cached]);

    builder.switch_to_block(init_block);
    builder.seal_block(init_block);
    let get = builder.ins().call(getter, &[]);
    let fetched = builder.inst_results(get)[0];
    builder.ins().store(MemFlags::new(), fetched, cache_addr, 0);
    builder.ins().jump(ready_block, &[fetched]);

    builder.switch_to_block(ready_block);
    builder.seal_block(ready_block);
    builder.block_params(ready_block)[0]
}

fn emit_pinned_slow(
    builder: &mut FunctionBuilder,
    getter: FuncRef,
    cache: Option<GlobalValue>,
    signature: SigRef,
    offset: i32,
    args: &[Value],
    cold: bool,
) -> Value {
    let table = load_cached_table(builder, getter, cache, cold);
    let entry = builder.ins().load(types::I64, MemFlags::new(), table, offset);
    let call = builder.ins().call_indirect(signature, entry, args);
    builder.inst_results(call)[0]
}

fn emit_fast_get_capture(
    builder: &mut FunctionBuilder,
    getter: FuncRef,
    cache: Option<GlobalValue>,
    signature: SigRef,
    offset: i32,
    fast: &FastGetCapture,
    args: &[Value],
) -> Value {
    let adapted = adapt_call_args(builder, signature, args);
    let closure_val = adapted[0];
    let idx32 = adapted[1];
    let idx64 = builder.ins().uextend(types::I64, idx32);
    let layout = fast.layout;

    // Reuse prior sequential validation of the same closure handle in this block.
    if let Some(prev) = fast.validated.get() {
        if prev.closure_val == closure_val && builder.current_block() == Some(prev.block) {
            let load_block = builder.create_block();
            let slow_block = builder.create_block();
            let done_block = builder.create_block();
            builder.set_cold_block(slow_block);
            builder.append_block_param(done_block, types::I64);

            let has_ptr = builder.ins().icmp_imm(IntCC::NotEqual, prev.ptr, 0);
            let bounds_ok = builder.ins().icmp(IntCC::SignedGreaterThan, prev.cap_cnt, idx64);
            let ok = builder.ins().band(has_ptr, bounds_ok);
            builder.ins().brif(ok, load_block, &[], slow_block, &[]);

            builder.switch_to_block(load_block);
            builder.seal_block(load_block);
            let byte_off = builder.ins().ishl_imm(idx64, 3);
            let cap_base = builder.ins().iadd(prev.ptr, byte_off);
            let cap_val = builder.ins().load(types::I64, MemFlags::new(), cap_base, layout.captures_offset);
            builder.ins().jump(done_block, &[cap_val]);

            builder.switch_to_block(slow_block);
            builder.seal_block(slow_block);
            let slow_val = emit_pinned_slow(builder, getter, cache, signature, offset, &adapted, true);
            builder.ins().jump(done_block, &[slow_val]);

            builder.switch_to_block(done_block);
            builder.seal_block(done_block);
            fast.validated.set(Some(ValidatedClosure {
                block: done_block,
                ..prev
            }));
            return builder.block_params(done_block)[0];
        }
    }

    let hdr_block = builder.create_block();
    let cnt_block = builder.create_block();
    let load_block = builder.create_block();
    let slow_block = builder.create_block();
    let done_block = builder.create_block();
    builder.set_cold_block(slow_block);
    builder.append_block_param(done_block, types::I64);
    builder.append_block_param(done_block, types::I64);
    builder.append_block_param(done_block, types::I64);

    let st_addr = builder.ins().global_value(types::I64, fast.st_gv);
    let recent_addr = builder.ins().global_value(types::I64, fast.recent_gv);
    let st_flag = builder.ins().load(types::I8, MemFlags::new(), st_addr, 0);
    let r0 = builder.ins().load(types::I64, MemFlags::new(), recent_addr, 0);

    let tag = builder.ins().band_imm(closure_val, layout.heap_tag_mask as i64);
    let is_heap = builder.ins().icmp_imm(IntCC::Equal, tag, layout.heap_tag_value as i64);
    let ptr = builder.ins().band_imm(closure_val, !(layout.heap_tag_mask as i64));
    let non_null = builder.ins().icmp_imm(IntCC::NotEqual, ptr, 0);
    let is_st = builder.ins().icmp_imm(IntCC::NotEqual, st_flag, 0);
    let is_recent0 = builder.ins().icmp(IntCC::Equal, ptr, r0);
    let ok_handle = builder.ins().band(is_heap, non_null);
    let ok_live = builder.ins().band(is_st, is_recent0);
    let pre_ok = builder.ins().band(ok_handle, ok_live);
    builder.ins().brif(pre_ok, hdr_block, &[], slow_block, &[]);

    // Check `kind` before loading `capture_count` so a smaller non-closure
    // immortal (e.g. 16B RtCoreWideInt) cached in `st_recent[0]` never reads OOB.
    builder.switch_to_block(hdr_block);
    builder.seal_block(hdr_block);
    let actual_kind = builder.ins().load(types::I8, MemFlags::new(), ptr, layout.kind_offset);
    let kind_ok = builder.ins().icmp_imm(IntCC::Equal, actual_kind, layout.closure_kind as i64);
    builder.ins().brif(kind_ok, cnt_block, &[], slow_block, &[]);

    builder.switch_to_block(cnt_block);
    builder.seal_block(cnt_block);
    let cap_cnt = builder.ins().load(types::I64, MemFlags::new(), ptr, layout.count_offset);
    let bounds_ok = builder.ins().icmp(IntCC::SignedGreaterThan, cap_cnt, idx64);
    builder.ins().brif(bounds_ok, load_block, &[], slow_block, &[]);

    builder.switch_to_block(load_block);
    builder.seal_block(load_block);
    let byte_off = builder.ins().ishl_imm(idx64, 3);
    let cap_base = builder.ins().iadd(ptr, byte_off);
    let cap_val = builder.ins().load(types::I64, MemFlags::new(), cap_base, layout.captures_offset);
    builder.ins().jump(done_block, &[cap_val, ptr, cap_cnt]);

    builder.switch_to_block(slow_block);
    builder.seal_block(slow_block);
    let slow_val = emit_pinned_slow(builder, getter, cache, signature, offset, &adapted, true);
    let zero = builder.ins().iconst(types::I64, 0);
    builder.ins().jump(done_block, &[slow_val, zero, zero]);

    builder.switch_to_block(done_block);
    builder.seal_block(done_block);
    let params = builder.block_params(done_block);
    let result = params[0];
    fast.validated.set(Some(ValidatedClosure {
        block: done_block,
        closure_val,
        ptr: params[1],
        cap_cnt: params[2],
    }));
    result
}

impl ClosureCall {
    pub(super) fn emit(&self, builder: &mut FunctionBuilder, args: &[Value]) -> Value {
        match self {
            Self::Direct(func) => {
                let inst = adapted_call(builder, *func, args);
                builder.inst_results(inst)[0]
            }
            Self::Pinned {
                getter,
                cache,
                signature,
                offset,
                fast_get: Some(fast),
            } => emit_fast_get_capture(builder, *getter, *cache, *signature, *offset, fast, args),
            Self::Pinned {
                getter,
                cache,
                signature,
                offset,
                fast_get: None,
            } => {
                let adapted = adapt_call_args(builder, *signature, args);
                emit_pinned_slow(builder, *getter, *cache, *signature, *offset, &adapted, false)
            }
        }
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
        let sample_layout = PinnedClosureLayout {
            heap_tag_mask: 7,
            heap_tag_value: 1,
            kind_offset: 0,
            count_offset: 16,
            captures_offset: 24,
            closure_kind: 6,
        };
        for fast_layout in [None, Some(sample_layout)] {
            let (_, isa) = create_isa_and_flags(&BackendSettings::aot_for_target(Target::host())).unwrap();
            let obj = ObjectBuilder::new(isa, "seed_closure_abi", cranelift_module::default_libcall_names()).unwrap();
            let mut module = ObjectModule::new(obj);
            let mut funcs = HashMap::new();
            register(&mut module, &mut funcs, fast_layout.is_some()).unwrap();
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
                    fast_get,
                    ..
                } = op.bind_impl(&mut module, &mut builder, &funcs, legacy, fast_layout)
                else {
                    panic!("capsule member fell back to a direct call");
                };
                assert_eq!(actual, offset);
                assert_eq!(fast_get.is_some(), fast_layout.is_some() && op == ClosureOp::GetCapture);
                let sig = &builder.func.dfg.signatures[signature];
                assert_eq!(sig.params.iter().map(|p| p.value_type).collect::<Vec<_>>(), params);
                assert_eq!(sig.returns[0].value_type, result);
            }
        }
    }

    #[test]
    fn check_definitions_rejects_authored_fast_descriptor_override() {
        let (_, isa) = create_isa_and_flags(&BackendSettings::aot_for_target(Target::host())).unwrap();
        let obj = ObjectBuilder::new(isa, "seed_closure_abi_override", cranelift_module::default_libcall_names()).unwrap();
        let mut module = ObjectModule::new(obj);
        let mut funcs = HashMap::new();
        register(&mut module, &mut funcs, true).unwrap();
        for name in ["rt_seed_closure_st_recent_v1", "rt_seed_closure_layout_v1", "__libc_single_threaded"] {
            let defined = std::collections::HashSet::from([name.to_string()]);
            assert!(check_definitions(&funcs, &defined).is_err());
        }
    }

    #[test]
    fn fast_get_capture_executes_custom_layout_and_fails_closed() {
        use std::sync::atomic::{AtomicI64, AtomicU8, AtomicUsize, Ordering};
        use cranelift_jit::{JITBuilder, JITModule};

        #[repr(C)]
        struct CustomClosure {
            reserved: u32,
            kind: u8,
            pad: [u8; 3],
            capture_count: i64,
            func_ptr: i64,
            extra: i64,
            captures: [i64; 2],
        }
        #[repr(C)]
        struct MockAbiV1 {
            create: usize,
            create_text_borrow: usize,
            set_capture: usize,
            get_capture: extern "C" fn(i64, u32) -> i64,
        }

        static RECENT: [AtomicUsize; 4] = [
            AtomicUsize::new(0),
            AtomicUsize::new(0),
            AtomicUsize::new(0),
            AtomicUsize::new(0),
        ];
        static ST_FLAG: AtomicU8 = AtomicU8::new(1);
        static SLOW_CALLS: AtomicI64 = AtomicI64::new(0);

        extern "C" fn slow_get_capture(closure: i64, index: u32) -> i64 {
            SLOW_CALLS.fetch_add(1, Ordering::SeqCst);
            let ptr = (closure as usize) & !7usize;
            if (closure & 7) != 1 || ptr == 0 || ptr != RECENT[0].load(Ordering::SeqCst) {
                return 3; // nil
            }
            let c = unsafe { &*(ptr as *const CustomClosure) };
            if c.kind != 9 || c.capture_count < 0 || (index as i64) >= c.capture_count {
                return 3;
            }
            c.captures[index as usize]
        }
        static MOCK_ABI: MockAbiV1 = MockAbiV1 {
            create: 0,
            create_text_borrow: 0,
            set_capture: 0,
            get_capture: slow_get_capture,
        };
        extern "C" fn get_abi() -> i64 {
            &MOCK_ABI as *const MockAbiV1 as i64
        }

        let layout = PinnedClosureLayout {
            heap_tag_mask: 7,
            heap_tag_value: 1,
            kind_offset: 4,
            count_offset: 8,
            captures_offset: 32,
            closure_kind: 9,
        };
        // The JIT settings: cranelift-jit writes PLT entries (is_pic) on x86_64 only.
        let (_, isa) = create_isa_and_flags(&BackendSettings::jit()).unwrap();
        let mut jit_builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        jit_builder.symbol("rt_seed_closure_abi_v1", get_abi as *const () as *const u8);
        jit_builder.symbol(FAST_RECENT_SYM, RECENT.as_ptr() as *const u8);
        jit_builder.symbol(SINGLE_THREADED_SYM, &ST_FLAG as *const AtomicU8 as *const u8);
        let mut module = JITModule::new(jit_builder);
        let mut funcs = HashMap::new();
        register(&mut module, &mut funcs, true).unwrap();

        let get_sig = spec_for("rt_closure_get_capture")
            .unwrap()
            .build_signature(module.isa().default_call_conv());
        let legacy = module.declare_function("rt_closure_get_capture", Linkage::Import, &get_sig).unwrap();
        funcs.insert("rt_closure_get_capture", legacy);

        let mut fn_sig = module.make_signature();
        fn_sig.params.push(AbiParam::new(types::I64));
        fn_sig.returns.push(AbiParam::new(types::I64));
        let func_id = module.declare_function("read_two_captures", Linkage::Export, &fn_sig).unwrap();

        let mut ctx = module.make_context();
        ctx.func.signature = fn_sig;
        let mut fb_ctx = FunctionBuilderContext::new();
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            b.seal_block(entry);
            let closure_param = b.block_params(entry)[0];
            let call = ClosureOp::bind_get_capture(&mut module, &mut b, &funcs, legacy, Some(layout));
            let idx0 = b.ins().iconst(types::I32, 0);
            let idx1 = b.ins().iconst(types::I32, 1);
            let c0 = call.emit(&mut b, &[closure_param, idx0]);
            let c1 = call.emit(&mut b, &[closure_param, idx1]);
            let sum = b.ins().iadd(c0, c1);
            b.ins().return_(&[sum]);
            b.finalize();
        }
        module.define_function(func_id, &mut ctx).unwrap();
        module.clear_context(&mut ctx);
        module.finalize_definitions().unwrap();
        let code_ptr = module.get_finalized_function(func_id);
        let read_two: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(code_ptr) };

        let mut valid = CustomClosure {
            reserved: 0,
            kind: 9,
            pad: [0; 3],
            capture_count: 2,
            func_ptr: 0,
            extra: 0,
            captures: [40, 2],
        };
        let valid_tagged = (&valid as *const CustomClosure as i64) | 1;

        // 1. Valid MRU closure in single-threaded mode uses fast path (0 slow calls).
        ST_FLAG.store(1, Ordering::SeqCst);
        RECENT[0].store(&valid as *const CustomClosure as usize, Ordering::SeqCst);
        SLOW_CALLS.store(0, Ordering::SeqCst);
        assert_eq!(read_two(valid_tagged), 42);
        assert_eq!(SLOW_CALLS.load(Ordering::SeqCst), 0);

        // 2. Unregistered forged closure is NOT in RECENT[0] -> hits slow path and returns nil+nil=6.
        let forged = CustomClosure {
            reserved: 0,
            kind: 9,
            pad: [0; 3],
            capture_count: 2,
            func_ptr: 0,
            extra: 0,
            captures: [100, 200],
        };
        let forged_tagged = (&forged as *const CustomClosure as i64) | 1;
        assert_eq!(read_two(forged_tagged), 6);
        assert_eq!(SLOW_CALLS.load(Ordering::SeqCst), 2);

        // 3. Corrupted kind or negative capture_count even in RECENT[0] fails closed to slow path.
        valid.kind = 5;
        assert_eq!(read_two(valid_tagged), 6);
        assert_eq!(SLOW_CALLS.load(Ordering::SeqCst), 4);
        valid.kind = 9;
        valid.capture_count = -1;
        assert_eq!(read_two(valid_tagged), 6);
        assert_eq!(SLOW_CALLS.load(Ordering::SeqCst), 6);
        valid.capture_count = 2;

        // 4. Freed closure evicted from RECENT[0] fails closed to slow path.
        RECENT[0].store(0, Ordering::SeqCst);
        assert_eq!(read_two(valid_tagged), 6);
        assert_eq!(SLOW_CALLS.load(Ordering::SeqCst), 8);

        // 5. Multi-threaded mode (ST_FLAG=0) falls back to slow path even when RECENT[0] matches.
        RECENT[0].store(&valid as *const CustomClosure as usize, Ordering::SeqCst);
        ST_FLAG.store(0, Ordering::SeqCst);
        assert_eq!(read_two(valid_tagged), 42);
        assert_eq!(SLOW_CALLS.load(Ordering::SeqCst), 10);
    }

    #[test]
    fn fast_get_capture_checks_kind_before_loading_count_and_avoids_oob() {
        use cranelift_jit::{JITBuilder, JITModule};
        use std::sync::atomic::{AtomicI64, AtomicU8, AtomicUsize, Ordering};

        #[repr(C)]
        struct MockAbiV1 {
            create: usize,
            create_text_borrow: usize,
            set_capture: usize,
            get_capture: extern "C" fn(i64, u32) -> i64,
        }

        static RECENT: [AtomicUsize; 4] = [
            AtomicUsize::new(0),
            AtomicUsize::new(0),
            AtomicUsize::new(0),
            AtomicUsize::new(0),
        ];
        static ST_FLAG: AtomicU8 = AtomicU8::new(1);
        static SLOW_CALLS: AtomicI64 = AtomicI64::new(0);

        extern "C" fn slow_get_capture(closure: i64, _index: u32) -> i64 {
            SLOW_CALLS.fetch_add(1, Ordering::SeqCst);
            let ptr = (closure as usize) & !7usize;
            if (closure & 7) != 1 || ptr == 0 {
                return 3;
            }
            // Read only byte 0 (kind), matching rt_core_is_closure, never touching count_offset on non-closures.
            let kind = unsafe { *(ptr as *const u8) };
            if kind != 6 {
                return 3;
            }
            99
        }

        static MOCK_ABI: MockAbiV1 = MockAbiV1 {
            create: 0,
            create_text_borrow: 0,
            set_capture: 0,
            get_capture: slow_get_capture,
        };
        extern "C" fn get_abi() -> i64 {
            &MOCK_ABI as *const MockAbiV1 as i64
        }

        // Standard 8-byte aligned short non-closure layout: kind at +0, count at +8.
        let layout = PinnedClosureLayout {
            heap_tag_mask: 7,
            heap_tag_value: 1,
            kind_offset: 0,
            count_offset: 8,
            captures_offset: 24,
            closure_kind: 6,
        };
        // The JIT settings: cranelift-jit writes PLT entries (is_pic) on x86_64 only.
        let (_, isa) = create_isa_and_flags(&BackendSettings::jit()).unwrap();
        let mut jit_builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        jit_builder.symbol("rt_seed_closure_abi_v1", get_abi as *const () as *const u8);
        jit_builder.symbol(FAST_RECENT_SYM, RECENT.as_ptr() as *const u8);
        jit_builder.symbol(SINGLE_THREADED_SYM, &ST_FLAG as *const AtomicU8 as *const u8);
        let mut module = JITModule::new(jit_builder);
        let mut funcs = HashMap::new();
        register(&mut module, &mut funcs, true).unwrap();

        let get_sig = spec_for("rt_closure_get_capture")
            .unwrap()
            .build_signature(module.isa().default_call_conv());
        let legacy = module.declare_function("rt_closure_get_capture", Linkage::Import, &get_sig).unwrap();
        funcs.insert("rt_closure_get_capture", legacy);

        let mut fn_sig = module.make_signature();
        fn_sig.params.push(AbiParam::new(types::I64));
        fn_sig.returns.push(AbiParam::new(types::I64));
        let func_id = module.declare_function("read_one_capture", Linkage::Export, &fn_sig).unwrap();

        let mut ctx = module.make_context();
        ctx.func.signature = fn_sig;
        let mut fb_ctx = FunctionBuilderContext::new();
        {
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            b.seal_block(entry);
            let closure_param = b.block_params(entry)[0];
            let call = ClosureOp::bind_get_capture(&mut module, &mut b, &funcs, legacy, Some(layout));
            let idx0 = b.ins().iconst(types::I32, 0);
            let c0 = call.emit(&mut b, &[closure_param, idx0]);
            b.ins().return_(&[c0]);
            b.finalize();
        }

        // Verify CLIF IR loads `kind` (the last load.i8 before `load.i64 ...+8`) and
        // branches (`brif`) BEFORE loading `cap_cnt` (`load.i64 ...+8`), preventing OOB reads.
        let ir = ctx.func.display().to_string();
        let lines: Vec<&str> = ir.lines().collect();
        let cnt_line = lines
            .iter()
            .position(|l| l.contains("load.i64") && l.contains("+8"))
            .expect("expected load.i64 +8 for cap_cnt");
        let kind_line = lines[..cnt_line]
            .iter()
            .rposition(|l| l.contains("load.i8"))
            .expect("expected load.i8 for actual_kind before cap_cnt");
        assert!(
            lines[kind_line + 1..cnt_line]
                .iter()
                .any(|l| l.trim_start().starts_with("brif ")),
            "cap_cnt load must be guarded by kind check brif in IR:\n{ir}"
        );

        module.define_function(func_id, &mut ctx).unwrap();
        module.clear_context(&mut ctx);
        module.finalize_definitions().unwrap();
        let read_one: extern "C" fn(i64) -> i64 =
            unsafe { std::mem::transmute(module.get_finalized_function(func_id)) };

        // Page-boundary guard test: place a short non-closure object (`kind = 2`, 8 bytes) at
        // `page1_end - 8` so reading `count_offset = 8` crosses into a `PROT_NONE` guard page.
        #[cfg(unix)]
        unsafe {
            let page_size = libc::sysconf(libc::_SC_PAGESIZE) as usize;
            let mem = libc::mmap(
                std::ptr::null_mut(),
                page_size * 2,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            );
            assert_ne!(mem, libc::MAP_FAILED);
            assert_eq!(libc::mprotect(mem.cast::<u8>().add(page_size).cast(), page_size, libc::PROT_NONE), 0);
            let non_closure = mem.cast::<u8>().add(page_size - 8);
            *non_closure = 2; // non-closure kind (not 6); bytes +8.. are unmapped PROT_NONE!
            RECENT[0].store(non_closure as usize, Ordering::SeqCst);
            ST_FLAG.store(1, Ordering::SeqCst);
            SLOW_CALLS.store(0, Ordering::SeqCst);
            let tagged = (non_closure as i64) | 1;
            assert_eq!(read_one(tagged), 3);
            assert_eq!(SLOW_CALLS.load(Ordering::SeqCst), 1);
            RECENT[0].store(0, Ordering::SeqCst);
            libc::munmap(mem, page_size * 2);
        }
    }
}
