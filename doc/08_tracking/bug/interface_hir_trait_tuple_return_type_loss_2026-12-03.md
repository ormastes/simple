# Interface-Only HIR Trait Tuple Return Type Loss (`SIMPLE_MIR_SHARD_INTERFACE_HIR=1`)

- **Date:** 2026-12-03
- **Symptom:** Sharded `native-build` (`SIMPLE_MIR_SHARD_INTERFACE_HIR=1`) of `examples/06_io/ui/metal_gui_web_showcase.spl` failed MIR lowering in `lib.gc_async_mut.gpu.browser_engine.script.simple_script_ast_eval`:
  ```text
  [mir-lower] WARNING: unresolved method call 'unwrap' is a FATAL lowering error ... receiver_has_type=false receiver_type_kind=-1
  [ERROR] [mir-module-failure] module=lib.gc_async_mut.gpu.browser_engine.script.simple_script_ast_eval ... first=unresolved method call: unwrap route=runtime-fallback key=::unwrap owner= struct_method_syms=no record_instance_method=n/a lookup_method_in_type=no
  ```
- **Reproduction:** Compile `examples/06_io/ui/metal_gui_web_showcase.spl` with `SIMPLE_MIR_SHARDING=1` and `SIMPLE_MIR_SHARD_INTERFACE_HIR=1` (`phase3-a/simple`), whereas single-file compilation or `SIMPLE_MIR_SHARD_INTERFACE_HIR=0` succeeds.
- **Root Cause:** In `src/lib/gc_async_mut/gpu/browser_engine/script/simple_script_ast_eval.spl:810-811`, `val mres = host.ss_eval_dom_method(...)` invoked a trait method on `SimpleScriptAstHost` returning `(SimpleScriptVal, SimpleScriptVal?)`. When non-claiming HIR dependency modules were projected to interface-only skeletons, type inference on the unannotated tuple local `mres` lost its second element `Option<SimpleScriptVal>` type (`receiver_has_type=false` on `mres.1.unwrap()`).
- **Workaround / Local Repair:** Annotate `val mres: (SimpleScriptVal, SimpleScriptVal?)` and `val mwrite: SimpleScriptVal? = mres.1` at the call site in `simple_script_ast_eval.spl:810-812`.
- **Remaining Compiler Follow-Up:** Preserve trait method signature return tuple types across interface-only HIR projection in `compiler.driver.driver_mir_shard_hir_residency_v1` / MIR type recovery so unannotated `val x = trait_obj.method(...)` tuple destructuring never degrades under `SIMPLE_MIR_SHARD_INTERFACE_HIR=1`.
