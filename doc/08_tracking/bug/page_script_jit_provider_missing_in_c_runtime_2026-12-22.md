# page_script_jit_provider_missing_in_c_runtime_2026-12-22

**Status:** OPEN (P2)

Programs with page JavaScript cannot link natively: rt_jit_* have no C runtime implementation.

The page script engine asks for a compiled version of a function after six calls (jit_threshold in src/lib/nogc_sync_mut/js/engine/js_jir_lower.spl). That goes through 14 rt_jit_* functions, and the C runtime that pure Simple native builds link defines none of them. Every program that contains the page script engine therefore fails to link.

Code: `src/lib/nogc_sync_mut/jit/sandboxed_jit.spl:72`.

## Evidence

Measured on x86_64-pc-windows-gnu with rc.71: a program that references the functions fails with `ld.lld: error: undefined symbol: rt_jit_sandbox_create` and the other 13.

## Fix

The caller already handles a sandbox that cannot be created: SandboxedJitModule.compile_jir returns an error for handle 0, and WebSharedJitCoordinator then keeps the function in the interpreter. So a provider that reports "no sandbox" is enough for correct, slower scripts; a real one is needed for speed.

Shard: `db/page_script_jit_provider_missing_in_c_runtime_2026-12-22.sdn`.
