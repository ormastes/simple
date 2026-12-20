# Seed JIT leaves aliased-import calls unresolved and interprets the whole module (2026-12-15)

**Status:** CLOSED (P2; fixed and verified on deployed canonical seed `380c1296513` — `jit_aliased_import_reachability_spec` 4/4, `jit_module_namespace_import_spec` 11/11). Layer: Rust seed JIT (`simple run`, cranelift-jit).

## Symptom

`src/lib/gc_async_mut/gpu/engine2d/backend_intel_kernels.spl` imports 11
`sffi_intel` functions under aliases
(`intel_engine2d_set_args_clear as intel_engine2d_host_set_args_clear`, ...).
Any program whose import graph reaches it (every GUI content frame, e.g.
`gui_session_content_frame_selected`) logs, under `simple run`:

```
[jit-fallback] unresolved external symbol 'intel_engine2d_host_set_args_clear' (cross-module Simple function; per-module JIT does not link imported Simple functions): whole module dropped to the interpreter
```

x11, then `JIT compilation failed, falling back to interpreter`. The JIT
looks the call up by the alias, not by the target symbol.

## Measured (seed `54d7f96f51a6733b`, aarch64, 152x84 GUI content probe)

- committed tree: interpreted, ~1.1 s/frame, 50 frames 1:46 wall;
- aliases replaced by the plain names (local experiment, not committed): runs
  on cranelift-jit, 10 frames 0:27 wall including compile.

It also makes `@jit_spec_entry` specs over GUI content unrunnable
(`test/05_perf/gui/gui_content_oneshot_cpu_frame_rss_spec.spl` stays
in-development until this is fixed).

## Fix direction

Resolve an aliased import to the target function's symbol in the seed JIT. A
library rename would only hide it for this one file. Related:
`jit_silent_interpreter_fallback_on_unresolved_extern_2026-11-03.md`, and the
closed `aliased_use_import_does_not_bind_in_transitive_module_2026-08-10.md`
(codegen alias map, fixed 2026-08-10 for the codegen lane). The case here differs:
seed JIT lane, and the alias target (`sffi_intel.spl:72`) is a non-`pub` `fn`;
which of the two the JIT trips on was not isolated.
