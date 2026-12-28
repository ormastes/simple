# Compiler and runtime findings from the Simple Office desktop (2026-12-28)

**Status:** open. Measured on the Rust seed at `48e665c380`, macOS arm64, except
where noted. Simple Office no longer depends on any of these.

1. **`d = d.remove(k)` empties the dict in JIT code.** The interpreter keeps the
   other entries. In place, `d.remove(k)` is right in both. In Sheets, clearing
   one cell erased the whole sheet. Reproducer: a class with a
   `Dict<text, Cell>` field and `me.cells = me.cells.remove(key)`. Same root as
   `dict_remove_return_value_differs_native_vs_interpreter_2026-09-13.md`.
2. **`return Some(x)` is accepted in a function declared to return `T`**, and the
   caller then reads a wrong value. RAND, TODAY and RANDBETWEEN failed this way.
   It should be a compile error.
3. **The seed rewrites its host CPU config file on many calls.**
   `rt_utf8_validate` -> `active_simd_tier` -> `host_cpu_config` ->
   `write_config`. It took 19% of main-thread samples while typing in Word.
   `SIMPLE_SIMD_TIER=neon` avoids it. Why the cached value is not reused was not
   checked.
4. **Cranelift `native-build` with the self-hosted Stage 2 compiler failed after
   52 minutes** on 11 modules: a verifier error (f64/f32) in
   `dom_color.parse_hsl_func_checked`, and "imported non-public module static
   requires visibility-preserving accessor support" in `dom_identity_index` and
   web layout modules. `backend_cuda` and `backend_webgpu` failed as well.
5. **Build workers run as `simple run src/app/cli/native_build_worker.spl`**, so
   `pkill -f "simple run src/"` kills them. Stop test windows by PID.

The LLVM build of the office app reached 707 of 756 modules in about 95 minutes,
with a reported peak of 18.9 GB, and was then stopped by finding 5. It had not
reported a compile error, but it has not been completed.
