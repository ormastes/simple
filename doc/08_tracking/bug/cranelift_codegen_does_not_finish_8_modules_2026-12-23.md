# Cranelift codegen of small programs hits a 6 GB cap or a 1200 s limit: probable duplicate (2026-12-23)

**Status:** CLOSED (fixed, 2026-12-25): same fault as `stage2_cranelift_codegen_copies_function_per_call_2026-12-22`, repaired by `1c0564916ab`; proof in `doc/08_tracking/evidence/vpclean_r2c6_2026-12-25.md`
**Host:** linux aarch64. **Compiler:** Stage 2 `12300caf1aed`, source `eefba6a212f`.

```
SIMPLE_LIB=src simple compile test/fixtures/repro/vpclean_l4/cranelift_codegen_memory.spl --format=native --backend=cranelift -o out
...
[build] phase=native_compile state=running unit_kind=modules done=0 total=8 ... elapsed_ms=226931
[NATIVE] codegen: 8 uncached module(s), concurrency=1 (serial lane in this process: backend session owns codegen)
```

| Program | Limit | Result |
|---|---|---|
| the fixture above (imports `env_get_opt` from `std.io_runtime`) | `MemoryMax=6G` | killed in codegen, rc 143 |
| a program with `driver_build/parallel.spl` | 1200 s | rc 124, still in codegen after about 970 s |

The RSS of the second run was read with `ps`: 37.7 GB at 19 minutes. The log of the run does not hold that number.
Not known: which module it is, and whether codegen ends with more memory or time.

`stage2_cranelift_codegen_scope_default_off_2026-11-07` is another fault: about 12 MiB kept per module. Its fix is in this source.

Done when the fixture builds and prints `lex ok` with a peak in the range of other small programs.
