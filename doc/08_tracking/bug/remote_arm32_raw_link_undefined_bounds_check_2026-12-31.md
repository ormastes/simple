# Remote ARM32 compile: `__simple_intrinsic_bounds_check` is undefined at link

```simple
use compiler.backend.native.remote_arm32_compile.{compile_remote_arm32_binary}

fn main():
    val r = compile_remote_arm32_binary("fn main() -> i64:\n    0\n", 0x20000000)
    if r.is_err():
        print "err: {r.unwrap_err()}"
    else:
        print "ok: {r.unwrap().len()} bytes"
```

Prints `err: ELF32 raw link: undefined symbol '__simple_intrinsic_bounds_check'`.
On the seed, `layout_key_bare_name` must first be made `pub` (see the shard).

## Resolution (Wave 5F-50, 2026-12-30, `closed`)

- Removed unconditional emission of `declare i64 __simple_intrinsic_bounds_check`, `simple.bounds.guard`, and `simple.index.guard` from `emit_runtime_declarations` in `src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl`.
- Tracked actual `bounds_check` / `index_check` intrinsic usage in `src/compiler/70.backend/backend/_MirToLlvm/aggregate_intrinsics.spl` and emitted the needed guard helper(s) and `__simple_intrinsic_bounds_check` declaration on demand in `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl` and `bootstrap_emit_llvm_trailer` in `src/compiler/80.driver/driver_bootstrap.spl`.
- Inlined the `::` bare-name split at line 646 of `src/compiler/50.mir/_MirLowering/generic_struct_spec_v1.spl` so the Rust seed loads `compiler.mir` cleanly without relaxing visibility or bumping Carbon pack versions.
- Verified end-to-end on `linux-x86_64` via Rust seed (sha256 `ae8696bc5409fa5d730551253f71f4cc4b757cd7944bc2d85022a0ef9e700320`):
  - Live `compile_remote_arm32_binary("fn main() -> i64:\n    0\n", 0x20000000)`: `ok: 16 bytes`
  - `test/01_unit/compiler/70.backend/llvm_preamble_unused_bounds_check_spec.spl`: 6/6 PASS (including `bootstrap_emit_real_llvm_module_object` with and without bounds/index guards)
  - `test/01_unit/compiler/backend/remote_arm32_compile_spec.spl`: 2/2 PASS
  - `test/01_unit/compiler/70.backend/runtime_provider_declarations_spec.spl`: 6/6 PASS
  - `test/01_unit/compiler/70.backend/runtime_provider_prelude_spec.spl`: 2/2 PASS
