# simd_tag_llvm_metadata_spec

> Integration spec verifying end-to-end @simd tag lowering (source -> HIR -> MIR -> LLVM IR)

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# simd_tag_llvm_metadata_spec

Integration spec verifying end-to-end @simd tag lowering (source -> HIR -> MIR -> LLVM IR)

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/simd_tag_llvm_metadata_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

Integration spec verifying end-to-end @simd tag lowering (source -> HIR -> MIR -> LLVM IR)
with zero-overhead non-@simd emission and real LLVM opt/llc validation across RISC-V RVV
and x86-64 Linux/Windows targets.

## Scenarios

### LLVM @simd metadata and zero-overhead non-@simd emission

#### emits zero SIMD metadata or target-feature attributes for ordinary functions

- Emit LLVM IR for plain loop function on x86_64 and riscv64
   - Expected: def_x86 does not contain `target-features`
   - Expected: def_x86 does not contain `no-implicit-float`
   - Expected: ir_x86 does not contain `!llvm.loop`
   - Expected: ir_x86 does not contain `llvm.loop.vectorize`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Emit LLVM IR for plain loop function on x86_64 and riscv64")
val ir_x86 = emit_explicit_ir(
    PLAIN_LOOP_SRC,
    CodegenTarget.X86_64,
    "x86_64", "unknown", "linux", "gnu", true,
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
)
val def_x86 = define_line_for(ir_x86, "plain_sum")
expect(def_x86).to_contain("define")
expect(def_x86.contains("target-features")).to_equal(false)
expect(def_x86.contains("no-implicit-float")).to_equal(false)
expect(ir_x86.contains("!llvm.loop")).to_equal(false)
expect(ir_x86.contains("llvm.loop.vectorize")).to_equal(false)
```

</details>

<details>
<summary>Advanced: emits +v and scalable loop vectorize metadata on riscv64-linux-gnu and validates with opt + llc</summary>

#### emits +v and scalable loop vectorize metadata on riscv64-linux-gnu and validates with opt + llc

- Emit @simd(enable) and @simd(enable, prefer_scalable) IR for riscv64-linux-gnu
   - Expected: ir_enable does not contain `llvm.loop.vectorize.scalable.enable`
- Validate RISC-V IR with opt -passes=verify and llc -mtriple=riscv64-linux-gnu -mattr=+v


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Emit @simd(enable) and @simd(enable, prefer_scalable) IR for riscv64-linux-gnu")
val rv64_dl = "e-m:e-p:64:64-i64:64-i128:128-n32:64-S128"
val ir_enable = emit_explicit_ir(
    ENABLE_LOOP_SRC,
    CodegenTarget.Riscv64,
    "riscv64", "unknown", "linux", "gnu", true,
    rv64_dl
)
val def_enable = define_line_for(ir_enable, "simd_enable_sum")
expect(def_enable).to_contain("\"target-features\"=\"+v\"")
expect(ir_enable).to_contain("!llvm.loop")
expect(ir_enable).to_contain("!\"llvm.loop.vectorize.enable\", i1 true")
expect(ir_enable.contains("llvm.loop.vectorize.scalable.enable")).to_equal(false)

val ir_scalable = emit_explicit_ir(
    SCALABLE_LOOP_SRC,
    CodegenTarget.Riscv64,
    "riscv64", "unknown", "linux", "gnu", true,
    rv64_dl
)
val def_scalable = define_line_for(ir_scalable, "simd_scalable_sum")
expect(def_scalable).to_contain("\"target-features\"=\"+v\"")
expect(ir_scalable).to_contain("!llvm.loop")
expect(ir_scalable).to_contain("!\"llvm.loop.vectorize.enable\", i1 true")
expect(ir_scalable).to_contain("!\"llvm.loop.vectorize.scalable.enable\", i1 true")

step("Validate RISC-V IR with opt -passes=verify and llc -mtriple=riscv64-linux-gnu -mattr=+v")
val rv_llc = find_riscv_llc()
verify_with_opt_and_llc(ir_enable, rv_llc, "riscv64-linux-gnu", "+v")
verify_with_opt_and_llc(ir_scalable, rv_llc, "riscv64-linux-gnu", "+v")
```

</details>


</details>

<details>
<summary>Advanced: emits +avx2 and loop vectorize metadata on x86_64 Linux and Windows MSVC and validates with opt + llc</summary>

#### emits +avx2 and loop vectorize metadata on x86_64 Linux and Windows MSVC and validates with opt + llc

- Emit @simd(enable) and @simd(enable, prefer_scalable) IR for x86_64-unknown-linux-gnu
- Emit @simd(enable) and @simd(enable, prefer_scalable) IR for x86_64-pc-windows-msvc
- Validate x86_64 Linux and Windows MSVC IRs with opt -passes=verify and llc -mattr=+avx2


<details>
<summary>Executable SSpec</summary>

Runnable source: 45 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Emit @simd(enable) and @simd(enable, prefer_scalable) IR for x86_64-unknown-linux-gnu")
val linux_dl = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
val ir_linux_enable = emit_explicit_ir(
    ENABLE_LOOP_SRC,
    CodegenTarget.X86_64,
    "x86_64", "unknown", "linux", "gnu", true,
    linux_dl
)
expect(define_line_for(ir_linux_enable, "simd_enable_sum")).to_contain("\"target-features\"=\"+avx2\"")
expect(ir_linux_enable).to_contain("!\"llvm.loop.vectorize.enable\", i1 true")

val ir_linux_scalable = emit_explicit_ir(
    SCALABLE_LOOP_SRC,
    CodegenTarget.X86_64,
    "x86_64", "unknown", "linux", "gnu", true,
    linux_dl
)
expect(define_line_for(ir_linux_scalable, "simd_scalable_sum")).to_contain("\"target-features\"=\"+avx2\"")
expect(ir_linux_scalable).to_contain("!\"llvm.loop.vectorize.scalable.enable\", i1 true")

step("Emit @simd(enable) and @simd(enable, prefer_scalable) IR for x86_64-pc-windows-msvc")
val win_dl = "e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
val ir_win_enable = emit_explicit_ir(
    ENABLE_LOOP_SRC,
    CodegenTarget.X86_64,
    "x86_64", "pc", "windows", "msvc", true,
    win_dl
)
expect(define_line_for(ir_win_enable, "simd_enable_sum")).to_contain("\"target-features\"=\"+avx2\"")
expect(ir_win_enable).to_contain("!\"llvm.loop.vectorize.enable\", i1 true")

val ir_win_scalable = emit_explicit_ir(
    SCALABLE_LOOP_SRC,
    CodegenTarget.X86_64,
    "x86_64", "pc", "windows", "msvc", true,
    win_dl
)
expect(define_line_for(ir_win_scalable, "simd_scalable_sum")).to_contain("\"target-features\"=\"+avx2\"")
expect(ir_win_scalable).to_contain("!\"llvm.loop.vectorize.scalable.enable\", i1 true")

step("Validate x86_64 Linux and Windows MSVC IRs with opt -passes=verify and llc -mattr=+avx2")
verify_with_opt_and_llc(ir_linux_enable, LLC_BIN, "x86_64-unknown-linux-gnu", "+avx2")
verify_with_opt_and_llc(ir_linux_scalable, LLC_BIN, "x86_64-unknown-linux-gnu", "+avx2")
verify_with_opt_and_llc(ir_win_enable, LLC_BIN, "x86_64-pc-windows-msvc", "+avx2")
verify_with_opt_and_llc(ir_win_scalable, LLC_BIN, "x86_64-pc-windows-msvc", "+avx2")
```

</details>


</details>

#### emits no-implicit-float and vectorize.enable=false for @simd(disable) and validates with opt + llc

- Emit @simd(disable) IR and verify disabled metadata
   - Expected: def_disable does not contain `+avx2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Emit @simd(disable) IR and verify disabled metadata")
val ir_disable = emit_explicit_ir(
    DISABLE_LOOP_SRC,
    CodegenTarget.X86_64,
    "x86_64", "unknown", "linux", "gnu", true,
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
)
val def_disable = define_line_for(ir_disable, "simd_disable_sum")
expect(def_disable).to_contain("\"no-implicit-float\"")
expect(def_disable.contains("+avx2")).to_equal(false)
expect(ir_disable).to_contain("!llvm.loop")
expect(ir_disable).to_contain("!\"llvm.loop.vectorize.enable\", i1 false")
verify_with_opt_and_llc(ir_disable, LLC_BIN, "x86_64-unknown-linux-gnu", "+avx2")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
