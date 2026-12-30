# Cranelift native: f32 argument through a trait-typed call is wrong

**Status:** CLOSED (2026-12-22; verified on linux_x86_64, see the last section)

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-09). P2, open.

```simple
trait Shape:
    fn area(s: f32) -> f32
struct Sqr:
    w: f32
impl Shape for Sqr:
    fn area(s: f32) -> f32:
        self.w * self.w * s
fn use_shape(s: Shape, k: f32) -> f32:
    s.area(k)
fn main():
    val g: f32 = 1.25
    val sq = Sqr(w: 1.5)
    print "{sq.area(2.0)} {use_shape(sq, g)}"
```

`use_shape(sq, g)` is `2.8125` on the interpreter, JIT and LLVM native, and
`1.25` on Cranelift native (the argument `k` comes back unmultiplied, i.e.
the dynamic-dispatch path loses the receiver's field or the f32 argument).
Measured 2026-12-09 on the `work/llvm-pow-f32-20261209` seed (interpreter,
JIT, LLVM `4.5 2.8125`; Cranelift native `4.5 1.25`): the direct call
`sq.area(2.0)` is right, only the trait-dispatched call is wrong. Not
investigated.

## Root cause and fix (2026-12-11, `kimi-win-rel100-sub1-716bd966`)

Reproduced on Windows x86-64 (`x86_64-pc-windows-gnu`): Cranelift JIT printed
`4.5 0.0`. `build_mir_signature` (`codegen/shared.rs`) declares every user
function with the uniform `I64` ABI (`(I64 self, I64 s) -> I64`, promoting
`f32` to `f64` and bitcasting to `I64` on return). `compile_method_call_virtual`
(`codegen/instr/closures_structs.rs`) instead built its indirect-call
signature from `type_id_to_cranelift` (`(I64 self, F32 s) -> F32`), so the
callee read a GP register that never received the argument and the caller read
an XMM register the callee never wrote. The indirect signature now uses
uniform `I64` params/return; `indirect_call_with_result` adapts float args
into `I64` and `body.rs` decodes the `I64` result back to `return_type`.
Regression tests: `compiler/tests/trait_f32_dispatch_jit.rs` and
`test/01_unit/compiler/95.interp/interpreter/float_backend_parity_spec.spl`.

## 2026-12-18 Windows Verification (Lane 4, `Simple v1.0.0-rc.1`)

- **Host / Binary:** `windows_x86_64`, `source_sha=9767541118618aa891bf2b684ce41f355148a056`, `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run --mode=jit` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE` unset)
- **Measured results:**
  - `test/01_unit/compiler/95.interp/interpreter/jit_trait_f32_arg_spec.spl --mode=jit`: PASS (`2/2 ... ok`, `rc=0`, `130.79s`)
  - `test/01_unit/compiler/95.interp/interpreter/jit_trait_f32_arg_family_spec.spl --mode=jit`: PASS (`5/5 ... ok`, `rc=0`, `131.67s`)
- **Disposition:** Kept `verification_pending`. Sibling `--mode=jit` execution (`jit_captured_f64_lambda_to_int_spec.spl`) confirms `simple.exe run --mode=jit` runs in the interpreter rather than Cranelift JIT, and the Cranelift native criterion remains unverified.

## 2026-12-22 Linux aarch64 Verification (Wave R1, `source_sha=50bc884df905bd30378e4cabef5ab31179ab9080`)

- **Host / Binary:** `linux_aarch64`, frozen Rust seed `<tip-seed>` (SHA-256 `b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`)
- **Strict Cranelift JIT** (`SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_JIT_STRICT_ALL=1 <tip-seed> run`):
  - `test/01_unit/compiler/95.interp/interpreter/jit_trait_f32_arg_spec.spl`: **2/2 PASS** (`rc=0`, `executed on cranelift-jit: 2 passed, 0 failed, 0 skipped`)
  - `test/01_unit/compiler/95.interp/interpreter/jit_trait_f32_arg_family_spec.spl`: **5/5 PASS** (`rc=0`, `executed on cranelift-jit: 5 passed, 0 failed, 0 skipped`)
- **Runner `--mode=interpreter`** (auto-routes `# @jit_spec_entry` to `cranelift-jit`): **2/2 PASS**, **5/5 PASS** (`rc=0`)
- **True interpreter** (`SIMPLE_EXECUTION_MODE=interpreter SIMPLE_JIT_SPEC_ENTRY=0 <tip-seed> run`): **2/2 PASS**, **5/5 PASS** (`rc=0`)
- **Disposition:** Kept `verification_pending`. Cranelift JIT criterion verified; Cranelift native AOT (`native_cranelift` / `native_aot`) remains unverified on this wave.

## 2026-12-22 verification (linux_x86_64)

Closed. 4.5 2.8125; jit_trait_f32_arg_spec.spl 2/2 and jit_trait_f32_arg_family_spec.spl 5/5 PASS executed on cranelift-jit. Cranelift AOT (SIMPLE_NATIVE_BUILD_RUST=1 seed native-build --backend cranelift; object has the per-function .text.subsection layout the LLVM build of the same source lacks): 4.5 2.8125 (the defect printed 1.25).

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
