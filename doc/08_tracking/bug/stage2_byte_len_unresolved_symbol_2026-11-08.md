# Stage2 native-build: unresolved symbol 'byte_len'

READY FOR OPUS REVIEW. Severity P1.
Status: closed (verified on linux_aarch64 at 8aa7e4e5a4292cb0ba1258b11ebd61709bdfd7ee; admitted Stage-2 relink 9320c88e + native ARM64 checks pass)

Repro (Windows, seed = release/1.0.0 c4a6c6ac91f + #7857):
  seed.exe native-build --target x86_64-pc-windows-gnu --backend llvm --runtime-bundle core-c-bootstrap --source src/compiler --source src/app --source src/lib --entry-closure --entry src/app/cli/bootstrap_main.spl -o out.exe
Observed: link retry logs 'Unresolved symbol preview: byte_len' (a bare str method name emitted as a call target); stage2 #4 earlier failed on 80 files with 'cannot resolve str.byte_len' when the seed lacked b7402b5e486 dispatch.
Expected: str.byte_len dispatches to the string runtime; no free symbol byte_len.
Workaround: WA-s2n8/9 stub generation hides it (stub aborts if called). Evidence: C:/dev/p3new/stage2new/build4.log.err.
Needed: find the call site lowering str.byte_len to a bare symbol; add repro spec + similar-method tests.

## 2026-11-09 root cause and fix (fix-implemented-verification-pending)

Root cause is in the Rust seed's LLVM backend, not in the Simple compiler
(stage2 is built BY the seed with `--backend llvm`). The seed's MIR emits a
BARE `byte_len` (`MethodCallStatic { func_name: "byte_len" }` / `Call {
target: "byte_len" }`) for `.byte_len()` on a receiver whose static type it
did not pin. Two LLVM gates only recognised the owner-qualified spelling:

- `codegen/llvm/functions.rs`: `text_byte_len = resolved_text_runtime_method(func_name) == Some("rt_string_len")`
  requires an `owner.method` form, so the `"byte_len" if text_byte_len` table arm never fired for the bare leaf.
- `codegen/llvm/functions/calls.rs`: the `bare_rt_redirect` table had no `byte_len` arm.

Before #7873 the bare leaf on an erased receiver was suffix-matched to any
same-leaf user method; #7873 correctly fails that closed, so the call now falls
through to an undefined `byte_len` extern. Cranelift (`codegen/instr/calls.rs`)
already maps the bare leaf to `rt_string_len`; LLVM did not match it. No user
`fn byte_len` exists anywhere under `src/`, so the leaf is unambiguous.

Fix: both LLVM routes map a bare `byte_len` to `rt_string_len` (one-arg byte
ABI) under the existing guards: no arguments; receiver STRING/ANY/UNKNOWN; a
proven non-text receiver is a semantic error.

Repro/prevention: `bare_byte_len_dispatches_to_text_byte_abi_for_text_and_erased_receivers`
(`codegen/llvm/functions.rs`). Red: probe IR contained `declare i64 @byte_len(i64)`.
Green: `call i64 @rt_string_len(i64 ...)`. Native verification = stage2 relink
with a seed rebuilt from the fix.

## Verification Update (2026-12-07, Batch A1-V4, Linux ARM64)

- `cargo test -p simple-compiler --lib --features llvm bare_byte_len_dispatches_to_text_byte_abi`: `1 passed; 0 failed`
- Dec-5 seed specs (`--mode=interpreter`): `text_byte_len_jit_boxing_spec.spl` (`3/3`), `mcp_entry_byte_len_shapes_spec.spl` (`1/1`)
- Stage-3 LLVM `native-build` combined probe (`p_combined.spl` with typed `text` `.byte_len()`): `BUILD_RC=0`, `PASS combined_a1_v4` (`RUN_RC=0`)
- Remaining (`wait-verify`): full Stage-2 relink (`bootstrap_main.spl`) with rebuilt seed.

## Verification Update (2026-12-09 ARM64 Linux `bugs-6` @ `ad8a6ed4c56`)

- Specs (`bin/local/simple --mode=interpreter`):
  - `test/01_unit/compiler/50.mir/byte_at_untyped_call_to_i64_spec.spl` (240s timeout): **11 total, 11 passed, 0 failed**.
  - `test/01_unit/compiler/50.mir/mcp_entry_byte_len_shapes_spec.spl`: **1 total, 1 passed, 0 failed** (`EXIT=0`).
  - `test/01_unit/lib/text/text_byte_len_jit_boxing_spec.spl` with `SIMPLE_BIN=/home/yoon/dev/simple/bin/local/simple`: **3 total, 3 passed, 0 failed** (fails 1/3 if `SIMPLE_BIN` is unset in a worktree lacking `bin/simple`, or against `simple-runtime` which has no `run` command).
- Stage-3 ARM64 Linux LLVM `native-build` (`bin/simple` `f900ca27a82`) `"héllo→l".byte_len()` probe: `LLVM_BUILD_RC=0`, `bl=10`, `LLVM_RUN_RC=0`.
- `cargo test --features llvm` skipped (`llvm-config` not installed on this host). Remains `fix-implemented-verification-pending` pending full Stage-2 relink (`bootstrap_main.spl`).

## Verification Update (2026-12-17, Carbon Wave P1-A, Linux ARM64)

- Checked at `8aa7e4e5a4292cb0ba1258b11ebd61709bdfd7ee` against admitted Stage-2 ARM64 relink `/dev/shm/plan15-p3p4/producers/stage2-admitted-9320c88e/simple` (sha256 `9320c88e3cd669a122f60fbd997181413d225cc8eec8faaf191cf55b0a6729ce`):
  - `nm -u`: zero undefined `byte_len` symbols (`ZERO_UNDEF_BYTE_LEN`); `rt_string_len` & `module_has_user_byte_len` defined.
  - Stage-2 ARM64 `native-build` + run PASS: `test/fixtures/compiler/native_text_byte_len_owner.spl` (`TEXT_BYTE_LEN_BYTES_AND_OWNER_OK`, `RC=0`, sha256 `cd6bfe358703fea35340c6ad3dc5ec9c82cfb187547d9b9eee3c54eb5c51ea49`), `test/01_unit/lib/text/fixtures/byte_len_jit_main.spl` (`bl_ascii=5`, `bl_utf8=10`, `RC=0`, sha256 `416a73818e9299dd402e4cd482855c44fd73f44e9faf88d79412c5d3b8ac5224`), `test/fixtures/native/text_byte_len_dispatch/main.spl` (`PASS text byte length and codepoint count checks=4`, `RC=0`, sha256 `da3612b870eb6e0e24dc7410abf6a230df2796cd3551db12dce53400f097190f`).
  - Fail-closed negative `native-build` rejections: `test/fixtures/compiler/native_text_byte_len_erased_negative.spl` (`RC=1`, `MIR lowering error: byte_len receiver is not text`) and `test/fixtures/seed_byte_len_scope/main.spl` (`RC=1`, `byte_len receiver is not text` / `char_count receiver is not text`).
  - Seed interpreter specs (`bin/local/simple test --no-session-daemon`, 6/6 = 16/16 PASS): `mcp_entry_byte_len_shapes_spec.spl` (1/1), `inventory_split_line_byte_len_spec.spl` (2/2), `nested_str_call_byte_len_spec.spl` (3/3), `text_byte_len_compiler_sources_lowering_spec.spl` (3/3), `text_byte_len_out_of_scope_free_fn_spec.spl` (4/4 w/ `SIMPLE_BIN`), `text_byte_len_jit_boxing_spec.spl` (3/3 w/ `SIMPLE_BIN`).
  - Closed on reviewed `common` `one_eligible` ARM64 lane (`allowed_common_global`).
