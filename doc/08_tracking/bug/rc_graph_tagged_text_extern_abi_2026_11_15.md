# RC graph extern calls unbox tagged text before the runtime owner

Canonical ID: `rc_graph_tagged_text_extern_abi_2026_11_15`.
Status: CLOSED (P1) — 2026-12-19 ARM64: verified on `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c` (`SEED_TIP` interpreter specs + `STAGE2_TIP` native LLVM `objdump -d` and focused RC count/share/retain/release probe). Previously MIR lowering (`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`) preserved `text` operands unchanged on `Any`/`TypeParam` slots for identity-tagged-text `Foreign` externs (`rt_rc_*`, `rt_string_free`, `rt_heap_ref_wellformed`) instead of boxing through `box_runtime_generic_argument_v1`, and `MirToLlvm` (`asm_constraints_helpers.spl` / `core_codegen.spl`) emitted `declare ptr @rt_interp_cstr(i64) nounwind willreturn` on demand via `unknown_func_decls`.

## Source and object evidence

The C runtime ABI in `src/runtime/runtime.h` declares `rt_rc_share`,
`rt_rc_retain`, and `rt_rc_release` as `int8_t(int64_t value)`, and
`rt_rc_count` as `int64_t(int64_t value)`. The Rust runtime SFFI table uses an
`I64` parameter for all four. They consume the tagged one-word RuntimeValue
handle.

The compiler's text extern table did not list these symbols in
`tagged_text_value_arg_indices`. In the actual P2 compiler object inspected
before this repair, calls through this boundary emitted `rt_interp_cstr`,
`rt_strlen`, and `rt_string_new` before the RC call. The C owner consequently
received a newly boxed string value rather than the original handle. The object
inspection did not print an `rt_rc_count` result, so it does not establish the
observed root count or a runtime failure by itself.

The call lowerer also selected tagged-text rows based on a link-name string
without requiring a registry-proven Foreign declaration. The existing callable
registry records Source vs Foreign from actual HIR declarations; this change
uses that origin for the tagged passthrough only. Unknown names and same-name
Source declarations do not gain the runtime ABI.

## Repair and qualification boundary

The compiler registry now classifies exactly the four RC symbols at argument
index zero. The authored focused regression is intended to run production HIR,
MIR and LLVM lowering for text extern, same-name Source and non-text generic
`i64` cases. If run successfully, it checks emitted call shape; it does not
replace changed-producer runtime qualification.

Required next qualification: compile the changed compiler/runtime bundle from
tracked source, inspect the actual emitted object to confirm the RC call receives
the original tagged value without an intervening C-string bridge, then execute
a focused RC share/count/release probe against that changed producer. The old
admitted P2 executable remains baseline evidence and is not fixed by this source
change. Keep the separate kernel-image memo ownership change as an independent
dependency; do not rebox the memo or probe to avoid this ABI repair.

## 2026-12-19 Qualification Update (`p1-vp-mir-core`, Linux ARM64)

- **Binaries (`source_sha=c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`, post-`b8f210d6a75`):**
  - `SEED_TIP` (`sha256=59dced1d2b11f6fdb920ec5a9757dd0d3bbc44fc4c063c05c7fcf19a331a7c3b`)
  - `STAGE2_TIP` (`sha256=7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`)
- **Interpreter specs (`--mode=interpreter`):**
  - `test/01_unit/compiler/mir/rc_graph_tagged_text_extern_abi_spec.spl`: `4/4` PASS (updated line 4 to `use compiler.backend.mir_to_llvm.{MirToLlvm}` to avoid `BlockId` ambiguity with `mir_test_builder_full`).
  - `test/01_unit/compiler/mir/rc_graph_tagged_text_extern_abi_prevention_spec.spl`: `2/2` PASS.
  - `test/01_unit/compiler/mir/tagged_text_extern_raw_operand_spec.spl`: `4/4` PASS.
  - `test/01_unit/compiler/mir/generic_text_arg_identity_spec.spl`: `3/3` PASS.
- **Native LLVM probe (`STAGE2_TIP native-build --backend llvm`):**
  - Compiled and ran `probe_rc(s: text)` invoking `rt_rc_count`, `rt_rc_share`, `rt_rc_retain`, and `rt_rc_release`.
  - Runtime output: `c0=-1 sh=true c1=1 rt=true c2=2 rel=true c3=1` (`sum=3`, exit 0).
  - `objdump -d` disassembly of `probe_rc` confirmed `x0` tagged `text` handle passes directly into `bl <rt_rc_count>`, `bl <rt_rc_share>`, `bl <rt_rc_retain>`, and `bl <rt_rc_release>` with zero `rt_interp_cstr` / `rt_strlen` / `rt_string_new` reboxing.
- **Disposition:** Closed (`closed`).
