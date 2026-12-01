# JIR v1 Seed Entry Feature Expert

## Role

JIR v1 is the versioned IR container through which a language provider (WASM,
JS, later page Simple) reaches the seed JIT without generating Simple source.
Lane L10, TODO 663-665. Design:
`doc/05_design/compiler/jit/shared_hotspot_execution_service.md` section 8.

## Read first

- Producer (pure Simple): `src/lib/common/exec_contract/jir_v1.spl` - model,
  `jir_encode`, `jir_validate`, the wire layout in its header comment.
- Seed: `src/compiler_rust/compiler/src/interpreter_extern/jit_jir.rs` -
  decode, re-validate, lower to MIR, externs. Tests beside it in
  `jit_jir_tests.rs`.
- Specs: `test/01_unit/lib/common/exec_contract/jir_v1_spec.spl` (runs on any
  seed), `test/01_unit/jit/jir_seed_entry_spec.spl` (needs a seed that carries
  the externs; tagged in-development until that seed is deployed).

## Externs (design section 8.4 carries the same shapes and the status table)

| Extern | Returns |
|---|---|
| `rt_jit_compile_ir(handle, module_id, module: [u8], limits: [u8]) -> text` | `""` or `E-JIR-<code>: <detail>`; nothing compiled on refusal |
| `rt_jit_ir_function_count(handle, module_id) -> i64` | count, or -1 |
| `rt_jit_call_desc(handle, module_id, function_index, desc: [u8], args: [i64]) -> [i64]` | `[status, value]`: 0 ok, > 0 trap code, < 0 refused before entry |
| `rt_jit_entry_count(handle, module_id, function_index) -> i64` | E3 counter; 0 without the evidence flag; -1 unknown |

`handle` is an `rt_jit_create` handle. `module_id` is chosen by the caller and
is unique per handle.

## What the seed lowers today

`I64` and `Bool` registers; i64 parameters, i64 or unit result; constants,
copy, wrapping add/sub/mul, signed and unsigned div/rem, and/or/xor, masked
shifts, signed and unsigned comparisons; `ret`, `jump`, `branch`, `switch`,
`trap`. Everything else in phase A has a frozen number and answers
`E-JIR-900`. An unknown opcode answers `E-JIR-020`. Keep that distinction.

## Traps

- MIR has no trap terminator and `Load`/`Store` on a raw address are not real
  memory accesses in the Cranelift backend (a non-local `Load` copies the
  address value). Use a module global (`GlobalLoad`/`GlobalStore`) for any cell
  generated code must touch. The trap cell and the E3 entry counter both work
  this way.
- The backend's own divide faults the process on a zero divisor and wraps
  `INT64_MIN / -1`. JIR division is lowered to compare-and-branch-to-trap
  first. Do not remove those branches.
- Unsigned division, remainder, shift and comparison are selected by loading
  the operand with type `U64`; the backend picks signedness from the operand's
  MIR type.
- JIR registers are MIR locals. A virtual register must not carry a value
  across a MIR block.
- There is no fuel: a JIR loop that never exits never returns. There is no
  import allow-list: every import is refused (`E-JIR-013`). Both belong to the
  seed JIT sandbox lane (TODO 582, 583); trap codes 1 and 2 are provisional
  until that lane defines the shared table.
- The interim call path passes at most two i64 arguments
  (`CALL_ARITY_NOT_SUPPORTED` = -3 beyond that): TODO 664.
- The golden bytes of `sum_to` are asserted in both the Simple spec and the
  Rust test. Change the format in both or in neither.
- Evidence: a native-tier claim needs E3. `rt_jit_entry_count` is incremented
  by the function's own prologue; the host only reads it through a generated
  reader.
- `rt_jit_compile_ir` refuses with `E-JIR-060` unless the process sets
  `SIMPLE_JIT_IR_UNFUELLED=1`. The Rust tests go through
  `compile_ir_extern(true, ..)`; the end-to-end spec needs the variable. Delete
  the gate only in the change that compiles JIR on a fuelled sandbox handle.
- The backend's switch builder panics on a negative case value (and a panic
  aborts the host in `panic = "abort"` profiles). A JIR switch with a negative
  case is lowered to a compare chain; do not hand such cases to MIR `Switch`.
- `MirFunction::block_mut` is a linear search. Lowering indexes
  `func.blocks[id]` directly; calling `block_mut` per instruction made compile
  time quadratic in the block count.
- `max_blocks` charges lowered MIR blocks (`lowered_block_count` in the seed,
  `jir_lowered_block_count` in the producer; a Rust test pins the prediction
  to the real lowering) and both it and `max_instructions` are module totals.
  A new lowering that creates blocks must update both counters.
- `rem_s` by -1 is answered with 0 in the lowering (zero, remainder and join
  blocks), so `INT64_MIN % -1` never reaches an x86_64 `idiv` whatever the
  backend does. The test checks the lowered shape, because an aarch64 host
  gives 0 either way. Not executed on x86_64.
- A dense integer `match` with a negative arm reaches the shared codegen
  `Switch` too; its keys are now masked to the discriminant's width
  (`codegen/instr/body.rs`), so the JIR compare chain is defence in depth.
- Compile time: `cold_outline` checked its O(1) filters after a reachability
  walk (16,000 `div_s`: 54 s, now 8.3 s). The rest is Cranelift's verifier
  dominance walk, still superlinear on long chains; the lowered-block cap
  keeps an admitted module near 0.1 s. Bug:
  `doc/08_tracking/bug/jit_verifier_dominance_walk_quadratic_long_chain_2026-12-02.md`.
