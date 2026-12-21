# Block-form `asm:` silently discards its operand constraints

- **Filed:** 2026-09-01
- **Status:** CLOSED (P3)
- **Found while fixing:** `rv64_wm_inline_asm_blocks_arch_mixed_and_operands_unsubstituted_2026-09-01.md`

## Symptom

Block-form inline asm can never bind an operand, on any backend. The operands
are written, accepted by the parser without a diagnostic, and thrown away.

```simple
asm volatile:
    "csrr {0}, mcause"
    out(reg) mcause          # <- parsed, then discarded
```

```simple
asm volatile:
    "invlpg [{addr}]"
    in(reg) vaddr            # <- parsed, then discarded
```

Real sites: `src/lib/nogc_async_mut_noalloc/baremetal/riscv/startup.spl`
(`:283`, `:319-320`, `:337`, `:358`), the `riscv32` twin, and
`src/os/kernel/arch/x86_32/paging.spl:362`.

## Mechanism

`Parser::parse_asm` (`src/compiler_rust/parser/src/stmt_parsing/asm.rs`) builds
the block-form `InlineAsmStmt` with `constraints: vec![]`. The operand
statements sit inside the parsed `Block`, but `extract_asm_block_strings` only
matches `Node::Expression(Expr::String(..))` and `Expr::FString{..}` — every
other statement falls through its `_ => {}` arm and vanishes.

The PARENTHESIZED form collects constraints via `try_parse_asm_constraint`.
The colon block form now collects operand constraints from its parsed
statements and passes them through the same MIR lowering, which builds the LLVM
constraint string, operand index for `rewrite_asm_placeholders`, and input/output
vregs.

## Consequence today

Before this fix, block-form operand statements were discarded. The C sidecar
then replaced unresolved placeholder lines with comments, silently turning
them into no-ops. A second loss point existed in Cranelift codegen: it
registered only the instruction strings from MIR and ignored inputs, outputs,
and register constraints. This also silently mishandled fixed-register forms
such as `rdmsr`, whose template has no placeholders to reveal the missing
bindings.

The parser now preserves block-form constraints. The Cranelift path now rejects
operand-bound or register-constrained asm before registry insertion, and the C
sidecar rejects any unresolved operands or constraint directives instead of
emitting comments. Raw asm with only the volatile memory clobber remains
supported. LLVM remains the backend that binds register operands.

## Fix direction

Give the block form the same constraint collection the parenthesized form has,
so `out(reg) x` / `in(reg) x` inside an `asm:` block reach
`InlineAsmStmt.constraints`. Do NOT work around it by rewriting the `.spl` asm
blocks.

## Fix implementation

- Block-form parsing collects operand and supported directive constraints and
  errors on unrecognized statements.
- Cranelift codegen rejects unsupported nonempty MIR inputs, outputs, and
  register constraints before registering a sidecar block.
- The sidecar emitter rejects unresolved placeholders and operand directives.
- Regression coverage includes the RISC-V output and x86 input block forms,
  sidecar rejection, and fixed-register `rdmsr` MIR matching
  `src/lib/nogc_async_mut_noalloc/baremetal/x86_64/msr.spl`.

Implementation is awaiting focused compiler verification and review.

## 2026-11-11 addendum — P3 traverse lane ne1 verdict: BLOCKED (stays WAITING_VERIFY)

Provenance verified at the `origin/release/1.0.0` tip: both fix commits are
ancestors of the refreshed 2026-11-11 seed's build commit `0791c2b7f4a7`:

- `82405d7bfccc` (2026-11-07, "fix: collect asm block constraints and reject
  unresolved operands") — block-form operand collection in
  `src/compiler_rust/parser/src/stmt_parsing/asm.rs` + C sidecar rejection in
  `native_project/inline_asm_emit.rs`.
- `23ede5e6b783` (2026-11-07, "fix: reject unbound MIR asm operands in
  Cranelift") — `E-ASM-OPERANDS-UNSUPPORTED` hard error in
  `src/compiler_rust/compiler/src/codegen/instr/mod.rs`.

So the deployed refreshed seed necessarily carries the fix; what remains is
runtime verification, which this lane could not complete:

- The focused parser/codegen regression tests
  (`codegen_instr_tests/inline_asm.rs`, asm-block parser tests — per the
  2026-11-07 luna lane note) require cargo/rustc, which is forbidden in this
  lane.
- Seed-level behavioral probes hang on this host: `bin/simple.exe
  native-build --backend=cranelift --entry <probe> -o <out> --no-cache` on a
  trivial block-form `asm volatile: "nop" / out(reg) x` program stayed
  CPU-bound mid-compile (log frozen, no output artifact, never reached the
  probe's codegen; no `E-ASM-OPERANDS-UNSUPPORTED` emitted) — the same
  silent-CPU-bound family as the stage4 worker, not asm-specific.

Exact grant commands: (1) `cd src/compiler_rust && cargo test inline_asm`
(parser + codegen rejection suites); (2) on a host where the seed compile
finishes: `bin/simple native-build --backend=cranelift --entry
<operand-probe.spl> -o <out>` must fail with `E-ASM-OPERANDS-UNSUPPORTED`,
and the volatile-only control (`asm volatile: "nop"` with no operands) must
still compile.

Status stays WAITING_VERIFY / open. Lane evidence:
`build/review/p3fix-ne1-20261111.sdn` row 7.

## Verification 2026-12-19 (`L2-rust-seed-verify`)

- **Status:** `CLOSED` (`fixed` under `allowed_common_global` on `release/1.0.0` HEAD `5e148303bae56e4b7d2a67a10274367f72cb6ee9`, host `linux_aarch64_thor`).
- Verified block-form `asm:` operand constraint collection in both `src/compiler_rust/parser/src/stmt_parsing/asm.rs:72-78` and pure-Simple parser `src/compiler/10.frontend/core/_ParserPrimary/primary_expr.spl:487-521`.
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-parser test_asm_block`: `4 passed; 0 failed` (`sha256:860d24bc553ce32aded7ceae33553cbfc299d8752c0e1b0770dcf028b6ef5af5`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib inline_asm`: `21 passed; 0 failed` (`sha256:8e894cbbee3378e78640fd202cacbce8c2ad6f4b4cbc72f63c5b64a9bd80e58c`).
- `SIMPLE_LIB=src <repo>/bin/local/simple test test/01_unit/compiler/native/inline_asm_constraints_spec.spl --mode=interpreter`: `30/30 PASS` (`sha256:7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`).
- CLI Cranelift checks on HEAD seed (`sha256:6f266f64d0f08b2b7c702622484cc97f3737eff029c9a8fb28482e4a5a84b3e9`): operand-bound block `asm volatile: "nop" / out(reg) x` rejected with `E-ASM-OPERANDS-UNSUPPORTED` (`rc=1`), and volatile-only control `asm volatile: "nop"` compiled cleanly (`rc=0`).
- Evidence report: [doc/08_tracking/evidence/rel100_noboot_2026-12-19_L2.md](../evidence/rel100_noboot_2026-12-19_L2.md).


## Coordinator CU-015 Gate (2026-12-19)

Held at `verification_pending` (all L2 HEAD Rust `cargo test` receipts preserved): `check-bug-close-evidence.shs` requires two distinct passing `_spec.spl` files (`reproducer` + `prevention`) on a post-Dec-05 seed matching HEAD.

## Wave J Lane J3 Verification (2026-12-21, `wave-j3-p3-tip-seed-cu015`)

- **Status:** `VERIFICATION_PENDING` (HELD — partial fix; real parse failure remains on tip seed).
- On `<tip-seed> compile <probe> -o <out>.o --backend=cranelift` (`sha256: c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`):
  - `out(reg) x`, `inout(reg) x`, `lateout(reg) x`, named `a = in(reg) x`, and leading `in(reg) x` (first statement in block) are all rejected loudly with `E-ASM-OPERANDS-UNSUPPORTED` (`rc=1`).
  - Volatile-only control `asm volatile: "nop"` compiles cleanly (`rc=0`, emits `.o`).
  - **FAIL:** unnamed `in(reg) x` *after* an instruction string (`"invlpg [{addr}]"\n    in(reg) v`, `"invlpg [{0}]"\n    in(reg) v`, `"nop"\n    in(reg) v`) fails to parse with `Syntax error: unsupported statement in inline asm block; expected an instruction string or operand constraint` (`rc=1`), because `TokenKind::In` after a string literal is parsed as `BinOp::In` (`binary.rs:273,297` / `no_paren.rs:428`) rather than an operand constraint statement.
- That post-instruction unnamed `in(reg)` shape is the second reproducer in `## Symptom` above and appears in 7 real baremetal/kernel files in `src/`.
- Existing `test/01_unit/compiler/native/inline_asm_constraints_spec.spl` only checks `code.contains(...)` on string literals.
- Blocker added: `blk_j3_asm_block_unnamed_in_after_instr` (preserving `blk_cu015_two_spl_specs_post_dec05_seed`).
- Evidence: [doc/08_tracking/evidence/wave_j3_p3_tip_seed_cu015_2026-12-21.md](../evidence/wave_j3_p3_tip_seed_cu015_2026-12-21.md).

## Wave K Lane K1 Fix & Closure (2026-12-21, `wave-k1-rust-asm-in-fix`)

- **Status:** `CLOSED (P3)` (`fixed` / `closed` under `allowed_common_global`, base `source_sha=e0fc1e0f0bf3e682c5aaa7bb2c4356aa49a77f7c`, host `linux_aarch64`).
- **Root-cause correction:** The sole cause of the post-instruction unnamed `in(reg)` parse failure was `Parser::skip_leading_comparison_continuation` (`src/compiler_rust/parser/src/expressions/binary.rs:263-282` pre-fix, `:263-290` post-fix) admitting `TokenKind::In` after `Newline`/`Indent` even inside `asm:` block bodies (`binary.rs:273` pre-fix), causing `parse_equality` (`binary.rs:297` pre-fix, `:304` post-fix) to consume `in` as `BinOp::In`. `src/compiler_rust/parser/src/expressions/no_paren.rs:428` is inside `extend_bare_expect_argument` and was not involved.
- **Fix:** Guard `TokenKind::In` in `skip_leading_comparison_continuation` (`binary.rs:271-273` post-fix) with `self.in_asm_block_body` so unnamed `in(reg) <expr>` lines inside `asm:` blocks remain operand constraint statements while multiline `x\n    in arr` membership expressions outside `asm:` blocks are preserved.
- **Rust tests (`simple-parser`):**
  - Targeted (`test_asm_block`, `multiline_leading_in_membership_continuation_outside_asm_parses`): `6 passed; 0 failed`.
  - Full crate (`--no-fail-fast`): `515 passed; 0 failed; 1 ignored` lib unit tests; `8/8` `leading_comparison_continuation`; `1531 passed; 7 failed; 2 ignored` total (7 pre-existing unrelated failures).
- **Rebuilt bootstrap seed (`sha256: c456d218f486bac15db7fa08b4fb7093ff9870310cc52038a72386e5c7f3649d`):**
  - `compile --backend=cranelift` on `"nop"\n    in(reg) v`, `"invlpg [{addr}]"\n    in(reg) v`, `"invlpg [{0}]"\n    in(reg) v`, consecutive `"nop"\n    in(reg) a\n    in(reg) b`, `out(reg) x`, `inout(reg) x`, `lateout(reg) x`, and `a = in(reg) x` ALL parse cleanly and reject loudly with `E-ASM-OPERANDS-UNSUPPORTED` (`rc=1`, zero syntax errors).
  - Volatile-only control `asm volatile: "nop"` compiles cleanly (`rc=0`, `9570` bytes `.o`).
- **CU-015 specs on rebuilt seed (`--mode=interpreter`):**
  - Reproducer: `test/01_unit/compiler/parser/asm_block_in_operand_repro_spec.spl` (`4/4 PASS`, `rc=0`).
  - Prevention: `test/01_unit/compiler/parser/asm_block_in_operand_prevention_spec.spl` (`3/3 PASS`, `rc=0`).
- **Evidence:** [doc/08_tracking/evidence/wave_k1_rust_asm_in_fix_2026-12-21.md](../evidence/wave_k1_rust_asm_in_fix_2026-12-21.md).
