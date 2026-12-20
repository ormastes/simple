# native (entry-closure): struct text fields misrender in string interpolation

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Closed 2026-09-16 — in-body Resolution section: MIR field projection source fix; staged execution pending

Reviewed in the 2026-09-16 bug-ledger normalization pass; classification is
bookkeeping from in-file evidence, not a re-run of the repro. Re-open with a
fresh dated repro if the symptom returns.

- **Date:** 2026-07-23  **Status:** SOURCE FIXED; staged execution pending
- **Severity:** medium — no crash; wrong output when interpolating struct
  text fields. Comparisons/assignments appear functional.

## Repro (W83)
```
struct ReproOptions:
    log_mode: text
    quiet: bool
fn repro_defaults() -> ReproOptions: ReproOptions(log_mode: "human", quiet: false)
var opts = repro_defaults()
print "mode0={opts.log_mode}"      # prints mode0=2099601  (rodata POINTER as int)
opts.log_mode = "llm"
print "mode1={opts.log_mode} quiet={opts.quiet}"  # prints mode1=1 quiet=1
```
Expected `mode0=human mode1=llm quiet=true`.

## Analysis
Field read loses the text type: interpolation's coerce_concat_operand sees i64
and routes through rt_raw_i64_to_string, rendering the char* pointer value
(0x200A91-style) or a stale temp. Same family as the module-const typing fix
(Str consts needed Opaque("str") dest type) — struct field loads need their
declared field type threaded to the interpolation coercion.

## Impact scoping
simple_lsp_mcp uses struct text fields only in compares/assignments on the
startup path (post class→struct conversion), so the LSP server is expected
functional; fix before relying on interpolated struct text fields in natives.

## Resolution (2026-07-24)

Current MIR field projection recovers the owning struct's declared field
representation before `emit_get_field`, emits text fields as `Opaque("str")`,
and retains the declared HIR type on the projected local. This routes
interpolation through text conversion instead of rendering the pointer as an
integer.

The exact W83 before/after assignment oracle now lives in
`native_crossmodule_result_u8/main.spl`, which feeds hosted LLVM/Cranelift,
FreeBSD, AArch64/RISC-V64 execution, and ARM32/RV32/Windows-ARM64 object gates.
A focused source contract pins both type-propagation steps. Rebuilt execution
remains pending.


## Confirmation 2026-11-25 (release/1.0.0 @ 4c6024f8271) — remains Closed

Source inspection on the current tree confirms the Resolution section's claims
are still present:

- The GetField lowering in
  `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` (~line 7566)
  prefers the OWNER struct's declared field type
  (`struct_field_hir_type` + `declared_field_type_in_current_table`) over the
  unreliable `expr_value.type_` when computing the projection's dest MIR type,
  so a text field projects as text and interpolation routes through text
  conversion instead of `rt_raw_i64_to_string` on the pointer bits.
- The `test/fixtures/native_crossmodule_result_u8` oracle fixture exists.

Execution of the staged oracle remains pending (no self-hosted binary on this
host; the pinned Rust seed cannot run specs at HEAD due to the
`@representation_boundary` seed/source skew). No re-run of the repro was
possible; this is a code-inspection confirmation only.
