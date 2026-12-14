# A `T?` struct value stored into a desugared `has_x / x: T` field keeps the Option enum box (Stage 3 B7)

- **Date:** 2026-10-25
- **Status:** closed (P2) — verified 2026-12-14 on simple-bootstrap-1.0.0-rc.74-linux-aarch64
- **Severity:** P0 for Phase 3 Stage 3 (hello world SEGV in HIR encode, right after B6)
- **Producer:** Stage 2 (p2shard-17), Cranelift aarch64

## Symptom

With the B6 fix (private link `S/r27/bp/simple.p3b6x`), hello SEGVs in
`__strlen_asimd(x0=0x100000001)` <- `flat_pool_escape` <- `HirCodecWriter.put_text`
<- `hc_enc_export_attr` <- `hc_enc_hir_function` <- `hc_enc_hir_module`.

gdb at `hc_enc_export_attr`: the node is a 16-byte copy whose words are
`[0x4, 0x0000000100000001]`. That is an `RtCoreEnum` header
(`kind = RT_VALUE_HEAP_ENUM (4)`, `transient_scope_id = 0`, `enum_id = 1`,
`discriminant = 1`, i.e. Option None), copied as if it were an `ExportAttr`.
`export_name` is then the enum's `enum_id/discriminant` word.

## Root cause

`HirFunction.export_attr` (field 17, +136; encoder and producer layouts agree) holds
the Option box itself:

- `parse_export_attrs(..) -> ExportAttr?` returns `rt_enum_new(1, disc, payload)` on both
  paths (`return nil` -> None box, found -> Some box), seen in the disassembly at 0x332139c / 0x3321330.
- `declaration_lowering.spl` `export_attr: parsed_export_attr` (a `val parsed_export_attr: ExportAttr?`)
  stores that box into the desugared NON-optional `export_attr: ExportAttr` field with no unwrap.
  Readers (`hc_enc_hir_function`'s `val enc: ExportAttr = node.export_attr; if not enc.?`) expect
  a raw struct handle or nil.

Same shape: `driver_manifest_attr: driver_manifest` (same constructor) and
`HirClass.export_attr` in `class_declaration_lowering.spl`.

Stage 2 repro (local scratch, not committed; the committed spec carries the same functions: src/app/zz_p3b6/r4a.spl, r4b.spl, compiled by `S/r27/stage2-simple`):

| form | none | some |
|---|---|---|
| `Holder(.., ea: parsed)` with `parsed: Ea?` | SEGV | (not reached) |
| `var h = Holder(.., ea: nil); if val p = parsed: h.ea = p` | 0 | 2 (correct) |

Compiler fix (open, not built): struct-construct / field-store lowering must unwrap an
Optional-typed operand going into a non-Optional field: store the payload for Some and nil
for None, as `if val` does.

The generated decoder has the same shape (`var f_export_attr: ExportAttr? = nil` ->
`HirClass(.., export_attr: f_export_attr)`, hir_codec.spl hc_dec_*), which matters on
HIR-cache HIT paths. Not touched here: generated file, and tb.sh runs with a cold cache.

## Workaround

Construct with `export_attr: nil` / `driver_manifest_attr: nil`, then
`if val p = opt: obj.field = p` (tagged
`@workaround bug=optional_struct_stored_into_desugared_field_keeps_option_box_2026-10-25`).
Regression spec: `test/01_unit/compiler/50.mir/optional_struct_into_desugared_field_spec.spl`.


## Progress 2026-11-06 (hir2 P2 lane)

Re-checked against origin/release/1.0.0: no fix commit for this bug id was found (git log --grep). The defect only shows up in code built natively by the Stage 2/Phase 3 producer. The interpreter-lane HIR specs cannot reproduce it, so a parse_full_frontend + HirLowering spec cannot prove the bug red and then green. No compiler change was made, the workaround tags stay, and the bug stays open until a rebuilt stage3 producer can run the repro.

## Compiler fix (2026-11-09)
Native repro on `stage2_new4.exe`: `OsfHolder(id: 1, attr: parsed)` with
`parsed: OsfAttr? = nil` -> access violation (rc -1073741819). MIR: the Aggregate
takes the raw `osf_parse` result (Option box) as the `attr` operand.
Fix: `lower_struct_construct` (switch_operators_calls.spl) unwraps an Optional
record operand going into a non-optional `Named` field through
`option_record_receiver_payload_v1` (`rt_unwrap_or_self`, the `if val`/`??`
unwrap). Spec `test/01_unit/compiler/50.mir/optional_record_into_field_unwrap_spec.spl`
2/2 green, 1/2 with the fix reverted. Workaround tags stay until a rebuilt producer
re-runs the native repro. Not covered: field ASSIGNMENT `h.attr = parsed`
(lower_assign has no HirExpr for the value); the workaround uses the safe form.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Verified at tip: both workaround tags remain
(`src/compiler/20.hir/hir_lowering/_Items/declaration_lowering.spl:655`,
`class_declaration_lowering.spl:229`) and the 2026-11-09 compiler fix
(`lower_struct_construct` Optional-operand unwrap) is in tree — the pinning
spec `test/01_unit/compiler/50.mir/optional_record_into_field_unwrap_spec.spl`
runs 2/2 on the seed. Stays OPEN only pending the rebuilt stage3 producer
native repro (field-ASSIGNMENT form `h.attr = parsed` is still not covered).
No in-lane change.

## ARM64 Linux Verification (2026-12-08)

- `test/01_unit/compiler/50.mir/optional_struct_into_desugared_field_spec.spl` (`--mode=interpreter`): `2 total, 2 passed, 0 failed` (`outcome=OK`).
- `test/01_unit/compiler/50.mir/optional_record_into_field_unwrap_spec.spl` (`--mode=interpreter`): `2 total, 2 passed, 0 failed` (`outcome=OK`).
- Status `wait-verify`: rebuilt stage3 native repro of `native_stored_optional_record_owner` and `optional_record_nil_branch_join` and retirement of HIR workarounds remain pending (field-assignment `h.attr = parsed` remains uncovered).

## Wave 6 Lane 3 Verification Receipt (2026-12-14, rc-74)

- Status: `closed` (`P2`).
- Fix ancestor check: `6c86fde0319a` (`switch_operators_calls.spl:8118`) is an ancestor of `da3618d33f3e1bd44482cfab9abe8398bf0c1505` (`rc-74` digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`).
- Source workaround check: zero `@workaround` / `# WORKAROUND` markers remain in `src/` for this bug (both HIR `declaration_lowering.spl` / `class_declaration_lowering.spl` markers already retired; `switch_operators_calls.spl:8118` is an explanatory comment on the unwrap fix).
- Native `rc-74` LLVM `--entry-closure` probes:
  - `probe_bug1.spl` (`OsfHolder` direct `T?`, `if val`, `.unwrap()`, `match` into struct/class fields with nested field reads): PASS (`exit=0`, `bug1 native probe ok`, build `54.11s` / peak RSS `630924 KiB`, run `0.00s` / peak RSS `1272 KiB`).
  - `test/fixtures/compiler/native_stored_optional_record_owner/main.spl`: PASS (`exit=0`, `stored optional provider record assertions passed`, build `103.39s` / peak RSS `621120 KiB`, run `0.00s` / peak RSS `1116 KiB`).
  - `test/fixtures/compiler/optional_record_nil_branch_join/main.spl`: PASS (`exit=0`, build `43.94s` / peak RSS `496564 KiB`, run `0.00s` / peak RSS `1088 KiB`).
- Interpreter specs (`SIMPLE_BIN=$RC74_SIMPLE`, `--mode=interpreter`):
  - `reproducer=test/01_unit/compiler/50.mir/optional_struct_into_desugared_field_spec.spl`: PASS (`2/2`).
  - `prevention=test/01_unit/compiler/50.mir/optional_record_into_field_unwrap_spec.spl`: PASS (`2/2`).
