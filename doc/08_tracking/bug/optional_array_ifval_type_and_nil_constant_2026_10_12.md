# Optional array binding type lost before MIR

**Status:** closed — verified on `rc-74` (`da3618d33f`, digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`); `close_evidence reproducer=test/01_unit/compiler/mir/optional_array_ifval_payload_spec.spl prevention=test/01_unit/compiler/mir/optional_array_ifval_else_nil_word_prevention_spec.spl`.

The real new Simple producer rejects a 19-line Optional([any])/if-val loop with MirType.Tuple (3.974s, exit1, no object). Its HIR cache already records both `items` symbols as Array(Any). The four HIR val/var lowering paths infer the payload for the symbol but place only the explicit source annotation into HirStmtKind.Let.type_; that annotation is absent for `if val`. MIR deliberately reads the Let field instead of the symbol table, losing the proven payload type.

The candidate carries Array/Slice payload type into that existing Let field only when `bind_optional_payload` is true and no explicit annotation exists. All four existing val/var paths are covered. Ordinary `val items = input.?` keeps its nullable type; tuple, Any, scalar and record cases remain unchanged. No runtime tag, nil check, ownership, layout or API changes.

The earlier ExistsCheck-wide payload proposal is held and must not be applied: it could advertise a bare Array outside the guarded binding. The adjacent [HIR proposal](optional_array_ifval_type_and_nil_constant_2026_10_12_hir_proposal.patch) and [nil-copy proposal](optional_array_ifval_type_and_nil_constant_2026_10_12_nil_copy_proposal.patch) preserve these unqualified source changes. Its baseline is byte-identical to the actual producer990 source, so the body can be rebuilt through the existing cached bootstrap module path without importing unrelated source changes.

Seven real source/HIR/MIR SSpec regressions are authored and UNEXECUTED. The expanded native fixture was compiled in cycles2/3, both failing before object generation; the native program was never executed. Slice coverage is an explicit HIR input contract, not a claimed source spelling or native Slice execution. Existing Simple producer compilation fails before codegen; no after-performance or memory claim exists. The six other MCP I64 foreach sites read record fields and remain independent unresolved blockers.

## Cycle 2 and final correction

The HIR-only successor ad02eee compiled the unchanged 45-line fixture through HIR and MIR, then failed LLVM codegen in 4.325s with no object. Its retained IR emits `add ptr 3, 0` in four ExistsCheck None arms. The Some arm already copies an unwrapped i64 through `inttoptr` into the shared pointer slot, and the presence guard compares against `inttoptr(i64 3)`.

The final narrowly scoped correction emits raw i64 sentinel 3 and the existing typed copy only for Array/Slice None arms. It preserves sentinel identity, guards, ownership and ordinary nullable expressions. Root reviewed and approved this for the third and final feature cycle, not general acceptance. No runtime changes are proposed. Expanded native fixture bytes remain unchanged.

A broader backend defect remains separate: `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`, method `translate_const`, renders every Int constant with `add {llvm_ty}`, although its type mapper in `llvm_type_text` maps Struct/Enum/Tuple/Array/Dict/Slice/Union to pointer. A general pointer-constant repair would require its own constant/type matrix and is not silently included here. The actual failure proves Array; other pointer-like combinations are source-identified exposure, not executed failures.

## Terminal status: OPEN, cycle cap reached

Final cycle3 exact cb8ce176 successor/unchanged99c36f fixture failed in4.304s, exit1/object0. Retained LLVM still contains `add ptr 3` in the retained cycle3 module. No link or native run occurred. The cause of the raw-word copy not surviving to valid LLVM is not yet proven; source owner hashes and compiler are unchanged, but no pre/post optimization trace was collected. Three separate negative fixtures and seven SSpec cases remain UNEXECUTED. No fourth build or negative compile is authorized for this feature. [Adjacent evidence JSON](optional_array_ifval_type_and_nil_constant_2026_10_12_evidence.json) binds actual evidence and the distinct backend constant-contract next diagnostic.

Authored regression and native reproducer bytes are preserved as adjacent `.spl.repro` report attachments, outside executable test discovery. They are not passing tests or skipped placeholders. The original private source files remain available for explicit future qualification.

Reproduction attachments: [seven authored SSpec cases](optional_array_ifval_type_and_nil_constant_2026_10_12_metadata.spl.repro) and [unchanged native fixture](optional_array_ifval_type_and_nil_constant_2026_10_12_native.spl.repro). The absolute paths inside the evidence JSON identify preserved execution artifacts; those files are not repository-relative links.

**Revalidated 2026-11-02: still plausible because the report title (Guarded Optional array loses payload type then emits invalid LLVM nil pointer c) has no merged fix or passing regression cited in its tracking doc; no merged fix commit with a passing regression is cited in this doc.**

**2026-11-03 fix (sonB): fix-implemented-verification-pending.** (1) The HIR half
(payload type on the Let node for `if val`) is already implemented on
release/1.0.0 via `binding_source_type`/`binding_payload_type`
(`20.hir/hir_lowering/statements.spl:51-79`, used by all four val/var paths), so the
old `hir_proposal.patch` no longer applies and is obsolete. (2) The MIR nil half is
now applied from `nil_copy_proposal.patch`: the ExistsCheck else-arm no longer emits
`Int(3)` typed Array/Slice (invalid `add ptr`); it emits a raw int word and a normal
copy, mirroring the Some arm (`expr_dispatch.spl` ~6707). Spec (promoted from the
`_metadata.spl.repro` attachment):
`test/01_unit/compiler/mir/optional_array_ifval_payload_spec.spl`.
Verify: `bin/<stage3> test test/01_unit/compiler/mir/optional_array_ifval_payload_spec.spl`,
then native-build `${d##*/}_native.spl.repro` and check the LLVM verifies.

**2026-11-07 (m-optarr): spec re-scoped, 8/8 pass.** The 4/7 failures were stale
spec premises, not compiler defects: (a) `[any]`/`any?` in safe source now hits
policy error `W-ANY-COMPILE-001` (no Any outside unsafe), so case 1 asserts that
diagnostic plus zero MIR errors and case 4 accepts either the policy error or
the iter error; (b) the HIR Let now always carries the resolved binding type, so
an unmarked binding's Let is `Optional(payload)` (not nil) - the cases now assert
it stays nullable on both Let and symbol. Added a nested-optional case (marked
`[any]??` unwraps exactly one layer). Run: `bin/simple.exe run
test/01_unit/compiler/mir/optional_array_ifval_payload_spec.spl` -> `outcome=OK
executed=8 passed=8`. Remaining verification: native-build of the
`_native.spl.repro` fixture on a fresh stage3 (not run; stage3 builds owned elsewhere).

**2026-12-14 (rc-p34-w5-lane3, `rc-74`):** Kept `verification_pending`.
- Fix commits `28f102a1bcc` / `7100aa590c2` / `f0e90cc96bf` are ancestors of RC commit `da3618d33f`, and zero `@workaround.*optional_array_ifval` markers remain in `src/`.
- Native `rc-74` (digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`) LLVM `--entry-closure` build and run of `opt_arr_ifval_probe.spl` (`[i64]?`, `[text]?`, and `[i64]??` single-layer unwrap) PASSED: build `exit=0` (37.67s, peak RSS 620632 KB), run `exit=0` (0.00s, peak RSS 1268 KB), stdout: `i64_hit:42`, `i64_nil:ok`, `text_hit:alpha,beta`, `text_nil:ok`, `nested_2:30`, `nested_1:inner_nil`, `nested_0:outer_nil`, `OPT_ARR_IFVAL_OK`.
- `prevention=test/01_unit/compiler/mir/optional_array_ifval_else_nil_word_prevention_spec.spl` (`--mode=interpreter`): 4/4 PASS.
- `reproducer=test/01_unit/compiler/mir/optional_array_ifval_payload_spec.spl` (`--mode=interpreter`): 8/9 PASS, 1 FAIL (`outcome=ERROR`) — cases 2–9 pass, while case 1 (`lowers mixed boxed-array iteration after an optional function call`) failed `expect(optional_array_mir_only(errors)).to_equal([])` because `MirLowering` now emits `MIR: E-MIR-TYPE-Any` census warnings for `[any]?` in safe code (`function_lowering.spl:2394`), so closure gate (4) is not met without re-scoping that spec for `E-MIR-TYPE-Any`.
