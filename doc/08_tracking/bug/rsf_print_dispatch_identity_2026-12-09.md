# Returned-struct release: print call dispatch identity is not established

**State:** open source-review finding, ownership/MIR owner; no new behavioral
fix or release qualification. Baseline `c0fec8f1643`. This supersedes the
original SymbolId field diagnostic as the remaining problem in this lane.

## Original diagnostic and independently landed repair

The earlier native compiler closure timed out after 30 minutes (exit 124).
Its log included an HIR fatal in `returned_struct_free_v1.spl` because `HirExprKind.Var(csym)` stores a `SymbolId` (only `id`), not a node
with a `name` field. External commit
`c5b077fe94b26152ab2a11ae88fa83723031a452` resolves this source defect using
`bootstrap_resolved_call_name(csym)` when constructing a per-body dictionary
of print-family Var callees; the walker no longer reads `csym.name`.
The independently developed candidate `96bf446aa6bce2718c4a6b553f75fdc8dc80d4c4`
instead used raw symbol-table lookup and conservatively treated prefix
arguments to every direct call as potentially changing the place. Do **not**
transplant that candidate over the landed change: the current specification
deliberately requires the real builtin print-only shape to elide the copy.

## Remaining source-review finding

At the baseline, the ownership walker in
`src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl:510–561`
treats a Var as print-family if its symbol ID is in `print_callees` and
a NamedVar as print-family based only on its spelling. At lines 4016–4036
(`rsf_ix_print_callees_v1`), membership is derived only from resolved
spelling. If a root has not been captured, this classification makes
passing the containing place's prefix a read instead of a possible
mutation; the later copy can be incorrectly elided. Astra identified
this issue on the prior candidate; the independent remote repair still
has the name-only classification.

Actual native call lowering in
`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:11231–11297`
first demotes a local or parameter to a value call, handles a global
function-pointer slot, and attempts lambda inlining. A known top-level
`eprint` explicitly does not take the builtin stderr print branch.
`is_known_top_level_function` at 9087–9105 checks the symbol's kind,
provider linkage and current function names. A print-like spelling alone
therefore cannot prove the call took the read-only builtin path.

HIR unresolved builtin fallback in
`src/compiler/20.hir/hir_lowering/_Expressions/expression_support.spl:599–614`
synthesizes a Function symbol and NamedVar; it does not attach an explicit
print-specific dispatch tag there (unlike the Result variant tags). The
ownership pre-scan occurs before actual per-function lowering: blindly
reusing partially established local-binding state, or treating a Function
symbol kind as a builtin marker, would not supply the needed proof.

## Owner acceptance and next work

MIR call dispatch and ownership analysis owners must share a proven dispatch
qualifier usable before the ownership scan, or establish the equivalent
explicit HIR dispatch identity. No speculative source change is included.
A genuine builtin print may retain the existing copy-elision behavior;
an unresolved, shadowed, indirect or uncertain identity is conservative.
Keep recursive argument changes and captured-root checks in force.

Extend `test/01_unit/compiler/50.mir/bound_push_result_copy_spec.spl` with
actual lowering and execution controls: the existing genuine
`print_only_alias` case remains copies=0/frees=0, and `sink_alias` remains
copies=1/frees=1. A known top-level `eprint` receiving the owner prefix,
a print-spelled function-valued local/parameter or mutable global slot,
and a print-spelled lambda binding must not receive the exemption when
their actual dispatch can change that place. Assert that the copy is
preserved and the bound result retains the intended value after the
owner changes. Exercise both Var and NamedVar representations, an
unresolved ID and captured-root controls. Use a qualified compiler and
record exact source, backend and executable result; do not infer a pass
from source review or the name-only unit tests.

## Preserved focused evidence, not evidence for the landed repair

The former candidate `96bf446aa6bce2718c4a6b553f75fdc8dc80d4c4` built its
actual production helper fixture `test/fixtures/native/rsf_direct_call_name/main.spl`
with the admitted Stage2 SHA-256
`11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`,
`core-c-bootstrap`, 168/168 modules, 2 workers, tmpfs snapshot and cache,
on 2026-12-09 15:51:54–16:03:47 KST. Build and one execution exited 0,
output `PASS actual HIR direct call name lookup and conservative prefix/capture policy`.
Artifact digest `aaef69b49eedffcbb12c4b05c65218053c37700441931079a3678bcf056c95bf`;
build log digest `1da03e90d4ee860d82b780a319a327f2f9f7db67f9bcdacbb58f15a8c218ebae`.
Persistent local receipt, executable and complete log:
`/home/yoon/dev/simple-completion-hir-returned-struct-field-resolution/native/attempt4`.
The candidate's detailed source history and preceding negative attempts
remain on local branch `work/release/completion-hir-returned-struct-field-resolution-20261209`
at receipt commit `9567691d3905faa78e2d71b9144e892c2fc76377`.
The focused test executes the helper, not the complete recursive ownership
scan, the landed external print optimization, or a corrected compiler
producer. No new native attempt started on this document-only branch;
cycle count remains four, and the separate full-bootstrap cap is unchanged.
