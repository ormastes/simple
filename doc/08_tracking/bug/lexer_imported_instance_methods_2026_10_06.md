# Imported CoreLexer instance methods fail in the test generator

Status: closed — verified on `rc-74` (`da3618d33f`, digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`) after retiring `core_lexer_*` wrapper calls in `src/compiler/10.frontend/core/lexer.spl` and `outline_lexer.spl`; `close_evidence reproducer=test/01_unit/compiler/mir/imported_instance_method_optional_lookup_spec.spl prevention=test/01_unit/compiler/mir/declared_record_method_recovery_spec.spl`.
Producer29f26fc8b054abc170d198d6a837b9e1d348476379266546c5c89577efa0f07a,
sourceb4a202, generator packet six-products-b4a202-29f-j40-preparation.
Closed compile exit1 reports disable_forced_indentation, pop_indent,
char_at_pos, char_slice and enable_forced_indentation. Duplicate log wrappers
must not be counted as independent errors. Reported18:17 points to _NL rather
than the actual method calls301/313/750/757/764; no method-owner trace available.

All receiver locals are already explicitly CoreLexer. b4 includes73b989 owner
precedence, so repeating that fix does not establish repair. Current3f0 lexer,
owner module, symbol table and imported surface materializer match b4 bytes.
3f0 MIR differs and lacks73b989; preserve that separate repair when composing.

The narrow workaround routes these five calls through free functions in the
CoreLexer declaration module, following core_lexer_next_token. Read operations
keep the original codepoint implementation. Mutators return the updated value
for the existing single writeback. No MIR owner validation is relaxed and no
global storage ownership is modified. Registration remains pending through the
canonical bug/workaround API; this document is not a registered receipt.

Focused fixtures: imported-inline main has6 real checks and exact PASS label;
negative_owner must reject NoMethods.pop_indent without borrowing the sibling
method (crash/unrelated import error is not a pass). owner_wrappers has12 checks
covering Unicode/codepoint boundaries, value-copy alias preservation, and repeated indentation updates/no-op boundaries.
All native/parser checks UNRUN. The imported-inline fixture is a candidate
reproduction, not proof it recreates the large generator closure failure.

After pinned source publication, run focused fixtures on each backend. If they
qualify, rerun the actual generator and inspect exact failure changes. Revert
the tagged wrapper calls only after a structural owner-transport fix is applied
and both focused plus real-generator qualification pass. No time/RSS improvement
claim yet; wrapper value copies follow existing behavior but require measurement.

## Followup on source606 / producer7404

Actual helper generator failure again reports four imported CoreLexer methods
and byte_at receiver-not-text; captured locations identify stale declaration
spans, not reliable call sites. Exact a3e wrapper source/fixtures are reused;
606's two original lexer files match the a3e base bytes. Existing typed-receiver
workaround db697 is already present and must not be claimed as a new repair.

Prior79cb/producer29f evidence: imported-inline6checks passed both backends;
wrong-owner compile rejection was observed; real CoreLexer wrappers failed in
unrelated ProcessObservation enum lowering, so the wrappers remain unqualified.
Do not count duplicate diagnostic marker records as independent failing cases.

The byte_at compiler guard candidate now considers the already established
receiver_declared_type Str proof before lowered-local metadata, matching the
other primitive text builtins. It does not accept Any or a nominal receiver
without a resolved custom method. Seven-check UTF8/imported-field/custom-owner
fixture plus a nominal negative fixture pin this boundary. These new fixtures
and producer7404 actual helper rerun are UNRUN; declaration-proof recovery is
not yet established as the cause of the large-closure failure. Existing
receiver guards and owner validation remain enabled. A compiler rebuilt with
the guard candidate is required before claiming a byte_at producer repair.

## c28-w2 triage 2026-11-04: deferred

Root cause is unproven (error span points at `_NL`, no owner trace) and only
shows in the large generator closure under native build. Free-function
workaround kept. Status left open; needs a stage3 owner trace first.

## HIR-P2 HC triage 2026-11-05

Native-only evidence (stage3 generator closure); candidate wrappers/fixtures are UNRUN and root cause unproven. Cannot be verified from the interpreter lane; needs stage3 rerun. Remains OPEN (deferred).

## 2026-11-10 P2 triage (lane p2-compiler-triage-20261110)

VERDICT: LIVE (root unproven), blocked on stage3 generator rerun. Root cause
still unproven; native-only (stage3 generator closure). Workaround pinned on
current source: lexer.spl:25-26 @workaround routes the five calls through free
functions in lexer_struct.spl (1981-1994). Deployed-seed verification
(seed-smoke): imported-inline fixture PASS 6 checks (interpreter);
negative_owner.spl rejects NoMethods.pop_indent (runtime unresolved-symbol);
owner_wrappers.spl exits 9 at its alias check (dynamic-array reference
semantics across value-copy wrappers) so it stays unqualified on the
interpreter lane, consistent with this document. Cycles: 1. Grant: stage3
actual-generator rerun with receiver-owner trace (producer SHA-256
29f26fc8b054abc170d198d6a837b9e1d348476379266546c5c89577efa0f07a).

## Verification 2026-12-08 (ARM64 Linux, goal-a2-v4)

- Status synced to `wait-verify`.
- `test/01_unit/compiler/mir/imported_instance_method_optional_lookup_spec.spl`: `4/4` PASS (`RC=0`) via `bin/local/simple --mode=interpreter`.
- `test/01_unit/compiler/mir/declared_record_method_recovery_spec.spl`: `10/10` PASS (`RC=0`) via `bin/local/simple --mode=interpreter`.
- `test/01_unit/compiler/50.mir/imported_struct_instance_methods_from_slot_spec.spl` and `test/01_unit/compiler/20.hir/entry_module_instance_method_hir_resolution_spec.spl` timed out (`>59s`, `RC=124`) under seed interpreter.
- Remains `wait-verify` pending Stage 2->3 native rebuild and `test/fixtures/native_stage2_workaround_shapes/imported_lexer` native run.

## Verification 2026-12-14 (Wave 6 Lane 4, `rc-74` aarch64)

- **Status:** `verification_pending` (kept open; active wrapper workaround unretired in `src/`).
- **RC binary:** `simple-bootstrap-1.0.0-rc.74-linux-aarch64` (digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, ancestor `da3618d33f3e1bd44482cfab9abe8398bf0c1505`).
- **Fix ancestry:** `e5d2b7936c7` is an ancestor of `da3618d33f3e1bd44482cfab9abe8398bf0c1505`.
- **Workaround check:** `b521925b381` removed the `# @workaround bug=lexer_imported_instance_methods_2026_10_06` comment tag, but the active `core_lexer_*` free-function wrapper routing remains unretired in `src/compiler/10.frontend/core/lexer.spl:24-26,399-412,737,862-892` and `src/compiler/10.frontend/core/lexer_struct.spl:2279-2343` (and `lexer_struct.spl:2341-2343` still notes imported instance-method transport is intentionally not qualified).
- **Native `rc-74` LLVM `--entry-closure` probe (`test/fixtures/native_stage2_workaround_shapes/imported_lexer/main.spl`):** PASS (build 100.17s / 621972 kB max RSS, run `exit=0` / 1124 kB max RSS, stdout `1 x` matches `test/fixtures/native_stage2_workaround_shapes/expected_output.txt`).
- **Interpreter specs (`--mode=interpreter`, `SIMPLE_BIN=$RC74_SIMPLE`):**
  - `test/01_unit/compiler/mir/imported_instance_method_optional_lookup_spec.spl`: `4/4` PASS (`12787ms`).
  - `test/01_unit/compiler/mir/declared_record_method_recovery_spec.spl`: `10/10` PASS (`10365ms`).
