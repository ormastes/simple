# Phase 4 CMM macro lexing, numeric boundary, and evidence loss

Status: draft source repair. No fixed native binary, SSpec execution, hardware coverage, or full binary acceptance is claimed.

## Affected artifacts and source

The retained Windows GNU binaries came from [run46258674576](https://github.com/ormastes/simple/actions/runs/46258674576), source `30ed3fe086ecf892a9f52a7f5b0b8cc5b382cc8e`:

- CMM LSP: `2497cd6868685bef63582ee9b7b74669859f2e9875b65b58472e5c0191af766e`.
- T32 LSP MCP: `abaa338cc7a77d811818493a793faf39ca5c9c97bb9cb254d72da66fb334feef`.

## Proved macro source defect and candidate repair

`LOCAL &name` is supported declaration syntax. The lexer classified the final `L` in `LOCAL` as an expression operand, emitting binary Ampersand instead of MacroRef. The parser consequently reports CMM1004 rather than creating LocalDecl/MacroSym. The surviving numeric control independently records this diagnostic for a valid LOCAL body at document version4.

The candidate uses emitted statement-token context. Command heads are not operands; LOCAL/GLOBAL/PRIVATE/ENTRY/PARAMETERS consume macro name lists. Actual assignment, call and parenthesized expression operands retain adjacent/spaced AND. Public lexer APIs remain unchanged. An ambiguous bare identifier at statement start follows the existing generic-command parser contract; no new expression API was introduced.

Five real-owner SSpec cases cover these distinctions. **SSpec: UNRUN. Fixed native artifacts: UNRUN.** No compile or dispatch was attempted under the held bootstrap cap.

## Separate numeric defect

The complete surviving diagnostic shows a clean PRINT-only document version3 publishing version0. Hover on an indented PRINT at character3 returns null; character4, nonzero line2, and character8 controls work. The LOCAL error body at version4 preserves version4. These independently establish a value3 boundary failure. RT_NIL=3 is a representation lead, not proof of a specific repair. Numeric production code is unchanged here.

## Checker correction and evidence incident

Raw MCP labels exclude the colon that LSP documentSymbol adds for display. The original checker incorrectly expected that display colon. Its targeted correction test passed; this is **not** an original MCP native PASS.

A sparse checkout expansion pruned the ignored build directory before its original expanded receipts, raw protocol and checker snapshot were moved outside the worktree. The operator error is acknowledged. The original 13 PASS/3 FAIL observations are historical, incomplete-transcript observations only. Canonical receipts were not reconstructed and old native operations were not repeated.

Complete later numeric-control evidence and its matching executed checker snapshot survive at:

`C:/dev/lanes/phase4-tools-20261129/build/phase4-cmm-surviving-evidence`

- SHA256.sdn manifest: `3a9af39a81df07c6ff0c64661f4cc60c79ca2e08af8d3ca4eaed98f2dfeef949`.
- Read-only EVIDENCE_LOSS.sdn: `d765900e3a862c4468f2888f99c09c94374d1433d5275fb9c9f94ab81ce26b8f`.
- Executed numeric checker: `c2ce97c48ee4a8d9fe68c4b6e8267b518c7297abd16270de2c25730dd990f8e0`.

Six checker-only result-validation tests and one distinct corrected-label test passed. They do not qualify the source repair or any native artifact. Future acceptance must use newly built fixed artifacts with new identities.
