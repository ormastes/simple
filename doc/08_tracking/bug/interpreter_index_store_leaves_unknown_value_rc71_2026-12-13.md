# Interpreter index store leaves a non-integer slot on rc.71

- Status: fix-implemented-verification-pending
- Severity: P1
- Binary: rc.71 `simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe` (sha256 3cc67ee3...183f, source 8d226d6a95bd)

## Symptom
On rc.71, every index store (`xs[i] = v`) leaves the written slot as a non-integer, so
`{xs[0]}` prints `<unknown>` and `xs[0] + 1`, `xs[0] - 1` and `xs[0] <= n` fail with
"invalid operands for ...". The single-file repro (`SIMPLE_EXECUTION_MODE=interpret <rc71> run`) fails in three shapes:
a module global written in a function, a local array, and a top-level array (`var top: [i64] = [5]; top[0] = 9`).
Reads that follow no store are correct. Not limited to imported globals.
This explains the `ast_reset` `-` crash (`ast_generation_bump` writes `ast_gen_slot[0]`). The `<=` crash in
test_db_lane_main and the `>=` crash on #16825's `1 + 1` spec probably have the same cause; their code was not checked.

## Likely fix (avoidance, not a root-cause fix)
At 8d226d6a95bd the Index arm of `assign_compound_place` (`interpreter_places.spl:212-218`)
rebuilt the array with `updated = updated.push(if ei == i: ival else: elements[ei])`. That source is
valid: `x = x.push(...)` is an ordinary value-semantics idiom (e.g. `byl_backend.spl:20-22`). So the
defect is most likely a native-codegen miscompile of that loop, probably the inline `if/else` call argument.
Commit 7f051abec475 (an RSS change, not aimed at this bug) replaced the loop with a direct
`updated[idx] = assigned` and so stops using the broken pattern. FIV here means only that this path is avoided.
The underlying codegen miscompile is still open and needs its own bug row, filed once it is reduced.

## Verification status
Repro + prevention spec: `test/01_unit/compiler/70.backend/interpreter_index_store_value_spec.spl` (10 cases).
No assertion has run yet (no TestRunId). Neither binary can run it: the seed cannot parse current HEAD compiler source
(`required_field_init_v1.spl:135`), and rc.71 carries the defect. rc.75 (c6a67125) is a stage3 binary with no `run`
and does not contain 7f051abec475. Expected green: the first full-CLI rc built after 7f051abec475.
The other route is to fix the seed parse gap and run the spec on the seed.
