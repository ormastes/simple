# Stage 2 `run` lane has no binding for `rt_enum_discriminant`

**Filed:** 2026-12-15 (lane sub4-call-rss)
**Status:** verification_pending (P2) — fix landed in d627f885eb6; Stage 2 run blocked by `stage2_run_lane_unbound_rt_dict_contains_2026-12-15`

## Symptom

`interpreter_mut_param_copyout_spec.spl` cannot run on current release
Stage 2 binaries:

```
Runtime error in test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl:
Interpret error in test.01_unit.compiler.backend.interpreter_mut_param_copyout_spec:
unbound extern function: rt_enum_discriminant (no runtime binding) at :33:8
```

The location has no file name.

## Where it reproduces

Reproduced on the release control `stage2_relctl_a38e299` and on
`stage2_callrss_47b4bc59c473` (release `5ed626912be` plus the per-call
allocation fix). Both binaries are in `~/.claude/handover/sub4-20261213/`; the
release-control log is
`/tmp/claude-1000/s/195037147335/scratchpad/fable_review_callrss/copyout_spec.stage2_relctl_a38e299.log`.

The same spec passes 61/61 on the Rust seed.

## Cause (suspected)

The spec interprets compiler modules. `src/compiler/70.backend/backend/interpreter.spl:35`
declares `extern fn rt_enum_discriminant(value: HirExprKind) -> i64`; it has
been unchanged since `ae55a746719`. That is called through
`interp_enum_discriminant_raw` and its siblings. The Stage 2 backend
interpreter's extern dispatch (`interpreter_run_abi.spl`) has no arm for the
name. Under the owner rule (2026-12-04), an unbound extern raises an error
instead of returning nil.

## Fix direction

Bind `rt_enum_discriminant` in the backend interpreter's extern dispatch,
returning the variant index of a `Value.Enum`. Alternatively, have
`interp_enum_discriminant_raw` use a pure-Simple discriminant when it is being
interpreted.
