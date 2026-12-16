# `simple spy` — Sanitizer Sessions, Checked Interpreters & Concrete Replay

`simple spy` inspects raw trace streams (`profile`), manages stateful sanitizer sessions (`enable`, `status`, `findings`, `disable`), runs `.spl` programs inside the checked MIR and HIR interpreters (`run`), and orchestrates symbolic/concrete cross-track replay (`sklee`, `demo-joint`).

All commands emit **SDN** by default; pass `--format json` or `--format tui` for alternate views.

## Commands

### `simple spy run <file.spl>`

Compile (`AST -> HIR -> MIR`) and execute a `.spl` entrypoint inside the checked MIR interpreter (default, with selective `ExecIR` fast-path on unselected sibling functions) or the HIR tree-walking interpreter (`--engine hir`).

```bash
simple spy run app.spl --discover-tags
simple spy run app.spl --engine hir --entry target --arg 5 --expect-defect
simple spy run app.spl --session /tmp/spy-sess --profile prof.sdn --format json
# Standalone binary also accepts positional <file.spl>:
simple_spy run app.spl --discover-tags
```

Flags:
- `--engine mir|hir` — choose `MirInterpreter` (default) or HIR `InterpreterBackendImpl`.
- `--entry <fn>` — target function name (default `main`).
- `--arg <int>` — pass signed `i64` positional arguments to `--entry` (repeatable).
- `--profile <file.sdn>` — `simple.spy/sanitizer-v1` SDN profile (auto-discovered from `<session>/spy/profile.sdn` when omitted).
- `--session <dir>` — persist `<session>/evidence.spy.evd`, `<session>/run.spy.idx.sdn`, and `<session>/spy/status.sdn`.
- `--discover-tags` — scan `@sanitize(...)` and `@no_sanitize(..., reason: "...")` attributes directly from declarations.
- `--expect-defect` — exit `0` if at least one finding is emitted, else `1`.
- `--no-execir` — disable `ExecIR` sibling fast-path in `MirInterpreter`.
- `--format sdn|json|tui` — output format (`sdn` default).

### Stateful Session Verbs (`enable`, `status`, `findings`, `disable`)

```bash
simple spy enable --session /tmp/s1 --profile prof.sdn --request-id req-01
simple spy status --session /tmp/s1 --format tui
simple spy findings --session /tmp/s1
simple spy disable --session /tmp/s1
```

State is persisted under `<session>/spy/{control_state.sdn,profile.sdn,receipt.sdn,status.sdn}`. Retrying `enable` with the same `(--request-id, profile)` returns the committed receipt idempotently; a new `--request-id` advances `map_epoch` and `activation_epoch`.

### `simple spy sklee` & `simple spy demo-joint`

```bash
simple spy sklee run --profile bucket-small.sdn --out /tmp/sklee-out
simple spy sklee replay --file target.spl --witness /tmp/sklee-out/witnesses/0001.sklw --engine mir --session /tmp/rep-sess
simple spy demo-joint --out-dir /tmp/joint-out
```

`sklee replay --file` replays witness inputs through the checked interpreter and links `parent_analysis_id` + `witness_id` into `<session>/run.spy.idx.sdn`. `demo-joint` executes Track 1 pool reuse directly in `MirInterpreter` using `__spy_pool_{acquire,release,read}_v1`.

## Source Attributes

- `@sanitize(address, undefined)` — mark a function for checked execution under the listed closed-domain families (`address`, `undefined`, `memory`, `thread`, `leak`, `null`, `bounds`).
- `@no_sanitize(undefined, reason: "intentional wraparound")` — suppress the named family with a mandatory non-empty `reason:` audit string. Required language bounds checks remain active (`S23`).
- `@sklee("bucket-small")` — declare a symbolic analysis profile hint without eagerly loading solver plugins.

## Checked Domains in MIR & HIR Interpreters

- **Undefined (`BinOp` / `CheckedBinOp`):** pre-effect signed `i64` overflow (`+`, `-`, `*`, `-MIN/-1`), divide/modulo by zero, and out-of-range shifts (`<<`, `>>`).
- **Address (`Bounds` / `Pool` / `Gather`):** array/tuple/string out-of-bounds, pool stale-generation / out-of-bounds (`__spy_pool_*`), and MIR masked SIMD gather faults (`MirSimdGather`).
- **Memory (MIR):** pre-attach / uninitialized local reads (`Copy`, `Move`) when `strict_mode` or `pre_attach_unknown` is active.
