# BUG: README documents `| Pattern -> expr` match arms as "preferred", and the parser rejects them

- **id:** readme_arrow_match_arm_syntax_does_not_parse_2026-09-19
- **status:** FIXED 2026-11-12 — the old parser error was already fixed; the remaining defect was the README example (see Resolution)
- **severity:** P2 — a documented language form that does not exist; the only failing block in README.md's executable test surface
- **found:** 2026-09-19, by running the markdown doctest surface (`bin/simple test README.md`)

## Symptom

`README.md` presents an arrow form of `match` and calls it preferred:

```simple
# Preferred arrow syntax (shorter)
fn perimeter(s: Shape) -> f64:
    match s:
        | Circle(r) -> 2.0 * 3.14159 * r
        | Rectangle(w, h) -> 2.0 * (w + h)
        | Square(side) -> 4.0 * side
        | Triangle(a, b, c) -> a + b + c
```

It does not parse:

```
parse: Unexpected token: expected identifier, found Float(4.0)
```

Minimal repro — the `case` form above it compiles and runs; only the arrow form fails:

```simple
enum Shape:
    Circle(f64)
    Square(f64)

fn area_case(s: Shape) -> f64:          # parses, runs, returns 3.14159
    match s:
        case Circle(r):
            3.14159 * r * r
        case Square(side):
            side * side

fn area_arrow(s: Shape) -> f64:         # parse error
    match s:
        | Circle(r) -> 2.0 * 3.14159 * r
        | Square(side) -> 4.0 * side
```

The diagnostic points at the reason: after `->` the parser expects a **type
identifier**, as in a function signature's `-> f64`, not an expression. The
first arm is consumed as something signature-shaped and the failure surfaces on
the second arm's literal.

## How it was found, and what that says about the md test surface

This is the **only** failing block in README.md's doctest run:

```
SDoctest Results: 19 total, 18 passed, 1 failed, 0 skipped, 0 errors
```

Worth recording, because the markdown doctest lane is otherwise almost unused:
`config/sdoctest.sdn` puts `README.md`, `CLAUDE.md`, `doc/`, `examples/` and
`.claude/skills/` in scope — **1,632 fences across 299 files** — yet the full
test manifest registered `sdoctest_count=1`, and that one entry is
`test/01_unit/app/simple_lab/fixtures/hello_sdoctest.md`, a fixture that is not
in the configured scope at all.

The mechanism is in `discover_sdoctest_files`
(`src/lib/nogc_sync_mut/test_runner/sdoctest/discovery.spl:16`): when a CLI path
is given it discovers from **that path** and the configured sources are never
walked. So `bin/simple test test/01_unit` finds only markdown that happens to
live under `test/01_unit`, and the configured md corpus runs only when the path
argument points at it. Pointing it at `README.md` directly is what surfaced this
defect — 19 blocks executed where the scoped runs had executed none.

## Why this is recorded rather than "fixed" in the README

Deleting or rewriting the arrow example would make the test green while removing
the only evidence that the language is missing a form its own README calls
preferred. CLAUDE.md is explicit about this case:

> When a short, safe grammar or compact expression form fails, compiles too
> slowly, or forces a workaround, fix it or record a concrete bug/feature
> request instead of silently normalizing the workaround.

So the two honest options are to implement arrow match arms in the parser, or to
record the gap. Implementing new surface syntax is a feature change, not a
defect fix, and is not something to undertake unprompted inside a test-triage
pass — hence this record.

**Whoever picks this up decides one thing first:** is `| pattern -> expr`
intended to exist? If yes, the fix is in the match-arm parser (it must accept an
expression after `->`, not a type). If no, the README section must go, and this
record is the justification for removing it rather than a silent edit.

## Related

- `rt_file_stat_returns_size_on_interpret_lane_2026-09-19` — found in the same
  pass, also by exercising a surface nothing routinely runs.

## Resolution (2026-11-12)

The arrow arm form `| Pattern -> expr` is defined by
`doc/07_guide/quick_reference/syntax_quick_reference.md:849-880` and parses on
both the pinned seed and the self-hosted Stage 2 parser; the 2026-09-19
"expected identifier, found Float(4.0)" error no longer reproduces. The
remaining defect was the README example itself: `Triangle` is declared with two
fields (`base`, `height`) but the arrow arm bound three (`Triangle(a, b, c)`),
which Stage 2 rejects in HIR lowering ("enum pattern payload arity differs from
declared variant: .Triangle pattern has 3 slot(s), declaration has 2"). README.md
line 448 now reads `| Triangle(b, h) -> 0.5 * b * h`, matching the `case` arm.

Evidence (Stage 2 `build/bootstrap-fable-13/stage2/aarch64-unknown-linux-gnu/simple`,
sha256 `2fb9ecacbf41145f51aff32104978b39485ada4a07d06c8109c38c030a8a340c`,
`SIMPLE_BOOTSTRAP=1 native-build --backend=cranelift`): the corrected README block
(enum + `area` + `perimeter`) builds and prints, for `area(Triangle(3.0, 4.0))`,
`perimeter(Triangle(3.0, 4.0))`, `area(Square(3.0))`, `perimeter(Square(2.0))`,
`perimeter(Circle(1.0))`, `perimeter(Rectangle(2.0, 3.0))`:
`6.0 6.0 9.0 8.0 6.28318 10.0` (case and arrow Triangle arms agree). Literal-arm
and enum-payload arrow programs also build and print `one` / `8.0`.

## 2026-12-08 ARM64 Linux verification (A2-V8)

- **Status:** `fixed`
- `test/01_unit/compiler/frontend/match_pipe_arrow_arm_parse_spec.spl` (`--mode=interpreter`): 5/5 PASS.
- `test/01_unit/compiler/parser/pipe_arrow_match_arm_spec.spl` (`--mode=interpreter`): 7/7 PASS.
- `README.md` sdoctest (`--mode=interpreter`): 2/2 PASS.
- `bin/local/simple run` arrow-arm execution probe printed `8.0` (exit 0).

Regression spec: `test/01_unit/compiler/frontend/match_pipe_arrow_arm_parse_spec.spl`
(literal, guard, multi-binding payload, case control, syntax-error negative
control): pinned seed `test` reports 5 total, 5 passed, 0 failed.
