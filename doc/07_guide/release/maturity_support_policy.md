# Product Maturity and Support Policy

A release may only state what a receipt proves. A feature count is not maturity.

## Grades (per product x platform x backend)

| Grade | Evidence required |
|---|---|
| D0 | Requirement only |
| D1 | Source present, API/model exists |
| D2 | Behavior verified by unit/property specs |
| D3 | Real subsystem integration with persistent state and providers — **receipt required** |
| D4 | Usable workflow on designated interfaces, real input + render/audio/output evidence — **receipt required** |
| D5 | Production qualification: recovery, security, interop, performance, platform support, release artifacts (qualified product package) — **receipt required** |
| D6 | Competitive parity/superiority on an agreed reference workload suite — **receipt + competitive receipt required** |

Never average a grade across platforms or backends. A spec that passes on the
Rust seed interpreter is `seed_interp` evidence only: it does not qualify the
self-hosted binary, a native build, or any other platform.

## The claims file

`config/release/maturity_claims.sdn` names the required product families
(`required_products`) and lists each against every platform in
`config/ci_platform_tiers.sdn` (`maturity_claims`). A platform nobody has
evidence for is written as `unknown`: it is published as unknown, never
dropped and never shown as a successful placeholder.

## The gate

```bash
sh scripts/check/check-maturity-claims.shs              # judge HEAD
sh scripts/check/check-maturity-claims.shs --rev <sha>  # judge another commit
sh scripts/check/check-maturity-claims.shs --selftest   # 21 fixtures
```

It judges **committed content** (`git ls-tree` / `git show` of the rev), so a
sparse checkout gets the same verdict as a full clone; commit a receipt before
citing it. Fail-closed, last stdout line is the verdict: `PASS` exit 0 /
`FAIL` exit 1 / `ERROR — nothing was checked` exit 2. It FAILs on: a missing
required product or an unlisted one, an omitted or unlisted platform, a level
outside `D0..D6|unknown`, a duplicate (product, platform, backend), a claim
>= D3 without a receipt, a D6 without a competitive receipt, a receipt that is
not a regular file in the commit or is not a plain relative path
(`[A-Za-z0-9._/-]`, no absolute, empty, `.` or `..` component), and CRLF
lines. Receipt text never reaches a shell. The selftest runs before every scan
and is fatal. Wired as the advisory local-tier row `local-maturity-claims` in
`config/check/must_check_gates.sdn`.

## Raising a grade

1. Produce the evidence (spec verdict, integration receipt, packaged-artifact
   qualification, reference-workload benchmark) as a tracked file.
2. Edit the one row for that product x platform x backend and point `receipt`
   (and for D6 `competitive_receipt`) at it.
3. Run the gate. Lowering a grade when evidence regresses is mandatory, not optional.
