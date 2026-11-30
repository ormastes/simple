# Tile DSL parser parity inventory (TL0-E)

Lane TL0-E of `simple_tile_dsl_implementation_plan_2026-11-30.md`. Doc only.
Source of examples: `doc/05_design/compiler/simple_tile_dsl_2026-11-29.md` section 5.

## Method

Each example was written verbatim into a stand-alone `.spl` file (wrapped in a
`fn` where the design shows a bare statement) and run through
`simple.exe compile <file> -o <out>`, the Rust seed
(`Simple Language v1.0.0-rc.1`, `appmisc-bin/simple.exe`, 2026-11-30).
A "parses" verdict means the failure, if any, comes after parsing (semantic or
codegen stage). A parse error would be reported before semantic analysis.
`gpu` is not in scope in a stand-alone file, so semantic `undefined identifier:
gpu` is the expected stop and proves the parse succeeded.

## Inventory

| Section | Form | Seed result | Stop stage | Parses (seed) | Parses (self-host) |
|---|---|---|---|---|---|
| 5.2 | `val c = (a @ b).relu()` | codegen: `@` requires runtime library | codegen | yes | not measured |
| 5.3 | `@simd fn gemm_relu(... c: mut Matrix<f32>)` with `for t in gpu.tiles(c)` and `gpu.gemm(a, b, output: t)` | semantic: undefined `gpu` | semantic | yes | not measured |
| 5.3 | named arg `accumulate: gpu.DType.F32` | semantic: undefined `gpu` | semantic | yes | not measured |
| 5.4 | explicit tiles: `gpu.fragment<f32>(t.shape, fill: 0)`, `gpu.pipeline(0..a.cols, step: 32, stages: 3)`, multi-line `gpu.load(a.tile(...), memory: gpu.shared, pad: 0)` | semantic: undefined `gpu` | semantic | yes | not measured |
| 5.4 | `acc->mma(x, y)` (arrow-update) | compiled without error | none | yes (see note) | not measured |
| 5.6 | `acc.relu().cast<f16>(rounding: gpu.nearest_even)` | semantic: undefined `gpu` | semantic | yes | not measured |

Result: all section 5 forms get past the seed parser. No new grammar production
is needed, consistent with design section 9.1.

## Gaps and notes

- Self-host column is "not measured": no pure-Simple full-CLI binary is
  deployed in this environment (`bin/release` absent). Re-run the same six
  fixtures against it when one is deployed; any parse error there is a
  self-host parity defect to file, not a design change.
- `acc->mma(x, y)` parsing and compiling on the seed is not evidence of the
  design's functional-update semantics (`acc = acc.mma(x, y)`, design 5.4 and
  R11). Whether the seed lowers it that way, or as something else, is
  unverified; the design says general arrow-update parity is not yet
  implemented.
- `c: mut Matrix<f32>` parses; the design (5.1) notes a parsed annotation is
  not enforcement. Enforcement is TL1-I / later lanes.
- `a @ b` reaches codegen and is rejected there (needs runtime library); the
  interpreter path was not exercised.
