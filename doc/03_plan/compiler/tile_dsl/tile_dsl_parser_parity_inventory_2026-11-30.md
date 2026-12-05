# STile (Simple Tile) parser parity inventory (TL0-E)

Lane TL0-E of `simple_tile_dsl_implementation_plan_2026-11-30.md`. Doc only.
Source of examples: `doc/05_design/compiler/simple_tile_dsl_2026-11-29.md` section 5.

## Method

Each example was written into a stand-alone `.spl` file (wrapped in a
`fn` where the design shows a bare statement) and run through
`simple.exe compile <file> -o <out>`, the Rust seed
(`Simple Language v1.0.0-rc.1`, 56,705,024 bytes, mtime 2026-11-30 05:29; a local bootstrap seed copy).
A "parses" verdict means the failure, if any, comes after parsing (semantic or
codegen stage). A parse error would be reported before semantic analysis.
`gpu` is not in scope in a stand-alone file, so semantic `undefined identifier:
gpu` is the expected stop and proves the parse succeeded.

## Inventory

| Section | Form | Seed result | Stop stage | Parses (seed) | Parses (self-host) |
|---|---|---|---|---|---|
| 5.2 | `val c = (a @ b).relu()` | codegen: `@` requires runtime library | codegen | yes | not measured |
| 5.3 | `@simd fn gemm_relu(... c: mut Matrix<f32>)` with `for t in gpu.tiles(c)` and `gpu.gemm(a, b, output: t)` | semantic: undefined `gpu` | semantic | yes | not measured |
| 5.3 | prose-only named arg `accumulate: gpu.DType.F32`, appended to the 5.3 `gpu.gemm(a, b, output: t, accumulate: ...)` call in a stand-alone fn | semantic: undefined `gpu` | semantic | yes | not measured |
| 5.4 | explicit tiles: `gpu.fragment<f32>(t.shape, fill: 0)`, `gpu.pipeline(0..a.cols, step: 32, stages: 3)`, multi-line `gpu.load(a.tile(...), memory: gpu.shared, pad: 0)` | semantic: undefined `gpu` | semantic | yes | not measured |
| 5.4 | `acc->mma(x, y)` as a stand-alone fn on a plain local (`var a = acc; a->mma(x, y)`); the full 5.4 kernel with `->` substituted stops at semantic `gpu` | compiled without error | none | yes (see note) | not measured |
| 5.6 | `acc.relu().cast<f16>(rounding: gpu.nearest_even)` | semantic: undefined `gpu` | semantic | yes | not measured |

Result: no section 5 form produces a parse error on the seed. The semantic stop fires
at the first `gpu` reference, so later forms are shown only to raise no parse
error; the AST shape they produce is NOT verified. Design section 9.1 (no new
production) is consistent with this but not proven by it.

## Gaps and notes

- Self-host column is "not measured": no pure-Simple full-CLI binary is
  deployed in this environment (`bin/release` and `bootstrap/stage*/` absent). Re-run the same six
  fixtures against it when one is deployed; any parse error there is a
  self-host parity defect to file, not a design change.
- `acc->mma(x, y)` is verified NOT to be functional update on this seed: with a
  class `Acc` whose `mma` returns a new `Acc`, `acc = acc.mma(2, 3)` yields 6
  but `acc->mma(2, 3)` yields 0 (reviewer repro). The seed accepts the tokens
  without implementing the R11 semantics; the design says general arrow-update
  parity is not yet implemented.
- Fixtures for the 5.3/5.4 rows were the full section 5 kernels (including
  `shape: (128, 128)`, `t.row`/`t.col`, `0..a.cols`).
- `c: mut Matrix<f32>` parses; the design (5.1) notes a parsed annotation is
  not enforcement. Enforcement is TL1-I / later lanes.
- `a @ b` reaches codegen and is rejected there (needs runtime library); the
  interpreter path was not exercised.
