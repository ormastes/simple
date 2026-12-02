# Rank 4 Unicode, IO, time and wrapper-type compile attribution

Status: historical shared measurement; no file-level time or accepted optimization. Source inventory: `c8546cb04bd272aed0719d058b2072114ac8fb9a`.

The Phase 2 run `46301005723-r2`, `cache/phase2/default/hir/mir-queue-8312-0`, records four `PASS` receipts with `mir_done_ms=666152`, `obj_done_ms=691439` and HIR/dependency timestamps `-1`. These are one shared 25.287 s interval, not four independent per-file durations.

| Member | Source bytes | Retained object bytes |
|---|---:|---:|
| `src/lib/common/encoding/unicode_scalar.spl` | 2,793 | 5,013 (`650e3622...`) |
| `src/lib/common/io/types.spl` | 10,318 | 9,887 (`35ff5e20...`) |
| `src/lib/common/time_utils.spl` | 12,467 | 12,674 (`45695cbf...`) |
| `src/lib/common/types.spl` | 1,724 | no object path in receipt |

Object files are retained under `cache/phase2/s5d37f630cccd27a2aceb17658a595912`. The 27,574 aggregate object bytes are not a timing explanation. The wrapper-type member contains short classes and units, not a generated bulk implementation. Unicode decoding is bounded to four bytes and checks input widths, continuations, overlong forms and scalar range. Civil calendar arithmetic has some repeated arithmetic in the three component helpers, but folding them into a tuple-returning helper introduces representation/allocation and dead-component computation risks. None of these source observations establishes a cause of the shared compile interval. No source edit is authorized by the interval alone.

## Targeted replay

1. Reuse the same admitted producer, target, backend, exact prerequisite cache identity and worker recipe. Select one source per unit using the existing native file worker admission configuration. Do not time a full compiler rebuild or silently change backend. Preserve cold object miss versus warm object hit separately.
2. Enable `SIMPLE_COMPILER_PHASE_PROFILE=1` only for diagnostic attribution. Require actual identical HIR/MIR singleton source identity, completed object and nonnegative consistent boundaries. Historical shared receipts stay unranked as files. A `PASS` with empty object path must be classified separately as no-object, not zero-duration object emission.
3. Collect at least five paired independent native object-miss repetitions (warm prerequisite cache), interleave baseline and candidate, and keep the precise command, phase profile, artifact receipt, peak memory and process time. Measure an empty/no-object control for worker overhead. Report p50/p95 and no attribution if singleton receipts remain unavailable; do not assign shared elapsed by object size.
4. If the actual singleton profile identifies a heavy module, first inspect its phase/opcode counts, repeated lowering, generated methods and import edges before optimizing. Changes to arithmetic or decoder structure require output parity and explicit evidence of reduced compile work; repeated source text alone is insufficient. No bounds or scalar checks may be removed to obtain speed.

## Semantic gates (existing executable tests)

- `test/01_unit/lib/common/encoding/unicode_scalar_codec_spec.spl`: exact byte sequences at UTF-8 width boundaries, surrogates/out-of-range, bad leads, continuation and overlong sequences, negative and >255 input, extra/truncated bytes.
- `test/01_unit/lib/common/encoding/unicode_scalar_valid_spec.spl`, `test/01_unit/compiler/frontend/unicode_scalar_char_spec.spl`: scalar validity, native char conversion, error paths; do not change checked conversion to integer truncation.
- `test/01_unit/lib/common/time_utils/time_utils_spec.spl`, `test/01_unit/lib/common/time_utils_crosslang_spec.spl`: civil date/time arithmetic, negative epoch floor behavior, leap year, actual C oracle comparison. Preserve overflow and public invalid-month behavior; no algorithm changes without oracle evidence.
- IO types: preserve discriminants, `IoError` source chaining/predicates and signed seek offsets; use existing doctest controls and add candidate-specific modern SSpec tests if any IO representation changes. Wrapper newtypes/units: require distinct constructors, unit semantics and ABI parity, never collapse nominal types merely to eliminate an object.

No new test or compiler build is claimed as passing. Existing semantic gates already exercise the candidate risk areas, and there is no modified implementation to qualify yet. The admission blocker is missing source-attributed singleton timing. This bounded profile plan is the next evidence-producing action once the release runner is available.
