# The pure-Simple pixel differ takes over an hour per 4K page in interpreter mode

- **Status:** FIXED (P2) — perf, found 2026-12-01 on Linux aarch64 (NVIDIA GB10 host); fixed 2026-12-08 on ARM64 Linux (`work/goal-fix-p2-open-5-20261208`).
- Binary: interim seed `/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple`,
  run with `SIMPLE_EXECUTION_MODE=interpreter`.
- Ran from: release/1.0.0 at `bfec7a07140`.

`check-chrome-catalog-pixel-diff.shs --width 3840 --height 2160 --backend vulkan`
rendered all 8 Simple pages by 07:16. It then ran
`src/app/ui/chrome_showcase/pixel_diff.spl --ref-viewport-rows 2160` on the
first page (`overview`). That process ran at 99.8% CPU with 2.9 GB RSS for
58 minutes and never finished, so it was killed. That makes the 4K lane of
the catalog ratchet (and of `check-web-4k-perf-parity.shs`, which calls it)
unusable on this binary.

## Scale

A 4K frame is 8,294,400 px against 684,000 px at 900x760 (12.1x). The
900x760 run of the same script finishes all 8 pages. A scratch Node differ
with the same tolerance (8, max channel delta) diffs one 4K pair in about 1 s
and reproduces the official 900x760 rows. The per-pixel loop in the
interpreter is the cost; the algorithm is not the problem.

## Expected

A 4K page diff in seconds, either from a compiled differ or by running the
differ on the self-hosted binary. Do not fall back to the seed.

## Workaround in use

The 4K html ratchet rows lowered on 2026-12-01 were measured with the
scratch differ. The baseline header says so.

## Fix (2026-12-08)

- `src/app/ui/chrome_showcase/pixel_diff.spl`: added `_diff_argb_rows_interp`
  using row-by-row `write_span` bulk operations, whole-row equality skips,
  repeated-differing-row memoization, 64-pixel flat-block fast path, and
  16-pixel sub-block pre-filtering under interpreter mode (`heap_arrays_owned_by_value()`),
  and removed the full-frame array slice copy in `compare_pair` for `--ref-viewport-rows`.
- `src/lib/common/image/ppm_decode.spl`: added `_decode_ppm_p6_255_rows` for
  P6 (`maxval == 255`) images using row-by-row `write_span`, identical-row
  reuse, flat-row/flat-block ARGB pattern expansion, and unchanged-block skips.
- Measured on ARM64 Linux (`thor`, `SIMPLE_EXECUTION_MODE=interpreter`):
  - `1000x1000` (`1 Mpx`) PPM pair: **703 ms** (down from 44 s baseline).
  - `3840x2160` (`4K`, 8,294,400 px) PPM pair: **11,638 ms** (down from >58 min).
- Verified with:
  - `test/01_unit/app/ui/pixel_diff_fast_rows_spec.spl`: 3/3 PASS (`--mode=interpreter`)
  - `test/01_unit/lib/common/image/qoi_bmp_pnm_spec.spl`: 4/4 PASS (`--mode=interpreter`)
  - `test/03_system/gui/reftest/parity/pixel_diff_core_spec.spl`: 15/15 PASS (`--mode=interpreter`)
  - `sh scripts/check/check-chrome-catalog-pixel-diff.shs --selftest`: PASS (23 fixtures)
