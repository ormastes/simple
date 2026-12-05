# The pure-Simple pixel differ takes over an hour per 4K page in interpreter mode

- **Status:** OPEN (P2) — perf, found 2026-12-01 on Linux aarch64 (NVIDIA GB10 host).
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
