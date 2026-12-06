# Interpreted GPU-offload perf specs are 2.1-2.4x slower in absolute time (2026-12-01)

**Status:** open, cause not isolated. **Severity:** P3 (the ratchets are
ratios and did not move; `simple test` wall time of these specs doubled).

## Measurement

`simple test --no-session-daemon <spec>` (interpreter), GB10, per-frame
medians. "Then" is what the committed budget comments record for 2026-11-30 /
12-01 (seeds `8bbad247f3b46666` and `fde4833268c47bdf`, load ~6). "Now" is
2026-12-01, tree `6e99d96f116`, load 4.5-5, the unchanged pre-correction specs
(software without the readback checksum, one-shot GUI engine), one run each on
seed `966cc231b23a79b8`.

| lane | then | now |
|---|---|---|
| 2D 256x256 software | ~515 ms | 1263 ms |
| 2D vulkan | 69 permille (~36 ms) | 76 ms (60 permille) |
| 2D cuda | 53 permille (~27 ms) | 65 ms (51 permille) |
| GUI 152x84 software, one-shot engine | ~1.59 s | 3.77 s |
| GUI vulkan | 81 permille (~129 ms) | 296 ms (78 permille) |
| GUI cuda_vulkan | 77 permille (~122 ms) | 279 ms (73 permille) |

Seed `eece4cb598572b8f` (the deploy before #13241) gave the same absolute
level on the corrected specs earlier the same day (2D software 1.26 s with the
checksum, GUI software 3.5 s), so the #13241 seed is not the step.

## Not known

Whether the step is the seed (between `fde4833268c47bdf` and
`eece4cb598572b8f`), the tree, or the host. No A/B with the old seed on the
current tree was run. JIT absolute times did not show the same step (2D
software without checksum 0.45 ms in the 2026-12-01 sweep, 0.59-0.62 ms now).

## Addendum 2026-12-06 (lane p3-k2) — still blocked (needs GB10 measurement setup; unclaimed)

The isolation A/B is still undone and no lane has claimed it. Needed setup:
the **GB10 (aarch64) host**, idle (the 2026-12-01 numbers were taken at load
4.5-5), running `simple test --no-session-daemon` on the unchanged
pre-correction specs under both the current tree's seed and the pre-step seed
`fde4833268c47bdf` (with `8bbad247f3b46666` as the second reference), same GPU
perf lock and alternating order, to decide whether the 2.1-2.4x step is the
seed, the tree, or the host. This Windows lane cannot produce those numbers;
the perf lock and the reference seeds live on GB10.
