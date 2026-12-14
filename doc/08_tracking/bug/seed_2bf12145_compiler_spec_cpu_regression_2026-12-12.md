# Seed 2bf12145c3f runs compiler-loading specs 20-44% slower in CPU

**Filed:** 2026-12-12 (seed redeploy for todo 1213, Fable go/no-go review)
**Status:** open
**Area:** Rust seed (`src/compiler_rust`)

The seed was redeployed to `bin/local/simple` on 2026-12-12 (sha256
`54d7f96f51a6733b...`, seed rev `2bf12145c3f`, built at release `f5f29276668`,
features `vulkan,cuda`). The previous seed is kept as `bin/local/simple.prev-20261212`
(sha256 `c51f041049ac5486...`, seed rev `02c60c366cd`).

Alternating-order A/B, 8G cap, same source tree:

| spec | old | new |
|---|---|---|
| hello `run` (6 pairs) | 0.02-0.04 s, 23.3 MB | 0.02-0.03 s, 23.6 MB |
| `array_coverage` (3 each) | 10.2-11.8 s wall | 10.6-11.3 s wall |
| `compat_loader_local_reloc_target` (2 each) | 15.35 s user, 2.33 GB | 21.0-22.1 s user, 2.46 GB |
| `smf_cache_manager_cardinality` (2 each) | 2.97 s user | 3.55-3.65 s user |

Light specs are unchanged; specs that load the compiler are 20-44% slower in CPU and
about 6% heavier. Pass counts and warning output are identical, so this is cost,
not behaviour. Likely also slows bootstrap stages that run on the seed (unmeasured).

Measurement trap: some old-seed runs report ~1.5 s user / ~282 MB against 20-26 s
wall (work not accounted to the timed process); discard those rows.

Next: bisect `02c60c366cd..2bf12145c3f` over `src/compiler_rust` + `src/runtime`.
Unverified first guesses: the 2026-12-12 struct-copy, array-evidence and float-box
ownership commits. Rollback if needed: move `bin/local/simple.prev-20261212` (and
the matching `.seed-rev`/`.seed-features` backups) back.
