# Diagnosis 04 — D:/wb copied bootstrap caches lost between runs (environmental)

Date: 2026-12-22 (lane wb2), pre-run state check ~03:15 KST.

## Observation

The follow-up recipe in `win_bootstrap_2026-12-21/README.md` expected the
short-root checkout `D:/wb` to still hold the copied bootstrap caches under
`.simple/storage/` (P1 seed generation `af2d14425a...-432b8ec...` and the
stage2 native cache), so that the 2026-12-22 run could reuse them (~5 min to
P2 admission after sealing only prior-attempt dirs per diagnosis_03).

On 2026-12-22 03:15 KST:

```
$ ls /d/wb/.simple/storage/
ls: cannot access '/d/wb/.simple/': No such file or directory
```

The entire `.simple/` directory was absent. `find /d/wb/build -maxdepth 5` found
no `*prior-attempt-*`, `*native-cache*`, or seed-generation directories either;
only the pinned source archive `build/bootstrap/pinned-src/pinned-11b7b533d0ef`
from the 2026-12-21 run remained. No other cache location exists on D:
(`ls -d /d/*cache* /d/*storage*` finds nothing).

## Impact

- Cache-reuse path (diagnosis_03 retry plan) was **unavailable**; the 2026-12-22
  run had to re-freeze P1 from scratch (~18 min) before P2 (~30 min).
- Seal step of the recipe (seal prior-attempt cache dirs read-only) was moot —
  there was nothing to seal and nothing that could be broken by a full-tree
  seal mistake.

## Classification

Environmental / host hygiene (something between 2026-12-21 20:38 and
2026-12-22 03:15 removed `.simple/` under D:/wb — e.g. a cleanup pass or an
`git clean`-style wipe of ignored files). Not a product defect; no source
change indicated. Recommended hygiene: keep the only copy of sealed bootstrap
caches on the build host outside any checkout that may be cleaned, or commit
receipt digests immediately after each run.
