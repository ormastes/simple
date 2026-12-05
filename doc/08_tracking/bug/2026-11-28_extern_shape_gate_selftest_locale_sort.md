# check-extern-return-shape.shs selftest depends on sort locale (2026-11-28)

Status **Verified on `release/1.0.0`**. The gate exports `LC_ALL=C` for its sort and awk commands. The `rt_vec` fixture covers shapes that differ only by case, and the `rt_nom` fixture uses byte order `Nom? | i64?`.

`sh scripts/check/check-extern-return-shape.shs --root .` printed
`selftest: clean fixture must PASS ...: CHANGED: rt_nom baseline {i64? | Nom?} now
{Nom? | i64?}` then `FAIL`, although the same selftest passed earlier in the session
(PR #12359). The shape set is built with `sort -t <tab> -k1,1 -k2,2 -u` (line ~131) and
`sort` elsewhere, none under `LC_ALL=C`. Under a locale-aware collation `i64?` sorts
before `Nom?`; under the C locale uppercase sorts first. The fixture baseline assumes one
order, so the gate result depends on the caller's locale (and can falsely FAIL or pass).

Fix: run every `sort` in the script (and the matching generator for the baseline) with
`LC_ALL=C`, and add a selftest fixture whose shapes differ only in case. Baseline file
ordering must then be regenerated with the same locale if any row changes.

## Verification (2026-11-30)

- The parent of fix `d271efda90b` failed its selftest under `LC_ALL=C` with `CHANGED: rt_nom`. A direct sort put `Nom?` first under `C` and `i64?` first under a generated `en_US.UTF-8` locale.
- The gate at release commit `d20c9d301cfe995dd7c3327254318d06e594bce1` passed all six selftest fixtures under caller locales `C`, `C.utf8`, and `en_US.UTF-8`.
- A full scan of that release commit under caller locale `C.utf8` checked 6,870 declarations. It matched all 44 baseline entries with zero new or stale entries.
