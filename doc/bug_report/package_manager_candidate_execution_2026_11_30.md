# Package-manager execution and manual-generation blockers

Status: OPEN; candidate diagnostics only, 2026-11-30.

Candidate: `D:/t/p4-msvc-rc/release/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe`.
Adjacent `PROVENANCE.sdn` declares Phase 4 full CLI, source `8d226d6a95b`.
Its verified SHA-256 is
`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`.
No separate admission receipt was established. These observations do not
qualify a release or prove SSpec assertions passed.

## Changed-source admission prevents focused tests

From `D:/dev/simple-package-registry-20261130`, with `SIMPLE_LIB` set to
the worktree's `src` and `SIMPLE_CACHE_DIR` to
`build/pkg-lock-diagnostic-cache`, one invocation of the candidate ran:

```text
test test/01_unit/app/pkg/lock_replay_spec.spl --mode=interpreter
```

After approximately 80 seconds and an observed 1.57 GB working set, it exited 1:
`SCV-E-ADMISSION: snapshot-index-drift:src/app/pkg/install.spl`.
No test assertion executed. Do not bypass the admission check or retry the
unchanged candidate. Supply a current-source admitted runtime or the documented
compatible diagnostic projection, then execute the focused changed-source tests.

## Docgen help performs broad source work

The same candidate's `spipe-docgen --help`, with a separate cache at
`build/package-manual-diagnostic/cache`, expanded a 2,069-file closure and loaded
2,844 sources. At 34,311 ms parsing had reached 328/2,069. The owning lane
stopped only its own process after this bounded observation; exit 1, no help,
manual, capture, or maintenance verdict. This is a startup-path defect, not a
measured installer result or an SSpec assertion failure.

Expected repair: cached native help dispatch must avoid full analysis and
return useful help promptly; actual docgen must run the selected scenarios and
retain execution evidence. Reproduce once after a relevant implementation or
runtime change; record wall time, source work and peak RSS separately from test
outcomes. The authored package manual remains `AUTHORED_UNRUN`.
