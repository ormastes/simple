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

## Fresh inventory still times out before assertions

A subsequent diagnostic used the documented current-source refresh route,
after freezing all `src/` and `test/` edits. A fresh process cleared inherited
SCV snapshot bindings, set `SIMPLE_SCV_INVENTORY_COLD_INIT=1` and
`SIMPLE_PACKAGE_INDEX_COLD_INIT=1`, and ran:

```text
test test/01_unit/app/pkg --mode=interpreter
```

The isolated evidence directory is `build/pkg-current-admission-diagnostic/`:
`execution.txt`, `source-files.sha256`, `stdout.log`, and `stderr.log`.
The starting HEAD was `ba2c0c1ef9c4740470646220904b542ec438eb39`; the nine
changed/untracked source/test files had combined manifest fingerprint
`3fd0c37c50beecfaabad44e9c8aa6676f8b91d710491630d76e9a1cc12c3d044`,
unchanged at termination. This refresh was supported by the candidate source;
it did not disable admission or substitute a seed.

The 103,878-path scan completed with 48,278 inventory events. Five full decode
pass starts were observed. After 180 seconds the owning process was stopped;
123.828 CPU seconds were recorded, with a sampled working set above 2.2 GB
(not a measured peak). The runner discovered five test files and routed the
first to its child interpreter, but emitted no spec verdict or executed-count
line. Parent and descendants were confirmed absent afterward.

Result: **TIMEOUT, no assertion evidence**. The interpreter also warned that
the inherited MC/DC mode was not instrumented and that the Windows resource
monitor was unsupported. No coverage result is claimed. Repair repeated
inventory decoding/startup or supply a qualified current-source execution route
before another run; do not repeat this unchanged command.

Expected repair: cached native help dispatch must avoid full analysis and
return useful help promptly; actual docgen must run the selected scenarios and
retain execution evidence. Reproduce once after a relevant implementation or
runtime change; record wall time, source work and peak RSS separately from test
outcomes. The authored package manual remains `AUTHORED_UNRUN`.
