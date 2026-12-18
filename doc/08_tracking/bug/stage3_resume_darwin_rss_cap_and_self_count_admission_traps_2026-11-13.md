# Stage-3 resume traps on macOS: hardcoded 6.5 GiB tree-RSS default + admission gate self-counts the invoking wrapper

- Status: fix-implemented-verification-pending (unit/contract verified 2026-11-26; live Darwin Stage-3 resume pending P4)
- Found: 2026-11-13
- Component: `scripts/bootstrap/resume-stage3-from-admitted.sh` (Darwin RSS
  default), stage-3 memory admission gate (process scan)
- Host: macOS aarch64, 24 GiB physical, bootstrap worktree
  `/private/tmp/boot-main-20261112`

## Trap 1 — `--resume-stage3-from-admitted` dies `rss-cap-exceeded` (exit 88) on the default cap

`resume-stage3-from-admitted.sh:893` defaults the whole-program stage-3
compiler build to a hardcoded tree cap:

```sh
*-*-apple-darwin*) : "${SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB:=6835937}"; export SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB ;;
```

The documented low-memory escape hatch (`SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`,
single-process build of the ~1651-module compiler closure) peaks at
~6.9–7.0 GiB RSS on this host — over the 6.5 GiB default. Two consecutive
resume lanes were killed at ~48 s into the parse phase:

```
status=rss-cap-exceeded  exit_status=88  max_rss_kib=6835937  peak_rss_kib=6921536
```

The kill presents as `shell=88 … class=shell-nonzero-exit`, indistinguishable
in the lane verdict from a frontend-policy error without reading
`stage3-native-build.log.rss.env`.

**Workaround:** export `SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=11534336`
(11 GiB; the lane admits explicit caps up to the resolved ceiling — 3/4 host
RAM ≈ 18.9 GiB here) before the resume.

**Fix direction:** the Darwin default should be derived from host RAM
(e.g. `max(6835937, host_kib/3)`) or at least bounded below by the observed
whole-program stage-3 working set; a static default under the documented
escape hatch's footprint refails on every 24 GiB-class host.

## Trap 2 — stage-3 admission gate counts the invoking wrapper as a concurrent bootstrap

The stage-3 memory-admission scan (`memory-admission.*.env`) refuses with
`concurrent heavy work (native=1 bootstrap=1)` when ANY process whose cmdline
mentions the bootstrap script is alive — including the wrapper that is
launching the lane itself:

```
process_2_kind=bootstrap
process_2_pid=94173
process_2_cmd=/bin/bash -c cd ... && sh scripts/bootstrap/bootstrap-from-scratch.sh --resume-stage3-from-admitted=...
concurrent_bootstrap_count=1
```

Launching the resume through `bash -c '… bootstrap-from-scratch.sh …'` (how
every CI wrapper and agent harness naturally invokes it) therefore always
self-refuses; the operator must route through a script file whose cmdline
does not contain the script path (e.g. `sh /tmp/run-stage3-resume.sh` with an
`exec` inside).

**Fix direction:** exclude the caller's own process group / session leader
from the concurrency scan, or match only processes whose cmdline names the
script AND whose ppid chain does not include the scanning process.

## Evidence

- Trap 1: `build/bootstrap/stage3-lane/logs/aarch64-apple-darwin/stage3-native-build.log.rss.env`
  (two independent `rss-cap-exceeded` records, peaks 6921536 / >6835937 KiB).
- Trap 2: `build/bootstrap/stage3-lane/stage3/aarch64-apple-darwin/memory-admission.94174.env`
  (self-wrapper counted as `kind=bootstrap`).
- Both traps burned ~1 h of lane time on 2026-11-13 before the resume
  proceeded with the workarounds above.


## Resolution Update (2026-11-26)

- **Trap 1 (Darwin RSS cap):** `bootstrap_stage3_memory_darwin_default_cap_kib` in `scripts/check/lib/bootstrap-stage3/memory-admission.shs` now computes `max(11534336, min(20971520, host_kib / 3))` from `sysctl -n hw.memsize` (falling back to `11534336` when unavailable), and `scripts/bootstrap/resume-stage3-from-admitted.sh` uses it when `SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB` is unset.
- **Trap 2 (non-Linux wrapper self-count):** Added `bootstrap_stage3_memory_posix_args_kind` in `scripts/check/lib/bootstrap-stage3/memory-admission.shs` so `-c` wrapper strings containing `scripts/bootstrap/bootstrap-from-scratch.sh` are ignored on Darwin/BSD just like Linux `/proc`, alongside ancestor PID exclusion (`bootstrap_stage3_memory_ancestors`).
- **Tests:** Updated `test/01_unit/scripts/bootstrap_stage3_darwin_rss_cap_contract_test.shs` (replacing stale `6835937`/`6835938` assertions and covering host scaling + wrapper filtering) and extended `test/01_unit/compiler/driver/bootstrap_stage3_resume_admission_prevention_spec.spl`.
- **Trap 2 hardening (2026-11-26):** Replaced `bootstrap_stage3_memory_posix_args_kind`'s `awk split` scanner with a quote-aware Perl `argv[0]`/`argv[1]` classifier (`perl -e '...' -- "$1"`) handling login shells (`-bash`/`-sh`/`-zsh`), `env`/`VAR=VAL` unwrapping, non-shell exclusion (`grep qemu-system-...` / `grep bootstrap-from-scratch.sh` -> `none`), `--command` & option-arg flags (`-o`/`+o`/`-O`/`+O`/`--rcfile`/`--init-file`), quoted paths with spaces, and `windows-cim` preservation. Extended `test/01_unit/scripts/bootstrap_stage3_darwin_rss_cap_contract_test.shs` with RED->GREEN coverage for all edge cases; `bug_db.sdn` updated to `fix-implemented-verification-pending` and resealed (live Darwin Stage-3 resume pending P4).

## 2026-12-12 macOS Lane A non-boot sweep

Host Apple M4 macOS 26.5 (Darwin 25.5.0), release/1.0.0 `996abc60f8e`: `sh test/01_unit/scripts/bootstrap_stage3_darwin_rss_cap_contract_test.shs` -> `PASS: Darwin Stage 3 RSS watchdog honors cap and inherited session` (rc=0). Not closed: remaining criterion is a live Darwin Stage-3 resume (`resume-stage3-from-admitted.sh`) under the new cap, which needs the Lane A producer.

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): Darwin macOS aarch64 Stage-3 resume cannot run on Windows host. Remains `verification_pending`.
