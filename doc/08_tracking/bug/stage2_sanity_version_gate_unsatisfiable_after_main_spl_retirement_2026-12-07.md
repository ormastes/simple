# Stage-2 admission sanity version gate unsatisfiable after bootstrap_main.spl retirement (blocks all P2 at tip)

> **RESOLVED upstream 2026-12-07 by `698e3262976`** ("fix(bootstrap): bind
> Stage 2/3 sanity --version format to the main.spl entry", landed 07:38 +0900
> while this lane's attempt 3 was running): the gate now expects exactly
> `Simple v${version_expected}`, matching the analysis below. This document is
> retained as the independent Windows repro/confirmation (the upstream fix
> cites CI run 47690283043; this lane hit the same wall in a real local
> P2 run at base `74661ef7a63`), for the secondary rc=124 timeout repro, and
> for the attempt history. Todo 929 stays open until a full P2→P3→P4 run
> completes on a tip that includes `698e3262976`.

Date: 2026-12-07
Found by: todo 929 lane (real Windows P2→P3→P4 build), worktree `C:/dev/keep/p234build` @ `74661ef7a63` (release/1.0.0 tip)
Severity: P1 — stage-2 admission is unsatisfiable by ANY correctly built stage-2 binary on ANY host at release tip; blocks todo 929 and todo 931, and every `--stop-after-stage2` bootstrap.

## Summary

`scripts/bootstrap/bootstrap-from-scratch.sh` stage-2 sanity requires the
candidate's `--version` output to equal the literal

```
simple-bootstrap <canonical-version>
```

(bootstrap-from-scratch.sh:3219-3222, `version_match_status` check). Since
commit `a6d7d7489b9` ("feat(bootstrap): retire src/app/cli/bootstrap_main.spl
(todo 932)", 2026-12-06 21:21 +0900) the stage-2 entry is
`src/app/cli/main.spl`, whose `--version` prints

```
Simple v<canonical-version>
```

(`src/app/cli/_CliMain/args_and_os_commands.spl:82`: `print "Simple v{v}"`).
The retirement commit updated the stage-2 sanity *negative* control (unknown
token probe) but did not update the *positive* version-brand comparison, and
no later commit touched bootstrap-from-scratch.sh. The gate is therefore
unsatisfiable: a correctly built stage-2 compiler is always rejected.

The sibling Phase-4 gate already expects the new brand —
`scripts/bootstrap/build-phase3-phase4.shs:1955` validates
`^Simple v[^[:space:]]+$` for the P4b internal-linker-gate binary — so the two
protected gates disagree about the same entry's identity.

## Repro

Any host, from a clean worktree at release tip ≥ a6d7d7489b9:

```sh
. scripts/setup/windows-gitbash-bootstrap-env.shs   # Windows; no-op elsewhere
sh scripts/bootstrap/phase2.shs --output=<out> --timeout-seconds=3600
```

The stage-2 native-build succeeds (Windows run: 1891 modules, 0 failed,
`Linked: <out>/stage2/x86_64-pc-windows-gnu/simple.exe (80157 KB)`), then
admission fails:

```
error: sanity FAIL - version mismatch: got 'Simple v1.0.0-rc.1', want 'simple-bootstrap 1.0.0-rc.1'
bootstrap-sanity-error: version_status=0 version_output=Simple v1.0.0-rc.1 unsupported_status=2 frontend_status=0 candidate_unchanged=true
error: Stage 2 bootstrap compiler sanity failed
  rejected Stage 2 binary preserved: <out>/stage2/x86_64-pc-windows-gnu/simple.exe.rejected
VERDICT — ABORTED: stage=stage2 exit=1 signal=none reason=stage2
```

Evidence fields: `version_status=0` (binary ran), `frontend_status=0`
(frontend smoke passed), `candidate_unchanged=true` — the only failing
sub-check is the brand literal.

Full run logs: `C:/dev/keep/sweep-logs/p234/p2-attempt2.log` (first failure
mode, see below) and the attempt-3 console log; sanity evidence under
`<out>/stage3/x86_64-pc-windows-gnu/stage2-sanity.env*`.

## Root cause

- `a6d7d7489b9` switched every protected-script stage-2/stage-3 entry from
  `src/app/cli/bootstrap_main.spl` to `src/app/cli/main.spl` and adjusted the
  sanity *negative* control ("probes an unknown token (rc 2, 'file not
  found:') because the main.spl CLI accepts run") — but the positive check at
  bootstrap-from-scratch.sh:3221 still compares against
  `"simple-bootstrap ${version_expected}"`.
- `git show a6d7d7489b9 -- scripts/bootstrap/bootstrap-from-scratch.sh | grep
  'version_match\|simple-bootstrap\|Simple v'` → no hits (check not updated).
- `git log a6d7d7489b9..74661ef7a63 -- scripts/bootstrap/bootstrap-from-scratch.sh`
  → empty (no follow-up fix).

## Proposed fix (requires the protected-script permission lane)

bootstrap-from-scratch.sh is hash-sealed
(`config/check/bootstrap_protected_scripts.sdn`, guarded by
`scripts/check/check-protected-bootstrap-user-permission.shs`), so this needs
an `allow-protected-bootstrap-change` PR. Minimal change at :3219-3222 —
accept the main.spl brand for the main.spl entry, keeping fail-closed
semantics (exact version equality is preserved either way):

```sh
  if [ "${version_expect_status}" -eq 0 ]; then
    case "${version}" in
      "simple-bootstrap ${version_expected}"|"Simple v${version_expected}")
        version_match_status=0 ;;
    esac
  fi
```

or derive the expected brand from the built entry the same way the P4b gate
does (`^Simple v` + version equality). The error message at :3320 should print
whichever brand set is accepted.

Note for the fix author: the surrounding comment ("Fail-closed: an
unreadable/empty VERSION ... is an ERROR") and the `simple-bootstrap
1.0.0-beta` history comment should be extended to record the entry/brand
switch so the next retirement does not reintroduce this class.

## Secondary finding (same lane): frontend smoke rc=124 under the 180 s default

Before the version gate is even reached, slow Windows hosts fail the sanity
frontend smoke with `candidate_frontend_smoke: p2_add-build failed (raw
rc=124)`: a 1-module native build exceeds the 180 s admission default
(host-config `sanity_build_timeout_seconds`). Setting
`COMPILER_BUILD_TIMEOUT_SECONDS=3600` (phase2.shs `--timeout-seconds=3600`)
clears it — attempt 2 failed with rc=124, attempt 3 with the raised budget
reached `frontend_status=0`. This matches the script's own warning and the
existing bug doc
`stage2_one_module_build_276s_vs_10s_first_object_2026-11-19.md`; recorded
here as a fresh Windows repro (1-module smoke > 180 s on a host with ~5 s
process spawn).

## Attempt history for the todo-929 lane (2026-12-06/07)

1. Attempt 1 (23:52): killed by the session harness (logging wrapper task
   timeout); the MSYS process tree collapsed ~15 min later during the
   post-pin `exec` re-entry. Infrastructure, not a build defect. The pinned
   snapshot `pinned-74661ef7a63b` completed and was reused by later attempts.
2. Attempt 2 (00:58): stage-2 built (1891 modules, 610 s); admission sanity
   failed with frontend smoke rc=124 (see secondary finding). Diagnosis-driven
   retry with `--timeout-seconds=3600`.
3. Attempt 3 (07:26): cargo skipped (seed reused, 0 s), stage-2 rebuilt from
   cache ("1 compiled, 1890 cached", 28.9 s), frontend smoke PASSED
   (`frontend_status=0`), admission rejected solely on the version-brand
   mismatch above. Retry budget exhausted; failure is a tree bug, not
   environmental.
