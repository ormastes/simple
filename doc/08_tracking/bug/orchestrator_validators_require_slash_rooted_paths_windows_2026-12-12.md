# orchestration path validators require slash-rooted paths so 12 system specs fail on Windows

Status: OPEN (P2)
Date: 2026-12-12

## Symptom

Orchestrator validators accept only `/`-rooted paths, so Windows drive paths
are refused. Reported result: 12 system specs fail on Windows (spec list not
captured here).

## Known site

`dispatch_config_path_v1` in
`src/lib/nogc_sync_mut/orchestration/controller_dispatch_config_v1.spl` uses
`path.starts_with("/")`. Other orchestration modules do the same; some are
Linux-only by design, so each needs a check before changing.
`std.common.fs.host_path.host_path_is_absolute` is the host-aware predicate.

## 2026-12-13 Windows seed re-run (spec list: imports of the two changed modules, not the original 12, which were never listed)

The validators fix (6fcc1889dee) is in: `host_path_local_root_spec` passes 15/15
on Windows, including the six bad roots of the dispatch spec. The `starts_with("/")` hits left under
`src/lib/nogc_sync_mut/orchestration` are in Linux host modules, plus enrollment v2, which also accepts drive roots. Of the system specs importing the two
changed modules: preflight 5/5, workspace invocation 8/8, dispatch config 1/9,
local authority policy 3/5; agent task authority did not finish (killed near
900 s). Of the 8 dispatch config failures, 5 log `dispatch-root-not-private`,
one is a no-follow read `open failed` and two are bare `expected false to equal
true` assertions (not traced). The 2 policy failures log the matching owner-only
check
(`dispatch-root-not-private`, `local-policy-root-not-private`): it is proven by
POSIX mode bits and fails closed on Windows by design. Making them pass needs a
Windows ACL-backed private root, not a looser check. That the three other
dispatch failures share this cause is inferred, not shown.
