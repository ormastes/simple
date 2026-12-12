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
