# WSL distro inherits the Windows host's config/host/<hostname>.sdn

- **ID:** `host_env_wsl_inherits_windows_host_config_2026-12-17`
- **Severity:** P2. Breaks Linux bootstrap inside a WSL distro on any Windows
  host that has a tracked per-host file.
- **Status:** fixed-in-unit-and-shell-verified (full WSL bootstrap pending). The
  shell loader (`scripts/setup/host-env.shs`) is fixed and verified in WSL, and
  the pure-Simple twin reader (`src/lib/nogc_sync_mut/host_limits.spl`) plus its
  unit spec (`test/01_unit/lib/nogc_sync_mut/host_limits_spec.spl`) are fixed
  and passing. Full WSL bootstrap verification remains open.
- **Where:** `scripts/setup/host-env.shs` `host_env_load`;
  `src/lib/nogc_sync_mut/host_limits.spl` `host_limits_platform_os`,
  `host_limits_machine_doc_for_os`, `host_limits_machine_doc`.

## Symptom

The WSL distro `simple-crt-check-20261212` reports the same hostname as its
Windows host, `DESKTOP-VMF96U6`. `host_env_load` looks up
`config/host/<hostname>.sdn` and applies it when the file's `hostname:` field
matches, which it does, so Linux bootstrap in WSL silently picked up the
Windows-only knobs of `config/host/DESKTOP-VMF96U6.sdn`: `stage3_tree_rss_cap_kib`
44 GiB, `stage3_threads` 8, `stage3_file_workers` 0, `frontend_cache` off,
`mem_reserve_free_mib` 2048, Windows PATH entries and LLVM root.

Observed 2026-12-17: `bootstrap-from-scratch.sh` in WSL aborted at Stage 2 with

```
error: stage3_file_workers=0 (host-config) selects the phased HIR/MIR route, which is debug-only
```

(`scripts/bootstrap/bootstrap-jobs.shs` `bootstrap_select_stage3_file_workers`).

## Root cause

The legacy per-host file is keyed and validated only on hostname. Hostname is
not unique across OSes on one machine: WSL copies the Windows computer name by
default. The file already declares its OS in `platform:` (`windows-msvc`,
`windows-mingw`), but nothing read it.

## Fix

`host_env_load` reads `platform:`, maps it to an OS family (`windows*` ->
windows, `linux*`, `macos*`/`darwin*`, `freebsd*`, `simpleos*`) and compares it
with the running OS (`host_os` from `scripts/lib/host.shs`, with
`SIMPLE_HOST_OS` ignored because it is itself a host-config key). On a mismatch
it prints

```
host-env: skipping <file> -- its platform "windows-msvc" is windows but this process runs on linux; treating this host as unconfigured
```

and returns 0 with nothing exported. `SIMPLE_HOST_ENV_FILE` stays unset, so the
host-config "host" layer is skipped as well. That is the same as a host with
no config. An unknown or absent `platform:` is not checked, so existing
behaviour is unchanged.

`scripts/bootstrap/lib/tree-rss-policy.shs` `bootstrap_tree_rss_knob` captures
`host-env.shs --get` with `2>&1` and took the last line as the value. On an
unset key that last line was the new skip note, so every tree-RSS knob refused
in WSL. It now also drops `^host-env: ` lines. Confirmed in WSL: without that
filter, `tree_rss_host_pct` refuses with the note as its value; with it, the
knob resolves `60 (default)`.

The pure-Simple twin (`src/lib/nogc_sync_mut/host_limits.spl`) now applies the
same check: `host_limits_platform_os` mirrors `host_env_platform_os`,
`host_limits_machine_doc_for_os` validates both `hostname:` and `platform:`
against the running OS (skipping when `cfg_os != ""` and `running_os` is
non-empty and not `"unknown"` and `cfg_os != running_os`), and
`host_limits_machine_doc` delegates to `host_limits_machine_doc_for_os` using
`host_os()` from `std.nogc_sync_mut.io_runtime` (zero subprocesses, ignores
`SIMPLE_HOST_OS`).

## Verification

- `sh scripts/setup/host-env.shs --selftest`: 12 passed, 0 failed on Windows
  Git Bash and in WSL. That includes the new fixture (b2): a windows-msvc file
  is not applied on a Linux uname, and the same file still applies on a MINGW
  uname. A mutation that blanks the running-OS probe fails (b2).
- In WSL, `host-env.shs --get stage3_file_workers` / `stage3_tree_rss_cap_kib` /
  `frontend_cache` return empty with the skip note.
  `bootstrap_select_stage3_file_workers` resolves `1 (config)`.
- On Windows the file still applies: `--get stage3_file_workers` -> `1`.
- `scripts/bootstrap/tests/host-config-matrix-shard-knobs-test.shs`: 39 checks
  pass. `posix-verification-file-worker-policy-test.shs` passes in WSL, and
  `windows-verification-file-worker-policy-test.shs` passes on Windows.
- `test/01_unit/lib/nogc_sync_mut/host_limits_spec.spl` (interpreter mode):
  12 passed, 0 failed (`host_limits_platform_os`,
  `host_limits_machine_doc_for_os`, and `host_limits_machine_doc`).
- `sh scripts/setup/host-env.shs --selftest`: 12 passed, 0 failed on Windows
  Git Bash; `sh scripts/audit/direct-env-runtime-guard.shs --working`:
  `STATUS: PASS`.

## Open

- No full WSL bootstrap has been run on the fix yet.

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `host-env.shs --selftest` (12/12 PASS) and `host-config-matrix-shard-knobs-test.shs` (39/39 PASS); `host_limits_spec.spl` fails on `rc.71` (`.upper()` missing). Sharded in BugDB; remains `verification_pending` awaiting full WSL bootstrap.
