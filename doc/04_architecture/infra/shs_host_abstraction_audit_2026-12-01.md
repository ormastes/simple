# .shs Host-Abstraction Audit (2026-12-01)

Scope: worktree `C:/dev/wt/shshost-1` (sparse checkout of `origin/release/1.0.0`:
`scripts/`, `config/`, `.spipe/`, `doc/`, `tools/counterpart`, `test/helpers`).
Read-only audit; no `.shs` edited. Raw hit files and the full per-file ranking
live in the scratchpad (`audit/c_<construct>.txt`, `audit/perfile_rank.tsv`).

Owner goal: Windows (Git-Bash/MSYS), Linux, macOS, FreeBSD and SimpleOS run the
SAME `.shs` scripts; host differences go behind ONE sourced POSIX-sh library.

## 0. Key counts

| population | count |
|---|---|
| `.shs` files in scope (excl. `.spipe/spipe` submodule, 12 files) | 2878 (`scripts/` 2873, `config/` 5) |
| of which `scripts/bootstrap/**` (bootstrap lane) | 303 |
| files with >= 1 host-specific construct (excl. `mktemp`, `kill -0`, `date`, hashes) | 790 (658 non-bootstrap, 132 bootstrap) |
| construct hits in those files | 3655 (2933 non-bootstrap, 722 bootstrap) |
| files with >= 4 distinct constructs (the "real" offenders, table in section 1) | 106 (78 non-bootstrap, 28 bootstrap) |
| per-host duplicate `.shs` families (TASK 1a) | 8 name families, 5 of them genuine host twins |
| `.ps1/.cmd/.bat` files | 78 (17 are twins of a same-named `.shs`, 61 standalone) |

### 0.1 Inline host branching per construct (TASK 1b)

Counts are `hits / files` over all in-scope `.shs`; "nb" = hits outside
`scripts/bootstrap/**`. Patterns are regex greps (`audit/scan.sh`, `audit/split.sh`).

| construct | hits | files | nb hits | note |
|---|---|---|---|---|
| `uname -s` (incl. `$(uname)`) | 538 | 367 | 448 | host_os |
| `uname -m` / `uname -p` | 152 | 116 | 140 | host_arch |
| `case ... MINGW*\|MSYS*\|CYGWIN*` | 223 | 167 | 154 | host_os |
| `$MSYSTEM` | 21 | 14 | 17 | host_os + Windows ABI (see 2.4) |
| `$OSTYPE` | 16 | 6 | 16 | host_os (bash-only variable; dash/FreeBSD sh unset) |
| `cygpath -w/-m` (to native; `-m` 89/41, `-w` 69/31) | 158 | 68 | 138 | host_path_native |
| `cygpath -u` (to posix) | 60 | 29 | 44 | host_path_posix |
| `command -v cygpath` probe | 68 | 43 | 64 | folded into the two above |
| `/proc/<pid>`, `/proc/self` | 146 | 46 | 124 | host_proc_list / host_kill_pid |
| `/proc/<pid>/winpid` | 13 | 8 | 7 | host_kill_pid (MSYS pid vs native pid) |
| `/proc/meminfo`, `/proc/cpuinfo`, `/proc/loadavg` | 90 | 53 | 64 | host_ncpu / host_mem_* |
| `sysctl` (any) | 59 | 24 | 41 | host_ncpu / host_mem_* |
| `hw.ncpu` / `hw.logicalcpu` | 10 | 8 | 7 | host_ncpu |
| `nproc` | 64 | 25 | 44 | host_ncpu |
| `MemTotal` / `hw.memsize` / `hw.physmem` | 28 | 17 | 15 | host_mem_total |
| `MemAvailable` / `MemFree` | 21 | 19 | 8 | host_mem_free |
| `stat -c` (GNU), all formats | 167 | 103 | 159 | |
| `stat -c %Y` (mtime) | 28 | 26 | 26 | host_stat_mtime |
| `stat -c %s` (size) | 77 | 46 | 77 | host_stat_size |
| `stat -f` (BSD), all formats | 90 | 52 | 84 | |
| `stat -f %m` (mtime) | 26 | 21 | 24 | host_stat_mtime |
| `stat -f %z` (size) | 8 | 6 | 8 | host_stat_size |
| `sed -i` | 33 | 18 | 31 | host_sed_inplace (GNU `-i` vs BSD `-i ''`) |
| `readlink -f` / `-m` | 155 | 90 | 154 | host_readlink_f (absent on macOS bash 3.2 era) |
| `ln -s` | 136 | 78 | 115 | host_symlink |
| `mklink` | 11 | 4 | 10 | host_symlink |
| `junction` | 68 | 13 | 62 | host_symlink |
| `.exe` conditional suffix logic | 289 | 143 | 210 | host_exe_suffix |
| `.exe` literal in paths (`simple.exe`, `clang.exe`) | 901 | 229 | 674 | host_exe_suffix (mechanical) |
| `taskkill` | 6 | 5 | 4 | host_kill_pid |
| `tasklist` | 7 | 4 | 3 | host_proc_list |
| `powershell` / `pwsh` invocations | 77 | 42 | 47 | mostly Windows-only lanes; host_unsupported elsewhere |
| `ps -e/-o/...` | 84 | 39 | 68 | host_proc_list |
| `pgrep` / `pkill` | 62 | 34 | 62 | host_proc_list / host_kill_pid |
| `kill -0` liveness probe | 240 | 115 | 217 | POSIX; only the MSYS-vs-native-pid case needs host_kill_pid |
| `date -d` / `date -r` (GNU vs BSD) | 15 | 9 | 15 | NOT in v1 (below threshold; tracked follow-up) |
| `mktemp` (all) | 1822 | 1217 | 1640 | POSIX-enough: bare `mktemp -d` works on GNU/macOS/FreeBSD>=13; NOT wrapped (YAGNI) |
| `sha256sum` / `shasum -a 256` | 1836 | 563 | 1596 | macOS has no `sha256sum`; see 2.5 (owner decision) |
| `timeout N` (GNU coreutils) | 456 | 271 | 431 | absent on stock macOS; v2 candidate `host_timeout` (2.6) |

Top offenders (non-bootstrap, by distinct constructs; full list in section 1):
`scripts/check/lib/bootstrap-stage3/authority.shs` (17 constructs / 188 hits — bootstrap-adjacent lib),
`scripts/check/lib/bootstrap-stage3/memory-admission.shs` (9/46), `scripts/check/stage2-build-watchdog.shs` (8/20),
`scripts/check/check-freebsd-bootstrap-qemu.shs` (8/17), `scripts/check/check-push-must-pass.shs` (7/19),
`scripts/setup/host-env.shs` (7/16), `scripts/setup/update-host-config.shs` (7/11),
`scripts/setup/materialize-symlinks-windows.shs` (6/69).

### 0.2 Per-host duplicate scripts (TASK 1a)

Name families with an OS token in the basename (360 files match the token
regex; most are SimpleOS/sosix *target* lanes, not host copies). Families with
two or more host variants of one basename:

| family | members | verdict |
|---|---|---|
| `<os>-gui-run` | `scripts/gui/linux-gui-run.shs`, `scripts/gui/macos-gui-run.shs` | genuine host twins -> merge on host_os |
| `install-<os>-phase23-llvm23` | `scripts/setup/install-linux-phase23-llvm23.shs`, `install-macos-phase23-llvm23.shs` | genuine host twins -> merge |
| `pin-<os>-phase23-llvm23` | `scripts/check/pin-linux-phase23-llvm23.shs`, `pin-macos-phase23-llvm23.shs` | genuine host twins -> merge |
| `run-<os>-phase2-tests` | `scripts/bootstrap/run-freebsd-phase2-tests.shs`, `run-linux-phase2-tests.shs` | host twins, bootstrap lane |
| `check-<os>-phase2-test-runner-contract` | `scripts/check/check-freebsd-...`, `check-linux-...` | host twins -> merge |
| `check-<os>-bootstrap-qemu` | `check-simpleos-...`, `check-freebsd-...`, `check-freebsd-riscv64-...`, `check-linux-riscv64-...` | GUEST lanes (different images/firmware) — keep separate, but their HOST branching still migrates |
| `check-bootstrap-path-matrix-<os>` | `...-simpleos.shs`, `...-windows.shs` | target matrices — keep |
| `.ps1/.cmd/.bat` twins | 17 (listed in section 3.3) | see 3.3 |

### 0.3 Existing helpers (TASK 1c)

| helper | functions | sourced by | assessment |
|---|---|---|---|
| `scripts/lib/host-executable.shs` | `simple_host_family [uname]`, `simple_exe_suffix`, `simple_default_platform_triple`, `simple_executable_format`, `simple_host_executable_compatible`, `simple_resolve_host_executable`, `simple_native_exec_path` | 6 | closest match: already family-based with an injectable uname argument and `SIMPLE_HOST_RESOLVER_FIXTURE_MODE`. Names are `simple_*`; keys Windows ABI off `MSYSTEM` (contradicts platform-detect, see 2.4). |
| `scripts/setup/platform-detect.shs` | none — sets `PLATFORM_OS/ARCH/TRIPLE/ABI/RUST_TRIPLE` globals on source | 17 | side-effecting globals; honours `SIMPLE_TARGET_OS` (a *target* override, must not leak into host detection). Single source of truth for Windows ABI default = gnu. |
| `scripts/check/lib/stage-binary-platform.shs` | `artifact_format`, `host_native_format`, `host_triple` | 1 | owns the bare name `host_triple` and hardcodes `-msvc` for Windows (wrong per CLAUDE.md / platform-detect). |
| `scripts/check/lib/portable-symlink-mode.shs` | `portable_symlink_mode_enable` (auto-runs on source) | 0 | sets `MSYS=winsymlinks:nativestrict`; dead but correct — becomes the body of `host_symlink` on Windows. |
| `scripts/check/lib/portable-process-lock.shs` | `portable_lock_*` (25 fns), notably `portable_lock_pid_alive` (kill -0 + `/proc/<pid>/winpid` + `tasklist`) | 6 | pid liveness is the only host-specific part — becomes `host_kill_pid PID 0`. Lock logic stays. |
| `scripts/setup/host-limits.shs` | `hl_cpus` (getconf/nproc/sysctl), `hl_mem_mib` (meminfo/hw.memsize) | invoked as a command (`sh ... --env`), 15 callers via `host_env`/`host-limits` | `hl_cpus`/`hl_mem_mib` become `host_ncpu`/`host_mem_total`. |
| `scripts/setup/host-env.shs` | host *config* (hostname -> `config/host/<hostname>.sdn`), not host *OS* | many | keep; it is a different axis (per-machine config). |
| `scripts/setup/release-platform.shs` | `simple_release_platform_dir` | 2 | consumer of host_os/host_arch. |

SimpleOS detection today: `uname -s` matched against `SimpleOS*` in
`scripts/setup/platform-detect.shs:12` and `scripts/lib/host-executable.shs:11`;
`PLATFORM_TRIPLE=<arch>-unknown-simpleos`. No guide under `doc/07_guide/os/` or
script under `scripts/os/` documents what the SimpleOS guest shell's `uname -s`
actually prints (or that `uname` exists there). That contract is UNVERIFIED, so
`host_os` honours an explicit `SIMPLE_HOST_OS` first (section 2.2) and fails
closed when `uname` is absent.

## 1. Table: script | host-specific constructs (file:line) | proposed host-lib function

Files with >= 4 distinct constructs. Each cell lists `construct@firstline`
(first occurrence; all occurrences are in `audit/c_<construct>.txt`).
Rows under `scripts/check/lib/bootstrap-stage3/**` and `check-bootstrap-*` are
bootstrap-adjacent and scheduled with the bootstrap lane (batch 8/9).

| script | host-specific constructs (file:line) | proposed host-lib function |
|---|---|---|
| `scripts/check/lib/bootstrap-stage3/authority.shs` | uname:274, msystem:1207, cygpath:1031, case_mingw:1024, proc:262, sysctl:576, stat_c:786, stat_f:787, readlink_f:31, nproc:576, hw_ncpu:576, ln_s:5064, mklink:5047, exe_suffix:717, wmic_taskkill:6213, meminfo:6962, ps_list:362 | host_os/host_arch, host_os (abi via platform-detect), host_path_native/host_path_posix, host_os, host_proc_list/host_ncpu/host_mem_free, host_ncpu/host_mem_free, host_stat_mtime/host_stat_size, host_readlink_f, host_ncpu, host_symlink, host_exe_suffix, host_kill_pid/host_unsupported, host_mem_free, host_proc_list |
| `scripts/check/lib/bootstrap-stage3/memory-admission.shs` | uname:604, cygpath:701, case_mingw:691, proc:417, sysctl:119, exe_suffix:221, wmic_taskkill:709, meminfo:119, ps_list:325 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_proc_list/host_ncpu/host_mem_free, host_ncpu/host_mem_free, host_exe_suffix, host_kill_pid/host_unsupported, host_mem_free, host_proc_list |
| `scripts/check/stage2-build-watchdog.shs` | uname:52, cygpath:168, case_mingw:53, proc:48, nproc:300, exe_suffix:174, wmic_taskkill:174, meminfo:179 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_proc_list/host_ncpu/host_mem_free, host_ncpu, host_exe_suffix, host_kill_pid/host_unsupported, host_mem_free |
| `scripts/check/check-freebsd-bootstrap-qemu.shs` | uname:7, sysctl:1272, stat_c:732, stat_f:732, sed_i:901, hw_ncpu:1272, meminfo:1274, ps_list:625 | host_os/host_arch, host_ncpu/host_mem_free, host_stat_mtime/host_stat_size, host_sed_inplace, host_ncpu, host_mem_free, host_proc_list |
| `scripts/check/check-push-must-pass.shs` | uname:34, case_mingw:35, proc:38, sysctl:42, nproc:30, mklink:1379, exe_suffix:2020 | host_os/host_arch, host_os, host_proc_list/host_ncpu/host_mem_free, host_ncpu/host_mem_free, host_ncpu, host_symlink, host_exe_suffix |
| `scripts/setup/host-env.shs` | uname:15, cygpath:431, proc:392, sysctl:390, nproc:468, hw_ncpu:468, exe_suffix:435 | host_os/host_arch, host_path_native/host_path_posix, host_proc_list/host_ncpu/host_mem_free, host_ncpu/host_mem_free, host_ncpu, host_exe_suffix |
| `scripts/setup/update-host-config.shs` | uname:44, case_mingw:45, proc:39, nproc:7, exe_suffix:47, wmic_taskkill:47, meminfo:39 | host_os/host_arch, host_os, host_proc_list/host_ncpu/host_mem_free, host_ncpu, host_exe_suffix, host_kill_pid/host_unsupported, host_mem_free |
| `scripts/setup/materialize-symlinks-windows.shs` | uname:40, cygpath:136, case_mingw:41, stat_c:353, mklink:22, wmic_taskkill:1400 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_stat_mtime/host_stat_size, host_symlink, host_kill_pid/host_unsupported |
| `scripts/check/lib/bootstrap-stage3/self-test.shs` | uname:146, cygpath:150, case_mingw:147, proc:654, ln_s:55, exe_suffix:3 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_proc_list/host_ncpu/host_mem_free, host_symlink, host_exe_suffix |
| `scripts/setup/windows-symlink-privilege.shs` | uname:75, cygpath:27, case_mingw:76, mklink:21, exe_suffix:172, wmic_taskkill:227 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_symlink, host_exe_suffix, host_kill_pid/host_unsupported |
| `scripts/check/profile-cross-language-full-matrix.shs` | uname:91, cygpath:140, case_mingw:95, proc:1575, exe_suffix:157, wmic_taskkill:323 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_proc_list/host_ncpu/host_mem_free, host_exe_suffix, host_kill_pid/host_unsupported |
| `scripts/setup/setup.shs` | uname:27, msystem:87, case_mingw:28, ln_s:119, mklink:21, exe_suffix:61 | host_os/host_arch, host_os (abi via platform-detect), host_os, host_symlink, host_exe_suffix |
| `scripts/check/check-bootstrap-portability.shs` | uname:36, msystem:1340, cygpath:144, case_mingw:37, ln_s:43, exe_suffix:336 | host_os/host_arch, host_os (abi via platform-detect), host_path_native/host_path_posix, host_os, host_symlink, host_exe_suffix |
| `scripts/perf/measure-peak-rss.shs` | uname:133, cygpath:88, case_mingw:134, proc:11, wmic_taskkill:97, ps_list:15 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_proc_list/host_ncpu/host_mem_free, host_kill_pid/host_unsupported, host_proc_list |
| `scripts/check/check-bootstrap-compat-link-no-privilege.shs` | uname:17, cygpath:33, case_mingw:19, ln_s:23, mklink:4, exe_suffix:33 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_symlink, host_exe_suffix |
| `scripts/setup/windows-defender-exclusions.shs` | uname:67, cygpath:73, case_mingw:68, exe_suffix:6, wmic_taskkill:39 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix, host_kill_pid/host_unsupported |
| `scripts/check/check-bootstrap-jobs-memory-clamp.shs` | proc:80, sysctl:92, exe_suffix:92, wmic_taskkill:92, meminfo:40 | host_proc_list/host_ncpu/host_mem_free, host_ncpu/host_mem_free, host_exe_suffix, host_kill_pid/host_unsupported, host_mem_free |
| `scripts/check/lib/bootstrap-stage3/sanity.shs` | uname:8, cygpath:1613, case_mingw:9, proc:28, exe_suffix:1610 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_proc_list/host_ncpu/host_mem_free, host_exe_suffix |
| `scripts/lib/renderdoc-evidence-common.shs` | uname:19, case_mingw:948, proc:1115, readlink_f:48, exe_suffix:948 | host_os/host_arch, host_os, host_proc_list/host_ncpu/host_mem_free, host_readlink_f, host_exe_suffix |
| `scripts/check/check-simpleos-qemu-host-gpu-2d.shs` | uname:53, case_mingw:56, proc:971, exe_suffix:363, ps_list:864 | host_os/host_arch, host_os, host_proc_list/host_ncpu/host_mem_free, host_exe_suffix, host_proc_list |
| `scripts/check/check-startup-class-a-matrix.shs` | uname:285, proc:289, readlink_f:25, exe_suffix:887, meminfo:293 | host_os/host_arch, host_proc_list/host_ncpu/host_mem_free, host_readlink_f, host_exe_suffix, host_mem_free |
| `scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs` | uname:68, cygpath:81, case_mingw:72, exe_suffix:134, wmic_taskkill:806 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix, host_kill_pid/host_unsupported |
| `scripts/check/check-web-4k-perf-parity.shs` | uname:41, proc:474, stat_c:470, readlink_f:469, nproc:18 | host_os/host_arch, host_proc_list/host_ncpu/host_mem_free, host_stat_mtime/host_stat_size, host_readlink_f, host_ncpu |
| `scripts/lib/host-executable.shs` | uname:5, msystem:40, cygpath:105, case_mingw:7, exe_suffix:17 | host_os/host_arch, host_os (abi via platform-detect), host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-no-unresolved-runtime-symbols.shs` | uname:129, cygpath:379, case_mingw:135, exe_suffix:290, wmic_taskkill:377 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix, host_kill_pid/host_unsupported |
| `scripts/check/check-llm-caret-installed-claude-cli.shs` | uname:23, case_mingw:24, proc:132, wmic_taskkill:134, ps_list:108 | host_os/host_arch, host_os, host_proc_list/host_ncpu/host_mem_free, host_kill_pid/host_unsupported, host_proc_list |
| `scripts/setup/host-limits.shs` | proc:31, sysctl:26, nproc:25, hw_ncpu:26, meminfo:31 | host_proc_list/host_ncpu/host_mem_free, host_ncpu/host_mem_free, host_ncpu, host_mem_free |
| `scripts/check/check-pr-fast.shs` | uname:647, case_mingw:648, nproc:51, ln_s:644, exe_suffix:128 | host_os/host_arch, host_os, host_ncpu, host_symlink, host_exe_suffix |
| `scripts/check/check-ui-slim-startup.shs` | uname:69, stat_c:115, stat_f:112, readlink_f:28, ps_list:305 | host_os/host_arch, host_stat_mtime/host_stat_size, host_readlink_f, host_proc_list |
| `scripts/check/check-bootstrap-progress-watch-windows.shs` | uname:5, cygpath:27, case_mingw:5, exe_suffix:23, wmic_taskkill:23 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix, host_kill_pid/host_unsupported |
| `scripts/check/check-main-test-runnable-push.shs` | uname:124, case_mingw:125, readlink_f:182, ln_s:188, mklink:117 | host_os/host_arch, host_os, host_readlink_f, host_symlink |
| `scripts/check/check-hardening-perf-baseline.shs` | uname:185, proc:147, stat_c:146, readlink_f:145, nproc:185 | host_os/host_arch, host_proc_list/host_ncpu/host_mem_free, host_stat_mtime/host_stat_size, host_readlink_f, host_ncpu |
| `scripts/check/check-bootstrap-preflight.shs` | uname:30, cygpath:60, case_mingw:34, exe_suffix:73 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-windows-build-env-sanity.shs` | uname:171, case_mingw:172, exe_suffix:6, wmic_taskkill:198 | host_os/host_arch, host_os, host_exe_suffix, host_kill_pid/host_unsupported |
| `scripts/setup/bootstrap-prereqs.shs` | uname:79, case_mingw:231, proc:191, exe_suffix:384 | host_os/host_arch, host_os, host_proc_list/host_ncpu/host_mem_free, host_exe_suffix |
| `scripts/check/cert/redeploy_gate/candidate_frontend_admission.shs` | uname:33, case_mingw:34, proc:56, exe_suffix:34 | host_os/host_arch, host_os, host_proc_list/host_ncpu/host_mem_free, host_exe_suffix |
| `scripts/check/run-unoq-qrb2210-cpu-server-live.shs` | proc:34, stat_c:512, exe_suffix:441, ps_list:27 | host_proc_list/host_ncpu/host_mem_free, host_stat_mtime/host_stat_size, host_exe_suffix, host_proc_list |
| `scripts/check/check-runtime-link-completeness.shs` | uname:112, cygpath:252, case_mingw:113, exe_suffix:116 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/setup/platform-detect.shs` | uname:5, msystem:42, case_mingw:11, exe_suffix:184 | host_os/host_arch, host_os (abi via platform-detect), host_os, host_exe_suffix |
| `scripts/setup/llvm-toolchain-env.shs` | uname:42, cygpath:53, case_mingw:42, exe_suffix:30 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-heavy-work-preflight.shs` | proc:32, nproc:206, meminfo:32, ps_list:255 | host_proc_list/host_ncpu/host_mem_free, host_ncpu, host_mem_free, host_proc_list |
| `scripts/check/check-windows-coff-compat-alias-gc.shs` | uname:6, cygpath:29, case_mingw:7, exe_suffix:11 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-cross-language-perf.shs` | uname:1576, proc:1577, sysctl:1577, readlink_f:274 | host_os/host_arch, host_proc_list/host_ncpu/host_mem_free, host_ncpu/host_mem_free, host_readlink_f |
| `scripts/check/check-windows-pe-internal-link.shs` | uname:63, cygpath:56, case_mingw:64, exe_suffix:52 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-webgpu-runtime-export-ownership.shs` | uname:126, cygpath:6, case_mingw:126, exe_suffix:112 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/lib/guard-binary-provenance.shs` | stat_c:79, stat_f:80, readlink_f:43, exe_suffix:37 | host_stat_mtime/host_stat_size, host_readlink_f, host_exe_suffix |
| `scripts/check/bootstrap-stage3-seed-target-pruning-self-test.shs` | uname:76, case_mingw:77, ln_s:136, exe_suffix:77 | host_os/host_arch, host_os, host_symlink, host_exe_suffix |
| `scripts/check/check-bootstrap-windows-c-admission.shs` | uname:4, cygpath:33, case_mingw:4, exe_suffix:28 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-renderdoc-chrome-target-control.shs` | proc:386, stat_c:93, stat_f:93, ps_list:331 | host_proc_list/host_ncpu/host_mem_free, host_stat_mtime/host_stat_size, host_proc_list |
| `scripts/setup/deploy-local-temp-mcp.shs` | uname:65, cygpath:128, case_mingw:66, exe_suffix:72 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/build-slang-whisper-shim.shs` | uname:25, cygpath:55, case_mingw:26, exe_suffix:36 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-xray-native-win64-inprocess-e2e.shs` | uname:40, cygpath:60, case_mingw:41, exe_suffix:21 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check-workspace-root-guard.shs` | uname:463, case_mingw:468, stat_c:506, stat_f:506 | host_os/host_arch, host_os, host_stat_mtime/host_stat_size |
| `scripts/check/build-slang-ggml-shim.shs` | uname:56, cygpath:142, case_mingw:57, exe_suffix:88 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/build-slang-sd-shim.shs` | uname:41, cygpath:75, case_mingw:42, exe_suffix:49 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-bootstrap-host-capacity.shs` | sysctl:9, exe_suffix:11, wmic_taskkill:11, meminfo:24 | host_ncpu/host_mem_free, host_exe_suffix, host_kill_pid/host_unsupported, host_mem_free |
| `scripts/ci/prepare_mail_config_helper.shs` | uname:33, cygpath:133, case_mingw:33, exe_suffix:60 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/bootstrap-output-lock-stale-test.shs` | uname:17, case_mingw:17, proc:20, ps_list:79 | host_os/host_arch, host_os, host_proc_list/host_ncpu/host_mem_free, host_proc_list |
| `scripts/check/check-bootstrap-stage3-memory-admission.shs` | sysctl:265, readlink_f:48, ln_s:271, meminfo:251 | host_ncpu/host_mem_free, host_readlink_f, host_symlink, host_mem_free |
| `scripts/check/check-deployed-binary-not-stale.shs` | stat_c:196, stat_f:199, readlink_f:277, ln_s:416 | host_stat_mtime/host_stat_size, host_readlink_f, host_symlink |
| `scripts/lib/simple-runtime-provenance.shs` | uname:30, case_mingw:36, readlink_f:15, exe_suffix:70 | host_os/host_arch, host_os, host_readlink_f, host_exe_suffix |
| `scripts/check/check-module-decision-coverage.shs` | uname:81, cygpath:203, case_mingw:81, exe_suffix:47 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-rt-thread-owner-contract.shs` | uname:24, cygpath:30, case_mingw:25, exe_suffix:61 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/lib/bootstrap-stage3-provenance.shs` | uname:30, cygpath:37, case_mingw:31, proc:23 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_proc_list/host_ncpu/host_mem_free |
| `scripts/perf/measure-entry-closure.shs` | uname:655, proc:656, stat_c:247, ln_s:287 | host_os/host_arch, host_proc_list/host_ncpu/host_mem_free, host_stat_mtime/host_stat_size, host_symlink |
| `scripts/check/check-avx-server-system-perf.shs` | uname:62, case_mingw:65, stat_c:118, exe_suffix:65 | host_os/host_arch, host_os, host_stat_mtime/host_stat_size, host_exe_suffix |
| `scripts/check/check-baremetal-runtime-bool.shs` | uname:8, cygpath:10, case_mingw:9, exe_suffix:95 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-vector-provider-selfhost-apps.shs` | uname:31, case_mingw:34, stat_c:80, exe_suffix:34 | host_os/host_arch, host_os, host_stat_mtime/host_stat_size, host_exe_suffix |
| `scripts/check/lib/bootstrap-stage3/sanity-control-functions.shs` | uname:4, msystem:59, case_mingw:5, exe_suffix:65 | host_os/host_arch, host_os (abi via platform-detect), host_os, host_exe_suffix |
| `scripts/qemu/simple-qemu-settings.shs` | uname:13, case_mingw:17, sysctl:49, exe_suffix:31 | host_os/host_arch, host_os, host_ncpu/host_mem_free, host_exe_suffix |
| `scripts/setup/build-seed.shs` | uname:32, case_mingw:33, ln_s:159, exe_suffix:4 | host_os/host_arch, host_os, host_symlink, host_exe_suffix |
| `scripts/check/check-rt-pool-characterization.shs` | uname:32, cygpath:38, case_mingw:33, exe_suffix:34 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-runtime-misc-dedup-selfcheck.shs` | uname:26, cygpath:31, case_mingw:27, exe_suffix:28 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-seed-startup.shs` | uname:103, cygpath:40, case_mingw:103, exe_suffix:103 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-spl-lock-shim-selfcheck.shs` | uname:19, cygpath:24, case_mingw:20, exe_suffix:21 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/check-stage3-fdwalk-helper.shs` | uname:85, stat_c:104, stat_f:104, ln_s:98 | host_os/host_arch, host_stat_mtime/host_stat_size, host_symlink |
| `scripts/check/check-struct-alloc-registry-selfcheck.shs` | uname:20, cygpath:25, case_mingw:21, exe_suffix:22 | host_os/host_arch, host_path_native/host_path_posix, host_os, host_exe_suffix |
| `scripts/check/lib/portable-process-lock.shs` | uname:308, case_mingw:309, proc:310, ps_list:311 | host_os/host_arch, host_os, host_proc_list/host_ncpu/host_mem_free, host_proc_list |

Bootstrap-lane rows (>= 4 constructs, `scripts/bootstrap/**`), for the record:

| script | host-specific constructs (file:line) | proposed host-lib function |
|---|---|---|
| `scripts/bootstrap/bootstrap-progress-watch.shs` | uname:88, msystem:105, cygpath:546, case_mingw:90, proc:161, nproc:181, exe_suffix:104, wmic_taskkill:553, ps_list:148 | (bootstrap lane) |
| `scripts/bootstrap/bootstrap-build-jobs-policy.shs` | uname:326, case_mingw:357, proc:213, sysctl:330, nproc:26, exe_suffix:358, wmic_taskkill:358, meminfo:190 | (bootstrap lane) |
| `scripts/bootstrap/bootstrap-phase-verification.shs` | uname:727, msystem:1738, case_mingw:740, proc:741, stat_c:170, stat_f:170, exe_suffix:126 | (bootstrap lane) |
| `scripts/bootstrap/bootstrap-cache-lineage.shs` | uname:16, cygpath:19, case_mingw:18, proc:323, exe_suffix:20, wmic_taskkill:20, ps_list:331 | (bootstrap lane) |
| `scripts/bootstrap/p3-targeted-stage2-build.shs` | uname:45, cygpath:74, case_mingw:45, proc:131, exe_suffix:87, wmic_taskkill:132, ps_list:134 | (bootstrap lane) |
| `scripts/bootstrap/bootstrap-host-capacity.shs` | uname:6, case_mingw:24, proc:7, sysctl:14, exe_suffix:27, wmic_taskkill:27, meminfo:7 | (bootstrap lane) |
| `scripts/bootstrap/build-phase4-direct-product.shs` | uname:192, case_mingw:192, proc:228, exe_suffix:192, wmic_taskkill:227, meminfo:228 | (bootstrap lane) |
| `scripts/bootstrap/run-provisional-phase3-phase4.shs` | uname:61, case_mingw:62, proc:98, exe_suffix:62, wmic_taskkill:93, meminfo:99 | (bootstrap lane) |
| `scripts/bootstrap/build-phase3-phase4.shs` | uname:660, case_mingw:948, sysctl:514, nproc:517, hw_ncpu:514, exe_suffix:483 | (bootstrap lane) |
| `scripts/bootstrap/prepare-phase2-build-manager.shs` | uname:145, case_mingw:146, proc:150, exe_suffix:33, wmic_taskkill:147, meminfo:150 | (bootstrap lane) |
| `scripts/bootstrap/prepare-provisional-hello.shs` | uname:125, case_mingw:126, proc:127, exe_suffix:82, wmic_taskkill:126, meminfo:127 | (bootstrap lane) |
| `scripts/bootstrap/prepare-provisional-manager-images.shs` | uname:111, case_mingw:112, proc:115, exe_suffix:84, wmic_taskkill:113, meminfo:115 | (bootstrap lane) |
| `scripts/bootstrap/prepare-phase2-managed-policy.shs` | uname:41, case_mingw:42, proc:46, exe_suffix:43, wmic_taskkill:43, meminfo:46 | (bootstrap lane) |
| `scripts/bootstrap/prepare-phase4-native-groups.shs` | uname:134, case_mingw:136, proc:139, exe_suffix:137, wmic_taskkill:137, meminfo:139 | (bootstrap lane) |
| `scripts/bootstrap/prepare-provisional-native-groups.shs` | uname:176, case_mingw:178, proc:181, exe_suffix:179, wmic_taskkill:179, meminfo:181 | (bootstrap lane) |
| `scripts/bootstrap/tests/compiler-subsystem-test-links-test.shs` | uname:9, cygpath:11, case_mingw:10, ln_s:14, exe_suffix:11, wmic_taskkill:11 | (bootstrap lane) |
| `scripts/bootstrap/bootstrap-deploy-transaction.shs` | uname:432, case_mingw:433, ln_s:409, exe_suffix:57, wmic_taskkill:109 | (bootstrap lane) |
| `scripts/bootstrap/lib/tree-rss-policy.shs` | uname:133, case_mingw:134, proc:47, sysctl:71, meminfo:47 | (bootstrap lane) |
| `scripts/bootstrap/bootstrap-phase-toolchain.shs` | uname:18, msystem:119, cygpath:31, case_mingw:19, exe_suffix:3 | (bootstrap lane) |
| `scripts/bootstrap/phase2-runtime-capsule.shs` | uname:6, cygpath:42, case_mingw:6, exe_suffix:32, wmic_taskkill:41 | (bootstrap lane) |
| `scripts/bootstrap/p3-host-caps.shs` | proc:101, sysctl:115, exe_suffix:113, wmic_taskkill:113, meminfo:101 | (bootstrap lane) |
| `scripts/bootstrap/tests/provisional-hello-profile-test.shs` | uname:5, case_mingw:6, proc:4, ln_s:23, meminfo:4 | (bootstrap lane) |
| `scripts/bootstrap/bootstrap-pin-prune.shs` | proc:225, stat_c:49, stat_f:50, ln_s:232 | (bootstrap lane) |
| `scripts/bootstrap/rollback-bootstrap-deploy.shs` | uname:170, case_mingw:179, ln_s:237, exe_suffix:504 | (bootstrap lane) |
| `scripts/bootstrap/p3-smoke-stage3.shs` | uname:81, cygpath:48, case_mingw:82, exe_suffix:62 | (bootstrap lane) |
| `scripts/bootstrap/tests/bootstrap-windows-gnu-cc-spelling-test.shs` | uname:11, cygpath:26, case_mingw:11, exe_suffix:21 | (bootstrap lane) |
| `scripts/bootstrap/lib/output-lock.shs` | uname:23, case_mingw:24, proc:60, ps_list:10 | (bootstrap lane) |
| `scripts/bootstrap/tests/provisional-test-products-pins-test.shs` | uname:25, case_mingw:25, exe_suffix:25, meminfo:55 | (bootstrap lane) |

## 2. Design: `scripts/lib/host.shs` (new) + shims on the three existing libs

Verdict: no existing helper is suitable to *extend in place*. `host-executable.shs`
is closest but its names are `simple_*`, it keys the Windows ABI off `MSYSTEM`
(contradicting `platform-detect.shs`), and `stage-binary-platform.shs` already
owns the bare name `host_triple` (spot-checked: none of the 6 `host-executable.shs`
sourcers also sources `stage-binary-platform.shs`, but a `host_*` namespace must not collide). So: one new file `scripts/lib/host.shs`,
and `host-executable.shs`, `stage-binary-platform.shs`, `portable-symlink-mode.shs`
and `platform-detect.shs` become thin delegators so their 6+1+0+17 callers keep working.

### 2.1 Stable function list (v1 — what the bootstrap-phase-split lane may build on)

All functions are POSIX sh (no arrays, no `[[`, no `local`, no `$'..'`, no
`${var,,}`; variables are `_host_*`-prefixed). Runs under Git-Bash sh, dash,
macOS `/bin/sh` (bash 3.2 posix mode), FreeBSD `/bin/sh`, SimpleOS guest shell.
Sourcing is idempotent (`HOST_SHS_LOADED=1` guard) and has NO side effects
(no `export`, no `set -e`, no `MSYS=` mutation at source time).

Return-code convention (every function):
`0` success / predicate true; `1` predicate false or lookup failed (e.g. no such pid,
file missing); `2` usage error (wrong arity, bad argument); `3` feature unsupported
on this host (always via `host_unsupported`, message on stderr, nothing on stdout).
stdout carries exactly the documented value, one line, no trailing spaces.

| # | signature | stdout | callers today (hits/files) | semantics |
|---|---|---|---|---|
| 1 | `host_os` | `windows\|linux\|macos\|freebsd\|simpleos` | uname -s 538/367, case MINGW 223/167, OSTYPE 16/6, MSYSTEM 21/14 | `SIMPLE_HOST_OS` (if set, must be one of the five; else rc 2) > `uname -s` map: `MSYS*\|MINGW*\|CYGWIN*\|Windows_NT`->windows, `Linux`->linux, `Darwin`->macos, `FreeBSD`->freebsd, `SimpleOS*\|simpleos*`->simpleos. OpenBSD/NetBSD/other -> rc 3 (unsupported, named). Never reads `SIMPLE_TARGET_OS`. Spelling `macos`/`freebsd` follows `platform-detect.shs` (not `darwin`/`bsd` of host-executable.shs; the shim maps). |
| 2 | `host_arch` | `x86_64\|aarch64\|riscv64\|i686` | uname -m 152/116 | `uname -m` normalised (`amd64`->x86_64, `arm64`->aarch64, FreeBSD `riscv`+`uname -p` riscv64); anything else rc 3. |
| 3 | `host_exe_suffix` | `.exe` or empty | 289/143 conditional + 901/229 literal | empty string printed as an empty line; windows -> `.exe`. Pure function of `host_os`. |
| 4 | `host_path_native PATH [m\|w]` | native path | cygpath -m 89/41, cygpath -w 69/31 | windows: `cygpath -m` by default (forward-slash native form, safe in sh quoting); `w` selects backslash form (`cygpath -w`) for `cmd //c mklink`, PowerShell and other Windows-native consumers — the 69 `-w` callers need it. `cygpath` missing on windows -> rc 3. Other hosts: echo unchanged. Empty arg or bad mode -> rc 2. |
| 5 | `host_path_posix PATH` | posix path | cygpath -u 60/29 | windows: `cygpath -u`; other hosts: unchanged. |
| 6 | `host_ncpu` | integer >= 1 | nproc 64/25, hw.ncpu 10/8, /proc/cpuinfo part of 90/53, `hl_cpus` | `getconf _NPROCESSORS_ONLN` > `nproc` > `sysctl -n hw.ncpu` > `/proc/cpuinfo` count > `NUMBER_OF_PROCESSORS` (Git-Bash) ; if nothing answers -> prints `1`, rc 1 (callers that must know use the rc). |
| 7 | `host_mem_total` | MiB integer | MemTotal/hw.memsize 28/17, `hl_mem_mib` | `/proc/meminfo MemTotal` > `sysctl -n hw.memsize` (macOS) > `hw.physmem` (FreeBSD) > windows `wmic`-free path: `/proc/meminfo` exists under MSYS. Unknown -> prints `0`, rc 1. |
| 8 | `host_mem_free` | MiB integer | MemAvailable/MemFree 21/19 | `MemAvailable` (fallback `MemFree`) > macOS `vm_stat` free+inactive pages > FreeBSD `sysctl vm.stats.vm.v_free_count*pagesize`. Unknown -> `0`, rc 1. |
| 9 | `host_stat_mtime FILE` | epoch seconds | stat -c %Y 28/26, stat -f %m 26/21 | GNU `stat -c %Y` else BSD `stat -f %m`; missing file rc 1; neither stat flavour -> rc 3. |
| 10 | `host_stat_size FILE` | bytes | stat -c %s 77/46, stat -f %z 8/6 | GNU `%s` else BSD `%z`; same rcs. |
| 11 | `host_sed_inplace SCRIPT FILE...` | nothing | sed -i 33/18 | portable: writes to `FILE.host-tmp.$$` then `mv -f` (no `-i` at all, so identical on GNU/BSD/busybox); preserves mode via `cp -p` template. rc 1 if any file missing. |
| 12 | `host_readlink_f PATH` | absolute canonical path | readlink -f/-m 155/90 | `readlink -f` when it works (GNU, FreeBSD, macOS>=12.3); else pure-sh loop (`cd -P` + `ls -l` link target walk, 40-hop limit). Missing last component allowed (`-m` semantics); rc 1 on loop. |
| 13 | `host_symlink TARGET LINK` | nothing | ln -s 136/78, mklink 11/4, junction 68/13 | windows: exports `MSYS=winsymlinks:nativestrict` for the single `ln -s` call (body of `portable_symlink_mode_enable`), so a real NTFS symlink is created or it FAILS (rc 1) — never a silent copy; `SIMPLE_HOST_SYMLINK_FALLBACK=junction` allows a directory junction via `cmd //c mklink /J` for callers that documented they can accept it. Other hosts: `ln -s`. Existing LINK -> rc 1 (callers `rm -f` first). |
| 14 | `host_proc_list` | lines `PID<TAB>COMMAND` | ps 84/39, pgrep 62/34, tasklist 7/4, /proc/<pid> 146/46 | POSIX `ps -eo pid=,comm=`; windows additionally merges native `tasklist //NH //FO CSV` rows (native PIDs, marked `COMMAND` as `<name>.exe`) because MSYS `ps` only sees MSYS processes. Filtering is the caller's `grep`. |
| 15 | `host_kill_pid PID [SIGNAL]` | nothing | taskkill 6/5, winpid 13/8, kill -0 240/115 (only MSYS cases need it) | `SIGNAL` default TERM; `0` = liveness probe. POSIX `kill -s SIG PID`; windows: if `kill` fails, translate via `/proc/PID/winpid` and use `taskkill //PID n` (`//F` for KILL) or `tasklist //FI "PID eq n"` for probe. rc 0 delivered/alive, 1 no such process, 2 bad pid/signal. Replaces `portable_lock_pid_alive`. |
| 16 | `host_unsupported FEATURE` | nothing | (new) | prints `host.shs: <FEATURE> is not supported on <host_os> (<uname -s>); see doc/04_architecture/infra/shs_host_abstraction_audit_2026-12-01.md` to stderr and returns 3. Every host branch that has no implementation ends here — never an empty default `*)` arm. |

Dropped from the candidate list (YAGNI / not a host difference):
`host_mktemp` — 1822 uses but bare `mktemp -d` is portable across GNU/macOS/FreeBSD>=13; only a
SimpleOS-guest gap would justify it (open question, 2.6). `host_date` — 15 hits/9 files of
`date -d/-r`; below threshold, file as follow-up. `host_tmpdir` — `${TMPDIR:-/tmp}` is already POSIX.

Recommended addition pending owner decision (2.5): `host_sha256_file FILE` — 1836 hits / 563 files of
`sha256sum|shasum -a 256`; macOS ships `shasum -a 256`, not `sha256sum`. It is the single largest
portability gap found and is not in the candidate list.

### 2.2 Host detection rules
- Explicit beats sniffing: `SIMPLE_HOST_OS` / `SIMPLE_HOST_ARCH` if set (validated, rc 2 on junk).
  This is how a SimpleOS guest whose `uname` contract is unverified declares itself, and how CI
  fixtures pin a host. `SIMPLE_TARGET_OS` (platform-detect) is a *target* knob and is ignored here.
- Windows ABI is NOT a host property: `host.shs` exposes none. `platform-detect.shs` stays the only
  owner of `SIMPLE_WINDOWS_ABI` (default gnu). See 2.4.
- `uname` missing -> rc 3 with a message, never a guessed `linux`.

### 2.3 `--selftest`
`sh scripts/lib/host.shs --selftest` (only when executed; sourcing never runs it). Fixture mode:
`SIMPLE_HOST_FIXTURE=1` plus `SIMPLE_HOST_FIXTURE_UNAME_S`, `SIMPLE_HOST_FIXTURE_UNAME_M`,
`SIMPLE_HOST_FIXTURE_MSYSTEM`, `SIMPLE_HOST_FIXTURE_HAVE` (comma list of commands `command -v` should
report present, e.g. `cygpath,nproc,tasklist`). Partially-set fixture -> ERROR rc 2 (fail closed).
Fixtures: `MINGW64_NT-10.0 x86_64 (MSYSTEM=MINGW64)`, `MSYS_NT`, `Linux x86_64`, `Linux riscv64`,
`Darwin arm64`, `Darwin x86_64`, `FreeBSD amd64`, `FreeBSD riscv`, `SimpleOS x86_64`, `OpenBSD`
(expects rc 3), empty uname (rc 3), `SIMPLE_HOST_OS=simpleos` override on a Linux uname.
Asserts per fixture: `host_os`, `host_arch`, `host_exe_suffix`, dispatch target of `host_path_native`,
`host_ncpu` provider chosen, `host_stat_*` flavour chosen, `host_unsupported` rc/stderr text.
It proves DISPATCH, not the Windows syscalls: `cygpath`/`tasklist` cannot run on Linux, so the
fixture asserts which command would be invoked (dry-run var `_host_dry=1` records the argv).
Verdict line is last on stdout: `PASS — <n> fixture(s) checked` rc 0 / `FAIL — ...` rc 1 /
`ERROR — nothing was checked` rc 2 (0 fixtures is never a pass). Real-host smoke: `--selftest --live`
runs the functions against the actual host and checks only types/ranges.

### 2.4 Contradictions found (owner attention)
- Windows ABI default is spelled three ways: `scripts/setup/platform-detect.shs:39-49` = gnu,
  "never keyed off MSYSTEM" (matches CLAUDE.md); `scripts/lib/host-executable.shs:42-47` keys gnu/msvc
  off `MSYSTEM`; `scripts/check/lib/stage-binary-platform.shs:57-59` hardcodes `-msvc`. `host.shs`
  follows platform-detect; the shims for the other two are a behaviour change and must be called out
  in their PR.
- Family spelling differs: `simple_host_family` says `darwin`/`bsd`/`posix`; platform-detect says
  `macos`/`freebsd`/`unknown`. v1 fixes `macos`/`freebsd`; the host-executable shim translates.

### 2.5 Owner decisions requested
1. Add `host_sha256_file` to v1 (563 files affected) — yes/no.
2. Allow the `SIMPLE_HOST_SYMLINK_FALLBACK=junction` escape in `host_symlink`, or keep nativestrict-only
   (the 68 `junction` hits are in 13 Windows-only setup scripts).
3. Whether `.ps1` twins listed as "retire" in 3.3 may be deleted once the `.shs` is proven on Git-Bash.

### 2.6 Open questions
- SimpleOS guest: what `uname -s`/`uname -m` print, whether `mktemp`, `stat`, `ps`, `readlink`
  exist in the guest shell. Until answered the guest sets `SIMPLE_HOST_OS=simpleos` and any
  function with no guest implementation returns 3.
- `timeout` (GNU coreutils; absent on stock macOS): 456 hits / 271 files — candidate v2 `host_timeout`
  (or a `gtimeout`/perl fallback inside host.shs).

## 3. Migration plan

Rules: each batch is one PR of 5–15 scripts; every migrated script drops its inline `uname`/`case MINGW`/
`cygpath`/... in favour of `. "$repo_root/scripts/lib/host.shs"`; the PR runs `host.shs --selftest`
and the script's own `--selftest` where it has one. A ratchet gate `scripts/check/check-shs-host-constructs.shs`
(baseline = `audit/perfile_rank.tsv`) is added in batch 0 so the 658-file long tail cannot grow.
Non-bootstrap first; `scripts/bootstrap/**`, `scripts/check/lib/bootstrap-stage3/**`,
`scripts/check/check-bootstrap-*.shs` and `config/check/must_check_gates.sdn` are LAST and owned by the
bootstrap-phase-split lane (`work/bootstrap-phase-split-*`).

### 3.1 Batches

| # | theme | scripts | notes |
|---|---|---|---|
| 0 | library | `scripts/lib/host.shs` (new, + `--selftest`), shims: `scripts/lib/host-executable.shs`, `scripts/check/lib/stage-binary-platform.shs`, `scripts/check/lib/portable-symlink-mode.shs`, `scripts/setup/platform-detect.shs`; new ratchet `scripts/check/check-shs-host-constructs.shs` | publishes the v1 function list; nothing else changes behaviour except the ABI fix (2.4) |
| 1 | setup / host libs | `scripts/setup/setup.shs`, `host-env.shs`, `host-limits.shs`, `update-host-config.shs`, `llvm-toolchain-env.shs`, `bootstrap-prereqs.shs`, `release-platform.shs`, `materialize-symlinks-windows.shs`, `windows-symlink-privilege.shs`, `windows-defender-exclusions.shs` | 10; `hl_cpus`/`hl_mem_mib` -> host_ncpu/host_mem_total |
| 2 | push / CI gates | `scripts/check/check-push-must-pass.shs`, `check-pr-fast.shs`, `check-main-test-runnable-push.shs`, `check-heavy-work-preflight.shs`, `stage2-build-watchdog.shs`, `check-bootstrap-jobs-memory-clamp.shs`, `check-no-unresolved-runtime-symbols.shs`, `check-runtime-link-completeness.shs`, `check-webgpu-runtime-export-ownership.shs`, `scripts/check/lib/portable-process-lock.shs` | 10; `portable_lock_pid_alive` -> `host_kill_pid PID 0` |
| 3 | Windows-named checks | `scripts/check/check-windows-build-env-sanity.shs`, `check-windows-coff-compat-alias-gc.shs`, `check-windows-pe-internal-link.shs`, `check-windows-llvm-prefix-diagnostic.shs`, `check-bootstrap-progress-watch-windows.shs`, `check-bootstrap-compat-link-no-privilege.shs`, `check-bootstrap-portability.shs`, `check-bootstrap-preflight.shs`, `check-llm-caret-installed-claude-cli.shs`, `check-bootstrap-path-matrix-windows.shs`, `check-bootstrap-path-matrix-simpleos.shs` | 11; the `check-bootstrap-*` ones here only read the host, they are not bootstrap stage logic — confirm with bootstrap lane before landing |
| 4 | perf lanes | `scripts/perf/measure-peak-rss.shs`, `scripts/perf/interp_jit/profile-interpreter-jit-vs-bun-python.shs`, `scripts/check/profile-cross-language-full-matrix.shs`, `check-cross-language-perf.shs`, `check-web-4k-perf-parity.shs`, `check-hardening-perf-baseline.shs`, `check-startup-class-a-matrix.shs`, `check-ui-slim-startup.shs`, `scripts/lib/renderdoc-evidence-common.shs` | 9 |
| 5 | QEMU/OS lanes + host twins | `scripts/check/check-freebsd-bootstrap-qemu.shs`, `check-freebsd-riscv64-bootstrap-qemu.shs`, `check-linux-riscv64-bootstrap-qemu.shs`, `scripts/check-simpleos-bootstrap-qemu.shs`, `check-simpleos-qemu-host-gpu-2d.shs`, `run-unoq-qrb2210-cpu-server-live.shs`, merge `check-freebsd-/check-linux-phase2-test-runner-contract.shs`, merge `scripts/gui/linux-/macos-gui-run.shs`, merge `scripts/setup/install-linux-/macos-phase23-llvm23.shs`, merge `scripts/check/pin-linux-/macos-phase23-llvm23.shs` | 15 files -> 11; each merge keeps the old names as 2-line forwarders for one release |
| 6a | remaining >=4-breadth non-bootstrap (first half) | `scripts/check-workspace-root-guard.shs`, `scripts/check/bootstrap-output-lock-stale-test.shs`, `scripts/check/bootstrap-stage3-seed-target-pruning-self-test.shs`, `scripts/check/build-slang-ggml-shim.shs`, `scripts/check/build-slang-sd-shim.shs`, `scripts/check/build-slang-whisper-shim.shs`, `scripts/check/cert/redeploy_gate/candidate_frontend_admission.shs`, `scripts/check/check-avx-server-system-perf.shs`, `scripts/check/check-baremetal-runtime-bool.shs`, `scripts/check/check-bootstrap-host-capacity.shs`, `scripts/check/check-bootstrap-stage3-memory-admission.shs`, `scripts/check/check-bootstrap-windows-c-admission.shs`, `scripts/check/check-deployed-binary-not-stale.shs`, `scripts/check/check-module-decision-coverage.shs`, `scripts/check/check-renderdoc-chrome-target-control.shs` | 16 |
| 6b | remaining >=4-breadth non-bootstrap (second half) | `scripts/check/check-rt-pool-characterization.shs`, `scripts/check/check-rt-thread-owner-contract.shs`, `scripts/check/check-runtime-misc-dedup-selfcheck.shs`, `scripts/check/check-seed-startup.shs`, `scripts/check/check-spl-lock-shim-selfcheck.shs`, `scripts/check/check-stage3-fdwalk-helper.shs`, `scripts/check/check-struct-alloc-registry-selfcheck.shs`, `scripts/check/check-vector-provider-selfhost-apps.shs`, `scripts/check/check-xray-native-win64-inprocess-e2e.shs`, `scripts/check/lib/bootstrap-stage3-provenance.shs`, `scripts/check/lib/guard-binary-provenance.shs`, `scripts/ci/prepare_mail_config_helper.shs`, `scripts/lib/simple-runtime-provenance.shs`, `scripts/perf/measure-entry-closure.shs`, `scripts/qemu/simple-qemu-settings.shs`, `scripts/setup/build-seed.shs`, `scripts/setup/deploy-local-temp-mcp.shs` | 16 |
| 7 | long tail (breadth 1–3, ~580 files) | mechanical sweeps grouped by construct: 7a `.exe` literal (229 files, 15/PR), 7b `uname -s` only, 7c `readlink -f`, 7d `stat`, 7e `sed -i`, 7f `ln -s` | driven by the ratchet gate; Haiku/Sonnet lanes, Opus/Fable review |
| 8 | bootstrap-adjacent libs (bootstrap lane) | `scripts/check/lib/bootstrap-stage3/authority.shs`, `memory-admission.shs`, `self-test.shs`, `sanity.shs` + other `bootstrap-stage3/*.shs` rows | owned by `work/bootstrap-phase-split-*`; authority.shs alone is 188 hits |
| 9 | bootstrap (bootstrap lane) | `scripts/bootstrap/**` (132 files, 722 hits; 28 files >= 4 constructs listed above), `config/check/must_check_gates.sdn` | last; phase2..7 `.shs` built directly on v1 |

### 3.2 Ordering constraints
- Batch 0 lands before anything else; v1 function list is frozen on landing (additions only, never
  renames or rc changes — the bootstrap lane depends on it).
- Batches 1–7 are independent of each other and of the bootstrap lane; run in parallel lanes.
- Batches 8–9 start only after batch 0 lands and are authored by the bootstrap lane.

### 3.3 `.ps1` / `.cmd` / `.bat` twins — keep or retire

| twin | verdict | reason |
|---|---|---|
| `config/mcp/install.ps1` | KEEP | installs MCP config from PowerShell before Git-Bash exists on a fresh Windows box |
| `scripts/setup-spipe-local.ps1`, `scripts/setup/setup-spipe-submodule.ps1`, `scripts/setup/install-spipe-dev-command.ps1`, `scripts/setup/install-must-check-hooks.ps1` | KEEP | first-run bootstrap of the clone/hooks; must work without bash |
| `scripts/setup/setup-cef-dynlib.ps1` | KEEP | documented Windows twin sharing the same `cef_pin.sdn`; no second data copy |
| `scripts/setup/setup-gui-web-2d-directx-env.ps1`, `setup-gui-web-2d-vulkan-env.ps1` | KEEP | DirectX/ANGLE/Vulkan native Windows env (COM, SDK paths) |
| `scripts/check/check-windows-native-mdi-evidence.ps1`, `check-vulkan-engine2d-readback.ps1` | KEEP | native Win32 evidence producers; the point is a non-MSYS host |
| `scripts/check/check-sosix-qemu-matrix.ps1`, `produce-sosix-qemu-native-pass-bundle.ps1`, `lib/sosix-qemu-compiler-designation.ps1` | KEEP | by design a "native Windows peer" that proves the actual Windows host (its header says so) |
| `scripts/bootstrap/build-phase3-phase4.bat`, `hello-sanity-matrix.cmd` | KEEP | thin cmd entrypoints that forward to the `.shs`; protected bootstrap scripts (bootstrap lane) |
| `scripts/check/check-spipe-submodule-gitlinks.ps1` | RETIRE (after batch 1) | pure `git ls-files` logic, nothing bash cannot do under Git-Bash |
| `scripts/audit/direct-env-runtime-guard.ps1` | RETIRE (after batch 2) | regex scan over the tree; `.shs` twin covers it on Git-Bash |

61 standalone `.ps1/.cmd` files have no `.shs` twin and are out of scope for this
migration (listed in `audit/twins_class.txt`, `SOLO` rows).
