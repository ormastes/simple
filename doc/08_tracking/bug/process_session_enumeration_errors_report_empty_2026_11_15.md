# Process session inspection failures reported as complete enumeration

Status: wait-verify (2026-12-08 ARM64: `process_owned_child_selfcheck.c` 0 failures and `process_enumeration_failure_selfcheck.c` 0 failures; 2026-12-23 macOS: both 0 failures after one more fix, see the end; gated on FreeBSD native verification and Simple-wrapper spec)

Linux session enumeration skipped every failed `getsid` and treated any `readdir` NULL as end of directory. macOS also skipped all failed `getsid` calls. Consequently permission or I/O errors could produce a successful empty/member count even though inspection was incomplete. Only ESRCH means an entry vanished benignly.

The enumerator now propagates all other inspection errors; Linux resets/checks errno around every readdir. A separate physical API, `rt_process_owned_child_state`, observes WNOWAIT child status and returns negative ECHILD for a nonchild or reaped child. It never substitutes numeric-PID liveness. The legacy is_running API is unchanged. This new API supplies an ownership observation; it does not promise that a session has no escaped descendants or authorize post-reap signalling.

Native Linux evidence: real owned-child running/exited/repeated nonreaping observation preserves exit7 for exactly one reap, then reports ECHILD. A real live nonchild also reports ECHILD. Enumeration injection reproduced two old failures (EACCES inspection and EIO enumeration); corrected source passes those, the ESRCH vanished-entry control, and actual complete enumeration. All source hashes, commands, exits and logs are [retained](evidence/process_owner_2026_11_15/commands.md).

No full runtime/bootstrap or grouped directory execution ran. macOS and FreeBSD native qualification remains pending; macOS inspection handling has source review only. Scheduler/pin integration is separate and cannot claim admission from this physical API.

## Post-merge CI repair

PR9261's post-merge Code Idiom gate failed local-rt-dual-implementation; it must not be described as green. The new C ABI lacked the Rust-call surface counted by that gate, despite the C translation unit already being linked into the Rust runtime composition. The follow-up adds a reachable Rust-mangled host forwarding module and the Simple process SFFI alias/registration. It preserves one shared C OS implementation and exact errors. Actual Rust+C linkage and real-child delegation pass; sole exported C ABI ownership is verified by nm. [Original CI failure and repair evidence](evidence/process_owner_alias_2026_11_15/commands.md) retain the exact scope. No baseline waiver or policy duplication was used. Simple-wrapper execution and native macOS verification remain pending.

## 2026-12-18 Windows Verification (Lane 4, `Simple v1.0.0-rc.1`)

- **Host / Binary:** `windows_x86_64`, `source_sha=9767541118618aa891bf2b684ce41f355148a056`, `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE` unset)
- **Measured results:**
  - `test/01_unit/runtime/process/process_owned_child_state_prevention_spec.spl`: FAIL (`rc=0`, `131.64s`, `0/3`: `Expected true, got false` / empty file reads)
  - `test/01_unit/runtime/process/process_session_enumeration_error_source_contract_spec.spl`: FAIL (`rc=1`, `130.74s`, `0/1`: `Expected true, got false` + `Interpret error: array index out of bounds`)
- **Disposition:** Kept `verification_pending`. Both specs failed on Windows `rc.1`, and native macOS/FreeBSD POSIX verification remains pending.

## 2026-12-19 Verification Check (`rel100-p1vp-V4`, `linux_aarch64`, `84a3d6579e0`)

- **Verdict:** `verification_pending` (held).
- **`SEED_TIP` (`59dced1d2b11`) `--mode=interpreter`:**
  - `test/01_unit/runtime/process/process_session_enumeration_error_source_contract_spec.spl`: `2 total, 2 passed, 0 failed` (`1.5s`).
  - `test/01_unit/runtime/process/process_owned_child_state_prevention_spec.spl`: `3 total, 3 passed, 0 failed` (`1.4s`).
- **Native C selfchecks (`cc -std=c11 -Wall -Wextra -Werror`):**
  - `src/runtime/test/process_owned_child_selfcheck.c` + `src/runtime/runtime_process_tree.c`: `owned-child physical API: 0 failures` (`rc=0`).
  - `src/runtime/test/process_enumeration_failure_selfcheck.c` + `src/runtime/runtime_process_tree.c` (`-Wl,--wrap=getsid -Wl,--wrap=readdir`): `enumeration injected errors: 0 failures` (`rc=0`).
- **Blockers:** Windows `rc.1` failures on both process specs (`2026-12-18`), macOS non-`ld64` enumeration failure check, FreeBSD native POSIX verification, and compiled Simple-wrapper execution remain pending.

## macOS run 2026-12-23

`proc_listallpids` answers 0 with `errno` set when it fails, not -1, and the macOS branch tested `filled < 0`. A failed
listing was therefore still reported as an empty process table. It now tests `filled <= 0`. The selfcheck injects this
failure on macOS (build line in its header): 1 failure before, 0 after.
