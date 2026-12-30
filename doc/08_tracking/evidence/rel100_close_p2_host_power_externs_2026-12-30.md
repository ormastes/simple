# Verification Evidence — `host_power_undefined_network_externs_2026-12-30` (PR #22361)

- **Bug ID:** `host_power_undefined_network_externs_2026-12-30`
- **PR:** `ormastes/simple#22361` (`work/rel100-close-p2-host-power-externs-20261230`)
- **Companion bug report:** `doc/08_tracking/bug/host_power_undefined_network_externs_2026-12-30.md`
- **Fix commits (ancestors of `source_sha`):**
  - `79d2f8a2bae5b1c16349ea522074d0119ba7ba1f` (`fix(lib): host_power uses the std sockets, not two functions that do not exist`)
  - `959881be2f7fbb6ed3f45122efcc35b3bb112baf` (`fix(lib): typed host_reach API; try every address of a host`)
- **Source SHA (merge-base, verified identical `src/` and reproducer spec to PR head `7d3b87be144ab2b7844a737e0705776116f32216`):** `215a3ec8b328f88dd4cd712feec93ba46ae2327f`
- **Recorded date:** `2026-12-30`
- **Host / Environment ID:** `linux_aarch64` (`Linux spark-f0ce 6.17.0-1032-nvidia #32-Ubuntu SMP PREEMPT_DYNAMIC Wed Aug 19 17:40:46 UTC 2026 aarch64 aarch64 aarch64 GNU/Linux`)
- **Runner binary:** `/home/yoon/dev/simple/bin/simple` -> `/home/yoon/dev/simple/bin/local/simple`
- **Runner binary SHA-256:** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
- **Runner version:** `Simple Language v1.0.0-rc.1` (`build-commit: 380c1296513a66266a61d2ea6f57e28aea4a4a12`)
- **Execution route:** `execution_mode=interpreter, backend=interpreter, stage=seed`

## Honest Scope & Retraction Statement

These two specs were executed in interpreter mode using the **Rust bootstrap seed** binary (`stage=seed, backend=interpreter`), not a self-hosted pure-Simple compiler or native binary. MC/DC probe evidence is absent because the Rust bootstrap seed never emits MC/DC probes.

The earlier `bug_investigation_logs` entry on `7d3b87be144ab2b7844a737e0705776116f32216` claimed a `linux_x86_64` `native-build` probe with seed sha256 `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1` ("97 modules, 141 KB ELF, zero undefined symbols"). **That claim is explicitly retracted** because no retained build log, binary artifact digest, or native-build receipt backs it, and it was not re-run here.

Because `host_power_undefined_network_externs_2026-12-30` is classified as `applicability=common` with `confidence=reviewed`, it closes globally under Tracking v2 §9 (`allowed_common_global`) on this eligible passing interpreter lane (`crit_repro` + `crit_prev`). Other-OS and native/self-hosted release qualification gates remain independent.

## Captured Spec Output

Working directory: detached worktree at `7d3b87be144ab2b7844a737e0705776116f32216` (no `src/` diff vs `215a3ec8b328f88dd4cd712feec93ba46ae2327f`; adds `test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_prevention_spec.spl`).

### 1. Reproducer Spec (`crit_repro`, receipt `rcpt_linux_aarch64_repro_20261230`)

Command:
```sh
SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple test test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_spec.spl
```

Captured stdout / verdict lines (exit code `0`):
```text
child binary: /home/yoon/dev/simple/bin/local/simple
host power over the network
  ✓ sends the 102 bytes of a Wake-on-LAN packet
  ✓ sends nothing for a MAC address that does not parse
  ✓ reports on for a port that listens and off after it closed
  ✓ tries the next address when one refuses
  ✓ does not call a host off when its name has no address

5 examples, 0 failures
SPEC FILE VERDICT: test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_spec.spl outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0
MC/DC: mode=on evidence=absent DEGRADED test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_spec.spl: MC/DC: unavailable (compiler lacks probe emission); the selected SIMPLE_BINARY is the Rust bootstrap seed, which never emits MC/DC probes. Ran on the interpreter; this file's REAL pass/fail is reported, but NO MC/DC evidence was collected

=========================================
Test Summary
=========================================
Files: 1
Passed: 5
Failed: 0
Results: 5 total, 5 passed, 0 failed
Duration: 387ms

PASS test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_spec.spl

--- verdict recap (re-emitted after trailing output) ---
SPEC FILE VERDICT: test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_spec.spl outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0
Results: 5 total, 5 passed, 0 failed
EXIT_SPEC1=0
```

### 2. Prevention Spec (`crit_prev`, receipt `rcpt_linux_aarch64_prev_20261230`)

Command:
```sh
SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple test test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_prevention_spec.spl
```

Captured stdout / verdict lines (exit code `0`):
```text
child binary: /home/yoon/dev/simple/bin/local/simple
host_power network externs prevention
  ✓ declares no undefined rt_udp_send or rt_tcp_connect_timeout externs
  ✓ rejects malformed MAC addresses without attempting network I/O
  ✓ delivers a 102-byte Wake-on-LAN magic packet over loopback UDP
  ✓ reports ON, OFF, and UNKNOWN accurately for TCP loopback and invalid hostnames

4 examples, 0 failures
SPEC FILE VERDICT: test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_prevention_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0
MC/DC: mode=on evidence=absent DEGRADED test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_prevention_spec.spl: MC/DC: unavailable (compiler lacks probe emission); the selected SIMPLE_BINARY is the Rust bootstrap seed, which never emits MC/DC probes. Ran on the interpreter; this file's REAL pass/fail is reported, but NO MC/DC evidence was collected

=========================================
Test Summary
=========================================
Files: 1
Passed: 4
Failed: 0
Results: 4 total, 4 passed, 0 failed
Duration: 375ms

PASS test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_prevention_spec.spl

--- verdict recap (re-emitted after trailing output) ---
SPEC FILE VERDICT: test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_prevention_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0
Results: 4 total, 4 passed, 0 failed
EXIT_SPEC2=0
```
