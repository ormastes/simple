# SimpleOS 1.0.0 — architecture for the remaining qualification work

- Status: **proposed design, 2026-12-23.** Nothing here is implemented or
  approved. Owner decisions are listed in [section 12](#12-owner-decisions) and
  are marked `OD-n` where they first matter.
- Base: `release/1.0.0` at `04f3923a714`.
- Current status of each TODO:
  [handover](../../../03_plan/release/1.0.0/simpleos_qualification_handover_2026-12-22.md).
- Compiler part (item 7):
  [LLVM 32-bit aggregate slot layout](../../compiler/backend/llvm_32bit_aggregate_slot_layout.md).

**How to read the citations.** `[R]` means the cited lines were read while
writing this document. `[S]` means a survey pass reported them and they were
not re-read; check them before building on them. Anything else uncertain is
labelled "not verified".

**Numbering.** Items are numbered as in the request (1 = TODO 1577 … 8 =
hardware proofs and boards); item *n* is section *n*+1 of this document.

## 1. Rules shared by every item

1. **Three verdicts.** A check ends in `PASS`, `FAIL` or `BLOCKED`. Missing
   hardware, a missing tool or an unreadable device is `BLOCKED`; it is never
   `PASS` and never a silent skip. The repository convention for a check that
   examined nothing is `ERROR — nothing was checked`, exit 2
   (`.claude/rules/vcs.md`); that is the `BLOCKED` form for shell checks.
2. **Judge the verdict line, not the exit code.** Several existing checks exit
   0 without evidence `[S]`: `check-gpu-runnable.shs:30-33` (`skip`),
   `check-windows-native-mdi-evidence.ps1:205` (`skip` off Windows). A release row
   is closed only by a retained `PASS` line that states what was examined.
3. **Evidence classes are not interchangeable.** Each receipt names one:
   `host-native`, `qemu-tcg`, `qemu-accelerated` (KVM/HVF/WHPX proven from the
   executed argv), `qemu-real-firmware` (OVMF, EDK2/AAVMF or OpenSBI pflash
   chain) and `board`. Item 3 proposes one more, `windows-hosted-runner`. QEMU `-kernel` is `qemu-tcg`/`qemu-accelerated` only and
   never real-firmware evidence (`.claude/rules/board-runnable.md`). `board`
   needs board identity, the download/boot path and a serial or SSH transcript.
4. **TCG timings are correctness only.** This is already the rule in
   `doc/02_requirements/nfr/simpleos_complete_os_hardening.md:39` `[R]` and
   `doc/07_guide/platform/simpleos/qemu_system_tests.md` (external-host
   contract) `[R]`.
5. **Where the work lands.** `src/os/` is a frozen copy of
   `github.com/ormastes/simple-os` (`config/check/frozen_migrated_sources.sdn`,
   row `simple-os`, `phase1_frozen`) `[R]`. A change under `src/os/` is made in
   a simple-os checkout and its PR lands there; a release backport into this
   repository needs the `Allow-Frozen-Legacy-Update: simple-os` trailer and a
   reference to the upstream fix (`AGENTS.md`, "Standalone product edits")
   `[R]`. TODOs 1581 and 1582 are tracked in simple-os; this repository's rows
   are closed as superseded (`doc/08_tracking/todo/todo_db.sdn:3-4`) `[R]`,
   while the simple-os rows are still blocked `[S]`.
6. **No new framework.** Each item reuses existing checks and receipts. The
   only new aggregate is the one the owner already decided for item 1.

## 2. TODO 1577 — FAT32 coverage (architecture decided)

**Decision (owner, as relayed in the task brief for this document; the branch
records it as "Project owner's rule of 2026-12-23" at
`test_runner_config.spl:116-118` `[R]`).** A single spec only *reports*
incomplete MC/DC. One combined release check *requires* it in full.

**Current state.** Unlanded, on branch `work/rel100-mcdc-report-only` at
`92c632e24ed` (worktree `simple-rel100-fat32-replace-tx`, not touched here). No
PR is open `[S]`. Its native check waits on a compiler build. The 843-of-844
measurement in the handover was made by running spec binaries one by one, not
through this check `[S]`.

**Components (all on that branch).**

| Part | Path | Role |
|---|---|---|
| Switch | `src/app/test_runner/nogc_sync_mut/test_runner_config.spl:119-121`, `mcdc_completeness_required` `[R]` | True only when `SIMPLE_MCDC_REQUIRE_COMPLETE` is set and the profile is neither `dev` nor `advisory`. |
| Report | `src/app/test_runner/nogc_sync_mut/test_runner_mcdc_report.spl:690-712` `[R]` | Incomplete coverage prints `MC/DC: reported only; not satisfied: …`; with the switch it prints `error: MC/DC required …` and fails the run. |
| Combined check | `scripts/check/check-mcdc-complete.shs` `[R]` | Runs the FAT32 specs in one run with the switch set and judges the printed report. |
| Wiring | `config/check/must_check_gates.sdn:416` `[R]` | Row `local-mcdc-complete-selftest` runs only `--selftest`. |

**Assessment against the decision.**

The "report only" half conforms. The "required in full" half is not yet
enforced. Findings, most important first:

1. **The full check has no caller.** Only the self-test is wired; no gate row,
   workflow step or release checklist runs the real check `[R: only one match
   for `mcdc-complete` in the manifest, the push dispatcher, the tier runner
   and the workflows]`.
2. **The required count has no floor.** `judge` accepts any count above zero
   (`check-mcdc-complete.shs`, the `"$need" -eq 0` test) `[R]`. The required
   conditions are those of the sources the specs compile, so deleting a spec or
   losing instrumentation in a file shrinks the count and still passes.
3. **A spec is dropped without saying so.** `fat32_fd_table_spec.spl` is
   excluded as `not_native` with the comment "it covers no condition the other
   specs miss" `[R]`; that claim is not proven and the `PASS` line does not
   mention the exclusion `[S]`.
4. **The scope is wider than the measured one and is fixed in the script.**
   `scope=src/os/kernel/fs/` `[R]`, while the handover measured
   `_Fat32Filesystem/` plus `fat32_atomic_replace.spl`. The owner decision did
   not cover the scope.
5. **The switch alone fails open.** With no runtime evidence the gate returns
   `failed: false` (`test_runner_mcdc_report.spl:697-699`) `[R]`. Only the
   script's judge turns that into a failure, so the switch must not be
   described or used as the release gate on its own.
6. **Exclusions are printed, not judged.** The count falls back to `unknown`
   and the verdict is still `PASS` `[R]`.
7. Smaller: a fixed log path (`build/mcdc-complete/run.log`) collides when two
   runs share a checkout `[S]`; a `dev` profile silently turns the switch off,
   which the script does not pin `[S]`.

**Chosen design for the gaps.** Keep the branch's structure and add three
things to the combined check, nothing else:

- once OD-1 has fixed the scope: a tracked expected-source list (the files
  whose conditions must appear) and a recorded minimum required count, updated
  only by a reviewed change, in the same style as the other
  `scripts/check/*_baseline.txt` ratchets. The count is taken from the first
  full run; this document sets no number;
- a `PASS` line that names every excluded spec and the exclusion count, and a
  `FAIL` when an exclusion is not on a tracked allow-list;
- one caller: a row in `config/check/must_check_gates.sdn` in the tier the
  release procedure runs. It must not be a `push` row (budget under 20 s) or a
  `local` row: the required CI job runs the whole `local` tier with
  `--budget 240` (`required-gates.yml:899`) `[R]`, and this check builds and
  runs 14 native specs. Its run time is unmeasured, and which tier the release
  procedure runs was not verified.

**Rejected.** Failing each single spec on incomplete coverage (the option the
owner turned down), and using the runner switch alone as the release gate
(finding 5).

**Evidence that closes it.** One retained run of the combined check, on a
compiler admitted for the release, ending `PASS — <n> condition(s) checked …`
with `n` at or above the recorded minimum and every expected source present.
**Does not count:** per-spec runs stitched together by hand, interpreter runs,
the self-test, or a run whose report says `NO EVIDENCE` or `DEGRADED`.

**Failure behaviour.** No compiler, no matching spec, no report line or a zero
count is `ERROR — nothing was checked` (already implemented `[R]`).

**Depends on.** A compiler build that includes the branch's runner changes.
Item 6 for landing.

**Steps.**

| Step | Check |
|---|---|
| 1. Finish the native run on the branch. | The script's own verdict line. |
| 2. Add the exclusion rule. | New self-test fixture: an unlisted exclusion is a `FAIL`. |
| 3. Owner decides the scope and the fd-table spec (OD-1); then add the source list and the count floor. | Fixtures: a shrunken count and a missing source each `FAIL`. The fd-table spec either builds natively and is included, or the allow-list names it. |
| 4. Wire the full check as one row. | The row appears in the tier run and its verdict line is retained. |
| 5. Correct the handover. | Done in this change. |

## 3. TODO 1578 — Linux CUDA compute and hardware Vulkan rendering

**Current state (probe of the Thor host, 2026-12-23 `[S]`).**

- `nvidia-smi` reports "NVIDIA Thor", driver 595.78. The user is in `video`
  and `render`; the `/dev/nvidia*` nodes are world read-write.
- Vulkan: one ICD, `/etc/vulkan/icd.d/nvidia_icd.json` → `libGLX_nvidia.so.0`.
  `vulkaninfo` fails with `ERROR_INCOMPATIBLE_DRIVER` ("Could not get
  'vkCreateInstance' via 'vk_icdGetInstanceProcAddr'"). The library has no
  missing shared-library dependency.
- Only Vulkan SC packages are installed (`nvidia-l4t-vulkan-sc-*`). No display
  server variable is set.
- CUDA: `libcuda.so.1` is present; there is no `/usr/local/cuda*` and no
  `nvcc`. The "no device" failure was not reproduced in this pass.

**Cause: not established.** The probe weakens three explanations (group
membership, node permissions, a missing library). Two remain open and
unverified: the host carries only the safety-critical Vulkan userspace, and
the session is headless. Do not treat either as the diagnosis.

**Chosen design.** Split the work into a host-readiness gate and an evidence
run, and let the evidence run happen on whichever prepared host passes the
gate.

1. *Readiness gate (no new check).* `check-cuda-device-query-native.shs`
   already ends `ERROR — nothing was checked (no CUDA device visible…)`, exit
   2, with no device (`:101-108`) `[S]`. For Vulkan the admission rule already
   exists in `check-processing-ir-vulkan-break-even.shs:66-87` `[S]`:
   `physical_device_admitted=true`, `device_type=physical`, device-type code 1
   or 2, `cpu_fallback=false`, `software_fallback=false`, and a name deny-list
   (`llvmpipe|lavapipe|swiftshader|software`). A host that fails either is
   `BLOCKED` for this TODO, with the failing line as the reason.
2. *Evidence run.* On a host that passes: CUDA device query plus
   `check-processing-cuda-fill-native.shs` for executed compute with device
   read-back, and the Vulkan receipt above plus one rendering check that
   reads pixels back from the admitted device. The device identity rules in
   `qemu_system_tests.md` ("Processing receipts distinguish…") apply unchanged
   `[R]`: a UUID that is non-zero and stable across reads for CUDA, a driver
   identity hash for Vulkan.

**Rejected.** Accepting a software Vulkan device so the row can close on this
host. It would prove the code path and nothing about hardware, which is the
whole content of the TODO.

**Components.** No new product code is designed. Existing checks under
`scripts/check/` named above; receipt contract in `qemu_system_tests.md`;
architecture in `doc/04_architecture/simpleos_qemu_host_gpu_2d.md` and
`doc/04_architecture/os/vulkan/` (not re-read for this document).

**Evidence that closes it.** Retained `PASS` lines from the two CUDA checks and
a Vulkan receipt with a physical device, each with host identity, driver
version, device identity and the commit. **Does not count:** `nvidia-smi`
output, API or library presence, `check-gui-vulkan-window.shs` (accepts
lavapipe `[S]`), `check-gpu-runnable.shs` (`skip`, exit 0 `[S]`),
`check-simpleos-arm64-wm-vulkan-pixel-evidence.shs` (passes for a software
device `[S]`), the X11 software-rendering result in the handover, or
host-offload receipts used as a direct-guest claim.

**Failure behaviour.** No device, an ICD that fails to initialise, or a
software device: `BLOCKED`, never `PASS`. Two of the checks listed under "does
not count" would report success on such a host; they must stay out of this
row.

**Depends on.** Host repair or another host (OD-2). Repair needs root on a
shared machine, so it is not agent work. Whether Thor's integrated GPU counts
as the hardware target, or a discrete GPU is required, is OD-3:
`check-engine2d-vulkan-window-8k.shs` defaults to `device_type=discrete` `[S]`.

**Steps.**

| Step | Check |
|---|---|
| 1. Record the readiness result on Thor as it is. | Both gate checks end in an explicit `ERROR`/blocked line; the lines go into the TODO. |
| 2. Owner repairs Thor or names another host (OD-2, OD-3). | The readiness gate passes there. |
| 3. Run the evidence checks. | `PASS` lines retained with device identity. |
| 4. Review the three permissive checks listed above. | Each is either fixed to fail closed or explicitly excluded from release rows. |

## 4. TODO 1579 — native Windows window, input and rendering

**Current state `[S]`.** No Windows machine is available. What exists:

- backend: `src/runtime/hosted_win32.c` (`rt_win32_window_new`,
  `CreateWindowExW`, a BitBlt present, a message pump);
- `scripts/check/check-windows-native-mdi-evidence.ps1`: finds a real window,
  captures it and checks pixels. It is not wired into CI, its interaction is
  synthetic (`src/os/hosted/hosted_win32_mdi_probe.spl:164-178`), and off
  Windows it prints `skip` and exits 0;
- `src/runtime/test/hosted_win32_ring_selfcheck.c` posts key, character and
  wheel messages; nothing runs it;
- workflow `simpleos-windows-wm-native.yml` (`windows-2025`, dispatch only)
  covers offscreen pixels and states "No desktop, swapchain or GPU claim";
- `directx-d3d11-lifecycle.yml` requires hardware and rejects WARP.

**Chosen design.** Run the existing window check and the input self-check on a
GitHub-hosted `windows-2025` runner, as a dispatch- or label-triggered lane,
and record the result as its own evidence class, `windows-hosted-runner`:
a real Win32 window was created, received posted input messages and presented
pixels through GDI that match the expected image. The same two programs run
unchanged on a physical Windows machine if one is provided, which upgrades the
class to `host-native`.

This class does **not** claim a hardware GPU, DirectX, a swapchain or a human
at the keyboard. Whether it closes TODO 1579 is OD-4. If the owner requires
hardware rendering, the row stays `BLOCKED` until a Windows machine with a GPU
exists; the design does not change.

**Rejected.** Wine or any translation layer: the repository already forbids it
(`check-cross-compile-matrix.shs:348`, "wine is not allowed") `[S]`, and the
external-host contract excludes "translation or emulation" `[R]`.
Cross-compiling without running is also not evidence.

**Components.** A workflow under `.github/workflows/` (this repository)
triggered only by `workflow_dispatch` or the `ci:full` label, as
`check-pr-workflow-label-gate.shs` requires; the two existing programs above.
The probe under `src/os/hosted/` belongs to simple-os (rule 5).

**Evidence that closes it (if OD-4 accepts the class).** A retained run with
the window handle, the captured image hash, the list of delivered input
messages and the commit. **Does not count:** the offscreen lane, a `skip`
line, a run off Windows, a screenshot without the pixel check.

**Failure behaviour.** The check script must end `ERROR — nothing was checked`
and exit non-zero off Windows; today it exits 0. The lane judges the verdict
line in any case (rule 2).

**Feasibility is not verified.** Nothing read here shows that a hosted
`windows-2025` runner gives the job a desktop session in which a window can be
shown and captured; the existing lane explicitly disclaims a desktop. Step 2
is therefore a probe: if the runner cannot show or capture a window, the lane
reports `BLOCKED: no interactive desktop` and the TODO waits for a machine.

**Depends on.** OD-4. Runner queue time (not measured for Windows runners; the
17.5-minute median in item 6 is for Ubuntu runners `[S]`).

**Steps.**

| Step | Check |
|---|---|
| 1. Make the off-Windows result fail closed, in the `.ps1`, in its wrapper `check-windows-native-mdi-evidence.shs` and in `test/03_system/gui/windows_native_mdi_evidence_spec.spl:82-90`, which today expects `status=skip` `[R]`. | Running it on Linux prints the `ERROR` line and exits 2; the spec expects that. |
| 2. Add the lane; build and run the input self-check in it. | The lane log shows the three posted messages received. |
| 3. Run the window check in the lane. | `PASS` line with window and pixel evidence. |
| 4. Owner decides whether the class closes the TODO (OD-4). | TODO updated with the class named. |

**Lane (step 2, plus a C substitute for step 3; not yet run on Windows).**
`.github/workflows/windows-hosted-window-evidence.yml` runs a desktop probe,
`hosted_win32_ring_selfcheck.c` (step 2) and `hosted_win32_present_selfcheck.c`.
The last one is a C window and pixel check standing in for step 3, not the
Simple MDI check itself: `check-windows-native-mdi-evidence.ps1` is not in the
lane, because it needs a non-seed Windows `simple.exe` that the lane cannot
build. Step 3 as written stays open.

## 5. TODO 1581 — boot, rendering and I/O performance

**Numeric criteria exist, in two sets that disagree.**

| Source | Examples | Host rule |
|---|---|---|
| `doc/02_requirements/nfr/simpleos_desktop_completion_carbon.md:7-12` `[R]` | boot to first frame `<= 30,000 ms` over 10 cold boots (NFR-SOC-001); 1080p `>= 55 FPS`, p95 frame `<= 20 ms`, p95 input-to-present `<= 33.4 ms` (NFR-SOC-002); `>= 600` presents after `>= 60` warm-up (NFR-SOC-005) | KVM targets; Thor is marked `ENVIRONMENT_BLOCKED: requires-native-x86_64-kvm-host`. |
| `doc/02_requirements/nfr/simpleos_complete_os_hardening.md:31-39` `[R]` | first themed frame `<= 250 ms`; input-to-present p95 `<= 25 ms`; frame p99 `<= 16.7 ms`; filesystem metadata p95 `<= 2.5 ms`; sequential throughput `>= 100 MiB/s`; regressions fail above 5% | "QEMU TCG samples are correctness/tendency evidence only". |

Three further facts decide the design:

- The release plan calls the FPS targets "engineering goals" and its result
  sheet says "Not measured"
  (`doc/03_plan/release/1.0.0/simpleos_completion_design_perf_qual_plan_2026-12-14.md:108,121`) `[S]`.
- The evidence contract accepts only a native host:
  `src/lib/common/contracts/execution/simpleos_performance_v1.spl:356-357`
  rejects every host other than `Native` with `NonNativeCannotPass` `[R]`. So
  **KVM access alone would not satisfy that contract**, although the first
  NFR set is written for KVM.
- No absolute IOPS criterion and no check that emits a boot time were found
  `[S]`.

So the release criteria are not settled: which set governs 1.0.0, and whether
an accelerated guest may pass at all, are owner decisions (OD-5, OD-6). This
document proposes no number.

**Chosen design.** One judge, three host classes, and no measurement accepted
outside its class.

- *Judge:* the existing `simpleos_performance_v1` contract. It already carries
  the host class, the baseline comparison and the rejection reasons.
- *Classes:* `qemu-tcg` runs are recorded as correctness only and can start
  now. `qemu-accelerated` runs need `/dev/kvm`; on Thor (aarch64) they can
  only accelerate an ARM64 guest, so the x86_64 targets of NFR-SOC-002 to 004
  stay blocked there whatever the permission. `host-native`/`board` runs need
  hardware (item 8).
- *Producers:* existing checks print the numbers; the judge decides. For boot
  to first frame, NFR-SOC-001 names `wm_production_acceptance.spl`; that file
  and `wm_performance_harness.spl` exist under `src/os/compositor/` (located,
  not read). No check under `scripts/check/` that emits a boot time was found
  `[S]`, so the gap may be only the wiring from that harness to a receipt.

**Proposal for the open criteria (not a decision).** Where a criterion is
missing (I/O other than the two filesystem rows, boot time on ARM64), do not
write a number in advance. Record the first run on the qualifying host as a
baseline measurement only: the contract rejects a run without a comparable
baseline as `NonComparable` (`simpleos_performance_v1.spl:358-360`) `[R]`, so
that run cannot pass and must be reported as a baseline, not a verdict. The
owner then either adopts an existing NFR row or approves a threshold after
seeing it. The 5% regression rule applies from the second run on.

**Rejected.** Scaling TCG timings to estimate native performance; both NFR
documents forbid it.

**Components.** `simpleos_performance_v1.spl` (judge);
`scripts/check/check-simpleos-wm-frame-budget.shs` (prints `accel=`, `p50_us=`,
`p95_us=`; today it does not refuse TCG even when given a budget, `:79-88`
`[S]`; its self-test at `:115-120` asserts a `PASS` for a budgeted TCG run
`[R]` and changes with it);
`scripts/check/check-simpleos-arm64-wm-qemu-readiness.shs:26` (tests only that
`/dev/kvm` exists, so it would select KVM on this host and then fail `[S]`).
The read-and-write test to copy is in `scripts/check/lib/simpleos-qemu-host.shs:159`
`[R]`; a review reports that library serves the x86_64 lane only, so the ARM64
check gets the same test in place rather than a shared probe.

**Evidence that closes it.** For each criterion the owner selects: a receipt
accepted by the contract on a host of the class that criterion requires, with
the executed QEMU argv or board identity, sample counts and the commit.
**Does not count:** any TCG timing, a KVM timing for a criterion the contract
or the owner restricts to native, a single sample, a truncated window.

**Failure behaviour.** `/dev/kvm` unreadable: the run is recorded as TCG and
the performance row is `BLOCKED: no accelerator`. A frame-budget check given a
budget under TCG must end blocked, not pass.

**Depends on.** OD-5, OD-6; `kvm` group membership for this user (OD-7, a root
action); an x86_64 KVM host for the x86_64 targets; simple-os for the boot
producer.

**Steps.**

| Step | Check |
|---|---|
| 1. Owner selects the governing criteria and the admissible host classes. | The selected rows are listed in the TODO. |
| 2. In the ARM64 readiness check, test `/dev/kvm` for read and write instead of existence. Make the frame-budget check, and its self-test, refuse a budget under TCG. | On this host both report TCG; a budgeted TCG run ends blocked. |
| 3. Record TCG correctness runs now. | Receipts carry `qemu-tcg`; the contract returns `NonNativeCannotPass`. |
| 4. Read the existing harness; wire or add the boot-to-first-frame producer in simple-os. | It emits the interval for 10 cold boots. |
| 5. Run on each admitted host class. | Receipts accepted by the contract. |

## 6. TODO 1582 — defensive security qualification

**Current state.**

- There is no threat model and no 1.0.0 security requirement list; searches of
  `doc/02_requirements/os` and `doc/04_architecture/os` found none `[S]`.
  `doc/04_architecture/os/security/ocap_privilege_architecture.md` is a design
  document, and `doc/04_architecture/simpleos_complete_os_hardening.md` states
  that it claims no verification pass `[S]`.
- Existing checks, all ARM64 and all booted with QEMU `-kernel` `[S]`:
  `el1-permissions` (page-table walk for kernel and user permissions),
  `file-permission` (refused open, delete, rename; its permission owner is a
  stand-in), `mmap-exhaustion`, `fat32-reject` (six rejection cases),
  `fd-flags` (flag storage only), `load-segments`, `el0-fsync`. x86_64 has two,
  `check-simpleos-x86_64-bare-exec-file-permission.shs` `[S]` and
  `check-simpleos-x86_64-user-port-io.shs` `[R: exists, uses `-kernel`]`, both
  `-kernel`. RISC-V 64 has none, although its
  other lanes boot through OpenSBI. No fuzzing check exists.
- Status conflict: the five bug shards are `closed` in this repository's
  database and `verification_pending` in simple-os `[S]`. simple-os is the
  owner (rule 5), so its status governs.

**Open simple-os issues that concern this TODO** (bodies are short stubs; none
states that it blocks the release `[S]`; titles `[R]`):

| Issue | Subject | Evidence the issue or its fix still asks for | Proposed release effect |
|---|---|---|---|
| #13 (P1) | `exec_with_launch`: a non-zero caller gains ambient authority | Guard merged in simple-os PR #35 with unit specs; "QEMU x86_64/rv64 real-firmware pending" | **Blocks.** It is the permission-enforcement property itself. |
| #26 (P2) | `exec_cap_check` cannot carry the caller's capability set | Same fix and same pending evidence | **Blocks**, with #13. |
| #28 (P2) | provider loader hashes a path and then reopens it | "native DSO `dlopen` check pending" | Blocks only if dynamic provider loading is in the 1.0.0 surface (OD-9). |
| #20 (P2) | TLS signature verification has no positive test | Bare-metal target TLS verification | Blocks only if TLS is a 1.0.0 claim (OD-9). |
| #29 (P2) | ARM64 EL0 network calls always return -38 | Live AAVMF VirtIO-Net verification | Not a security blocker: the path refuses. It is a functional gap. |

The last column is a proposal. Three more issues are adjacent to isolation and
were read by title only; the owner should classify them with the claim list
(OD-8): #18 (P1, VirtIO-GPU managed-DMA ids and CPU/device sync dropped), #21
(P2, provider host proof needs an admitted runtime capsule) and #25 (P2, ARM64
EL0 handoff concurrency contract unimplemented). The remaining open issues
(#14–#17, #19, #22–#24, #30–#34) were read by title only and their titles name
no isolation, permission or input-validation defect.

**Chosen design.** A small claim matrix, filled from existing checks, with the
boot path raised to real firmware.

1. *Claims.* Write the three properties of the TODO as a short list of testable
   claims per supported target (isolation: user code cannot read or write
   kernel memory or another process; permission: a refused operation leaves no
   effect; malformed input: each named parser rejects a named corpus). The
   owner approves the list and the supported targets (OD-8). This is the
   requirement list the repository lacks; it is not a full threat model.
2. *Matrix.* Rows are claims, columns are targets, each cell names one check
   and its evidence class. A cell with no check is `BLOCKED`, visibly.
3. *Boot path.* First one probe: boot one existing ARM64 check payload through
   the EDK2/AAVMF chain of `check-simpleos-arm64-efi-real-firmware-boot.shs`.
   That chain's ESP builder defaults to the Limine protocol
   (`scripts/os/build-simpleos-aarch64-efi-esp.shs:65,82-83`) `[R]`, while
   these checks use small crt0 payloads that would need `BOOT_PROTOCOL=linux`;
   that they boot this way is unproven. If the probe boots, the ARM64 checks
   move to the chain; if not, the result is `BLOCKED: payload not bootable
   under firmware` and the cells stay blocked. Either way the present runs are
   class `qemu-tcg` and cannot close a release cell under the board rule. The
   x86_64 and RISC-V cells are not moved by this step and stay `BLOCKED` until
   they have a firmware-booted check of their own.
4. *New evidence, limited to the blockers.* A guest-level negative test for
   #13/#26 (a caller without authority is refused, and the refusal is observed
   from user mode), on each supported target, under real firmware.
5. *Malformed input.* A fixed, tracked corpus per parser that takes outside
   data: FAT32 (exists), the ELF loader (`load-segments`), and the VirtIO used
   ring, which the hardening document already defines as device input
   (`simpleos_complete_os_hardening.md`, "Release 1.0.0 device and application
   boundaries") `[R]`.

**Rejected.** A fuzzing campaign as the 1.0.0 bar. Nothing exists to build on,
its stopping rule would have to be invented, and a fixed corpus gives a
repeatable verdict. Fuzzing remains a reasonable later addition.

**Components.** Checks `scripts/check/check-simpleos-arm64-*.shs` named in
`doc/07_guide/platform/simpleos/qemu_system_tests.md:841-895`; kernel sources
`src/os/kernel/loader/fs_exec_spawn.spl`, `src/os/kernel/loader/cap_exec_gate.spl`,
`src/os/smf/provider_loader.spl` `[S]`. All product and test changes land in
simple-os.

**Evidence that closes it.** Every cell of the approved matrix holds a retained
`PASS` of class `qemu-real-firmware` or better, and #13 and #26 are closed in
simple-os with that evidence. **Does not count:** unit specs alone, `-kernel`
runs, a check whose permission owner is a stand-in, the closed status in this
repository's database.

**Failure behaviour.** Missing firmware is already `ERROR — nothing was
checked`, exit 2, in the real-firmware boot check (`:52,70`) `[S]`; the moved
checks keep that behaviour.

**Depends on.** OD-8, OD-9; a compiler that builds the guests (the handover
lists the admitted Stage 2 binary); simple-os access.

**Steps.**

| Step | Check |
|---|---|
| 1. Write the claim list and matrix; owner approves. | Every cell names a check or says `BLOCKED`. |
| 2. Probe one ARM64 check under the firmware chain; move the rest only if it boots. | The receipt's argv shows pflash firmware and no `-kernel`, or the probe ends `BLOCKED`. x86_64 and RISC-V cells remain `BLOCKED`. |
| 3. Add the #13/#26 guest negative test. | Refusal observed from user mode on each supported target. |
| 4. Add the ELF and VirtIO corpora. | Each corpus entry is rejected; one accepted control entry proves the parser runs. |
| 5. Reconcile the two databases. | simple-os status is the single record. |

## 7. TODO 1583 — release CI

**Two separate problems.**

*Problem A — real gate rows were red.* The run cited in the handover
(`50945849536`) did not fail in the stale step. It failed in "Fast push-tier
and contract gates on the PR range" with `FAIL — 120 row(s) checked, 3 failed:
local-shs-host-constructs local-cli-help-surface-codegen
push-runtime-api-regression` `[S]`. Each of those needs an ordinary fix.
A plain local-tier run at `367ecb61e82` on 2026-12-23 (reported by the
coordinator, not run here) failed only `local-clang-policy-native-dependency`
and `local-item5-app-runner-preflight`, because that host lacks `cmake` and
`/usr/bin/time`; none of the three rows above failed there. That run used the
plain tier, not the trusted launcher CI uses.

*Problem B — the stale step.* The last step of job `fast-gates`
(`.github/workflows/required-gates.yml:950-967`) `[R]` takes the first parent
of the tested merge commit and fails unless it equals both the event base and
the live tip of the release branch, read with `git ls-remote` at the end of the
job. Any merge into `release/1.0.0` between the creation of the merge commit
and the end of the job fails it. Measured over six hours on 2026-12-22/23
`[S]`: about 10 merges an hour (median gap 4.8 minutes), a median queue wait of
17.5 minutes (maximum 157), a median job time of 3.1 minutes; of the last 100
runs 3 succeeded, and 18 of 20 sampled completed runs failed in this step.

The step is correct. It refuses to call a tree validated when a different tree
would land. The failure rate comes from the traffic, not from the predicate.

**What "trustworthy evidence" means here.** A run counts when all of these
hold:

1. the event is `pull_request` (or `merge_group`). A `workflow_dispatch` run
   executes no range tier — the job prints "not a pull_request event, no PR
   range" (`required-gates.yml:913-914`) `[R]` — so a green dispatch run is
   vacuous and never counts;
2. every step ran and passed, including the stale step, unmodified;
3. the tree that lands is the tree the run validated. A check after the merge
   only detects a stale merge, so there are two checks. *Immediately before
   merging:* the live tip of the release branch (`git ls-remote`) equals the
   first parent of the run's merge commit; if not, do not merge. *After
   merging:* the new tip has that same first parent and the same tree as the
   run's merge commit. If the second check fails the attempt is void and no
   candidate ref is created;
4. only then is the release candidate pinned, at that tip, under `candidate/*`
   (the name `candidate/1.0.0-rc.<n>` is a proposal), a namespace that policy
   makes create-once (`.spipe/policy/vcs.sdn:41-45`; rulesets
   `spipe-vcs-v3-candidates.json` and `spipe-vcs-v3-candidate-creation.json`
   cover creation and deny update, deletion and non-fast-forward) `[R]`.
   Because the ref can never be moved or removed, it is created last, and
   creating it is an owner-only step. A
   `v*` tag is admitted only for a commit already on remote `main`
   (`.claude/rules/vcs.md`, "Pushing a release tag"), so tagging follows the
   release-promotion PR and is outside this item.

*The second required check.* The release ruleset also requires `SPipe Self
Review Admission` `[S]`. Per `.claude/rules/vcs.md` it is not created when a
PR is opened, it is invalidated by every push to the release line and it
expires after ten minutes, which is why release PRs are normally landed with
`gh pr merge --admin`. Inside a window with no other merges it can be
dispatched after the gates job is green and the PR merged normally. If it
still cannot be held green, the only exception this design allows is an admin
merge that bypasses *that check alone*: the gates job fully green, and both
checks of criterion 3 made, the first one immediately before the merge
command. Whether to allow it is part of OD-10. An admin merge with the gates
job red, pending or stale is never evidence.

**Chosen design: a candidate window.** The evidence PR is the release-candidate
PR itself (the last release-preparation change). The owner declares a short
window in which nothing else merges into `release/1.0.0` (OD-10). Inside it
the PR is synced, the job runs once with the base standing still, and the PR
is merged (see the note on the second required check above). No workflow, ruleset or predicate changes. The window has
to cover the runner queue plus one job; the measurements above size it, and
the owner sets it.

Before the window, problem A is cleared locally, so the window is not spent
discovering a red row. The local run has to match what CI runs, which is two
things: the trusted launcher, extracted from the base commit and run over
`<base>..<merge commit>` (`run-trusted-base-gate.shs --base … --ref … --tier
local --range … --jobs 8 --budget 240`, `required-gates.yml:896-903`) `[R]`,
and the background gates the job waits for afterwards (`:929-931` and the
lines after) `[R]`. The plain `run-gate-tier.shs` call at `:906-907` is only
the fallback for a base without the launcher. The local host also needs the
tools the tier expects (see the run reported above).

**Rejected alternatives.**

- *GitHub merge queue.* The workflow already carries a `merge_group` tier
  (`required-gates.yml:351-399`) `[R]`, and a queue tests exactly the tree that
  lands, which removes the race. The release ruleset has no merge-queue rule
  `[S]`, and the repository owner is a user account (`gh api users/ormastes`
  returns `User`) `[R]`. GitHub documents merge queues for organization-owned
  repositories; that restriction was recalled, not re-checked here. If the
  repository moves to an organization, this becomes the better design and the
  window is no longer needed.
- *Removing the stale step, marking it `continue-on-error`, or moving the
  `ls-remote` to the start of the job.* Each lets a tree land that no run
  validated.
- *Admin-merging past a red, pending or stale gates job and citing the run.*
  The merged tree then differs from the validated one, which is the
  stale-snapshot class
  (`doc/07_guide/infra/vcs/stale_merge_snapshot_rewind.md`).
- *Re-running only the failed job.* It reuses the same merge commit, so it
  fails again; it is harmless but useless.

**Components.** `.github/workflows/required-gates.yml` (unchanged);
`scripts/check/run-gate-tier.shs` and `scripts/check/run-trusted-base-gate.shs`
(existing); `candidate/*` policy (existing; the mutator name
`sj.stage_release_candidate` appears in `src/app/sj/lifecycle_policy.spl`, its
behaviour was not read).

**Evidence that closes it.** The run URL, its merge commit and first parent,
the tree identity of the merged tip, the `PASS — <n> row(s) checked` line, and
the candidate ref. **Does not count:** a dispatch run, a run with any step
skipped by an edit, a green run followed by a merge that fails either check of
criterion 3, a run on a PR other than the candidate.

**Failure behaviour.** If the base moves inside the window the step fails as
designed and the attempt is void; the window is repeated, the check is never
relaxed.

**Depends on.** OD-10. Items 1 and 7 land before the candidate is cut, since
they change gated sources.

**Steps.**

| Step | Check |
|---|---|
| 1. Run the trusted launcher and the background gates locally on the candidate PR range, on a host with the tier's tools; fix red rows. | `PASS — <n> row(s) checked` locally, and each background gate green. |
| 2. Owner opens the window. | No other merge appears in the release line during it. |
| 3. Sync the PR, let the job run, dispatch the admission check. Check live tip = the run's first parent, then merge at once. | Job green including the last step; after the merge, same first parent and same tree as the run's merge commit. |
| 4. Owner creates the candidate ref; record the receipt. | `git ls-remote` shows the ref at the validated commit. |

## 8. Compiler — 64-bit struct fields on 32-bit targets

Designed in the
[compiler document](../../compiler/backend/llvm_32bit_aggregate_slot_layout.md).
Summary: struct and tuple slots in the LLVM backend become 64 bits wide on
every target instead of one native word, so a field's slot no longer depends
on its type; the Cosmos runtime provides `rt_panic` and the 64-bit division
helper in its C runtime, with the policy gate's allowed list changed to match
(OD-11). The compiler item closes on executed value tests and unchanged
64-bit IR. The Cosmos image (H0) is tracked separately under item 8: the
layout defect is one known blocker of that build, and it is not shown that
fixing it is enough (see the compiler document, "An open question").

## 9. Hardware proofs and board evidence

**Formal tools.** `yosys`, `sby` and every SMT solver looked for (`z3`,
`boolector`, `yices`, `bitwuzla`, `cvc5`) are absent from this host `[S]`.

- What needs them: `scripts/check/check-riscv-rtl-sby-proof.shs` (RISC-V core
  RTL, `mode prove`, `smtbmc`) and
  `scripts/check/check-simpleos-mission-critical-prereqs.shs` `[S]`.
- **No source ties these tools to Cosmos or ARM64**, and no release 1.0.0 plan
  mentions them `[S]`. `mcdc_rt_hal_hardening.md`,
  `cosmos_openssd_production_hal.md` and `cosmos_nvme_media_policy.md` name no
  formal tool `[S]`. Whether the RTL proofs are part of the 1.0.0 scope is
  OD-12.
- Missing tools already fail: `STATUS: FAIL … reason=missing-formal-prereqs`,
  exit 1, mapped to `blocked-missing-formal-prereqs` by
  `check-simpleos-hardening-evidence-matrix.shs:478-479` `[S]`.
- `scripts/setup/setup-simpleos-formal-env.shs` only prints instructions; it
  names a no-root OSS CAD Suite route `[S]`.

*Chosen design.* If the proofs are in scope, install the tool suite without
root under `/mnt/data/toolchains/`, the way LLVM 23 is deployed
(`.claude/rules/commands.md`), pin its version and archive hash in the setup
script, and run the two existing checks unchanged. *Rejected:* a container or
a second proof flow; the checks already exist and only lack tools. Installing
third-party binaries on the shared host needs the owner's agreement (OD-12).

**Boards.**

- No physical board is available: simple-os issue #33 and
  `doc/08_tracking/bug/simpleos_physical_board_bringup_hardware_blocked_2026-08-11.md`
  `[S]`.
- Cosmos+ is an ARM32 (Zynq, Cortex-A9) board, not ARM64. Its production
  status is "BLOCKED/FAIL … H2 board proof remain required"
  (`cosmos_openssd_production_hal.md`, "Current Production Gate") `[R]`, and
  its image cannot be built while the item 7 defect is open.
- No ARM64 board is named anywhere that was searched `[S]`. ARM64 has a
  real-firmware QEMU lane (`check-simpleos-arm64-efi-real-firmware-boot.shs`),
  which is `qemu-real-firmware`, not `board`.

*Chosen design.* Board rows stay in the release record as `BLOCKED: no board`,
with the exact resume condition from the board rule (identity, boot path,
transcript). For Cosmos the existing H0/H1/H2 ladder in
`cosmos_openssd_production_hal.md` is used as it is: H0 (build) is retried
when item 7 lands and may still stop at the symbol gates, H1 (QEMU) follows a
passing H0, H2 needs the board. *Rejected:* treating the
real-firmware QEMU lane as board evidence; the rule file says a QEMU-only
result is a defect, and the handover already separates the two.

Whether 1.0.0 ships with board rows blocked, and which ARM64 board is the
target, are OD-13 and OD-14.

**Failure behaviour.** `check-simpleos-native-board-gpu-2d.shs` returns 1 for
an unattached board in a normal strict run; its exit 0 at `:108-121` is the
self-test, which expects that status `[R]`. Board rows are still read from the
verdict line (rule 2).

**Steps.**

| Step | Check |
|---|---|
| 1. Owner decides the proof scope and the install. | Recorded in the TODO. |
| 2. Install and pin the suite; run the two checks. | Each ends in its own `PASS` status line; a missing tool still ends `FAIL … missing-formal-prereqs`. |
| 3. After item 7: retry the Cosmos image (H0), then H1. | `build.shs` completes with its symbol gates unchanged except as item 7 specifies; if it stops at a gate, H0 stays `BLOCKED` with that gate named. |
| 4. Board runs when hardware exists. | Identity, boot path and transcript retained. |

## 10. Dependencies and landing order

```
OD-1 ──────────────► [1] FAT32 combined check ─────────────┐
                                                           │
[7] LLVM slot layout ··► Cosmos image (H0/H1) ──► [8] H2 ──┤  (·· necessary, not shown sufficient; H2 needs a board)
        │                                                  │
        └─ OD-11 (Cosmos runtime symbols, simple-os)       │
                                                           ▼
OD-8/9 ──► [5] security matrix ── simple-os ──► backport ──► [6] candidate window ──► rc ref ──► tag
OD-5/6/7 ► [4] performance ────── simple-os ──► backport ──┘        ▲
OD-2/3 ──► [2] GPU evidence (prepared host) ── receipts only ───────┤
OD-4 ────► [3] Windows lane ── receipts only ───────────────────────┤
OD-12 ───► [8] formal tools ── receipts only ───────────────────────┘
```

Items 2, 3 and the formal proofs produce receipts and change little or no
gated source, so they can finish before or after the candidate is cut,
provided their receipts name the candidate commit. Items 1, 5, 7 and the fixes
from item 4 change sources and must land before it.

**Landing order.**

1. Item 7 (compiler), behind its own tests. The Cosmos build is retried after
   it and tracked on its own.
2. Item 1 (branch plus the three additions).
3. Items 4 and 5 fixes in simple-os, then their backports.
4. Item 3 lane and item 2 check corrections (small, independent).
5. Item 6: local tier run, candidate window, candidate ref.
6. Evidence runs for items 2, 3, 4, 5 and 8 against the candidate commit.

## 11. What can start now without the owner

- Item 1: finish the native run; add the exclusion rule with its self-test
  fixture. The count floor and the source list wait for OD-1.
- Item 7: the census (producers, readers, allocator return convention and
  alignment per 32-bit runtime), the differential test and the IR corpus. The
  backend change follows only if the census passes.
- Item 2: record the readiness result on Thor; review the three permissive
  checks.
- Item 3: make the Windows check, its wrapper and its spec fail closed off
  Windows.
- Item 4: fix the ARM64 readiness probe; make the frame-budget check and its
  self-test refuse a budget under TCG; record TCG correctness runs.
- Item 5: draft the claim list and matrix for approval; run the one firmware
  boot probe for an ARM64 check payload.
- Item 6: run the trusted launcher and the background gates locally on a host
  that has the tier's tools, and fix red rows. Creating the candidate ref is
  not in this list; it is the owner's step.
- Item 8: nothing beyond recording the blocked status.

## 12. Owner decisions

None of these has been decided. Recommendations are the author's.

| ID | Decision | Recommendation |
|---|---|---|
| OD-1 | FAT32 check: scope (`src/os/kernel/fs/` or the two measured sources) and the fate of the fd-table spec. | Narrow to the measured sources; require the fd-table spec to build natively or list it as a named exclusion. |
| OD-2 | Who repairs Thor's CUDA/Vulkan userspace (root), or which other host is used. | Name a host; repair is not agent work. |
| OD-3 | Is Thor's integrated GPU an acceptable hardware target, or is a discrete GPU required? | State it; the existing checks differ on this. |
| OD-4 | Does `windows-hosted-runner` evidence (real window, posted input, GDI pixels; no GPU) close TODO 1579? | Accept it for window and input; keep hardware rendering as a separate blocked row. |
| OD-5 | Which performance criteria govern 1.0.0: the desktop-completion set, the hardening set, or a named subset? | Choose a subset; the two sets conflict. |
| OD-6 | May an accelerated QEMU guest pass a performance criterion, given the contract accepts only native hosts? | Decide explicitly and align the contract with the answer. |
| OD-7 | Add this user to the `kvm` group on Thor. | Yes; it only enables ARM64 guests. |
| OD-8 | Approve the security claim list and the supported targets for 1.0.0. | — |
| OD-9 | Are dynamic provider loading (#28) and TLS (#20) part of the 1.0.0 surface? | If yes they block; if no, state the exclusion in the release notes. |
| OD-10 | Declare a candidate window on `release/1.0.0`, and its length; whether an admin merge is allowed inside it when only the admission check is missing; and create the candidate ref. | Yes; size it from the measured queue wait. Allow the admin merge only with the gates job green and both tip checks of item 6. |
| OD-11 | Cosmos policy objects may reference `rt_panic` (and one 64-bit division helper) from the Cosmos C runtime, changing the "empty undefined closure" admission. | Accept; see the compiler document for the alternative. |
| OD-12 | Are the RISC-V RTL formal proofs in the 1.0.0 scope, and may the tool suite be installed on the shared host? | — |
| OD-13 | May 1.0.0 ship with board rows recorded as blocked? | — |
| OD-14 | Which ARM64 board, if any, is the 1.0.0 target? | — |

## 13. Not verified

- Every citation marked `[S]`.
- The cause of the CUDA and Vulkan failures on Thor; the CUDA failure was not
  reproduced.
- Whether the three red gate rows of run `50945849536` still fail.
- GitHub's merge-queue restriction to organization-owned repositories.
- Whether the rulesets in `.github/rulesets/` match the live repository
  settings.
- The contents of `doc/04_architecture/os/vulkan/*`,
  `simpleos_venus_gpu_stack.md` and `simpleos_qemu_host_gpu_2d.md` beyond their
  headings.
- The simple-os copies of the bug shards and its TODO database.
- Which gate tier the release procedure runs.
- That a hosted Windows runner can show and capture a real window.
- The contents of `wm_production_acceptance.spl` and
  `wm_performance_harness.spl`.
- simple-os issues other than #13, #20, #26, #28 and #29 beyond their titles.
- Directory fan-out: `scripts/check/check-directory-fanout.shs` ends `FAIL —
  1201 over limit` on this tree with and without this change; neither
  directory touched here is in its list.
