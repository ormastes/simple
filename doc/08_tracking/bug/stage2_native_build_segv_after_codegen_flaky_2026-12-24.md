# Stage 2 native-build segfaults once after the last codegen batch; the same command passes on retry

**Status:** OPEN (P2)

- Severity: P2, open
- Found: 2026-12-24, lane rel100-smf-run

## Observed

Stage 2 (efde393263a, not admitted) native-build of src/app/smf_run/main.spl exited 139 right after the last codegen-pool batch and before phase=native_compile complete. The identical command on the identical tree passed the second time. 116 modules, rss about 2.1 GiB, 5 GiB cgroup.

## Evidence

2026-12-24 rel100-smf-run: command SIMPLE_DIRECT_FAST_PATH=0 stage2-simple native-build src/app/smf_run/main.spl -o build/smfprobe/tool/simple_smf_run in worktree rel100-lanes-20261223/smf-run on top of c9e8ac34a88 plus the uncommitted commit-B tree. Last lines: [NATIVE] codegen-pool: done workers=4 passed=4 failed=0; [codegen] 4/4 rss_mib=2073; Segmentation fault (core dumped). Log kept at rel100-lanes-20261223/smf-run/build/keep/stage2_segv_build.log. No core file: core_pattern pipes to apport and /var/crash has no entry for it. Not investigated.
