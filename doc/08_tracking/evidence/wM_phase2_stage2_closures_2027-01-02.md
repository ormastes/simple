# Wave M Phase 2 Stage-2 LLVM Verification & Closures (2027-01-02)

- **Lane / Branch:** `rel100-wM-phase2` (`work/rel100-wM-phase2-stage2-closures`)
- **Admitted Pure-Simple Stage-2 LLVM Binary (`S2_WM2`):**
  - Path: `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wM2_out/stage2/x86_64-unknown-linux-gnu/simple`
  - Source SHA: `f93d6ac92b2434a926ab648890eca4039f73b76e` (`release/1.0.0`, includes PRs `#22938`, `#22939`, `#22941`, `#22946`, `#22947`, `#22959`, `#22960`, `#22978`)
  - Candidate SHA-256: `e4579aced2c94bd78b0129a45d5aa2fc8297fd2c553fde1c38a66a456f6d5a07` (confirmed via `sha256sum`)
  - Admission Identity: `540d7ab885e13091d8323502b3de17858ed1917cef90c866c8f03c7e9fdaa90f`
  - Receipts: `stage2-provenance: pure-simple`, `stage2-sanity: pass`, `admission.env status=admitted`

## Summary: 3 CLOSED (`allowed_common_global`), 2 HELD (`verification_pending`)

| # | Sev | Bug ID | Verdict | Live `S2_WM2` Result |
|---|-----|--------|---------|----------------------|
| 1 | P2 | `bug_add_rc78_ignores_flags_2026-12-23` | **CLOSED** | All 3 live CLI probes PASS: missing `--id` (`RC=1`, `Error: --id is required`), unknown `--bogus` (`RC=1`, `Error: unknown option: --bogus`), valid write (`RC=0`, wrote sealed `probe_bug_db.sdn` + `probe_bug_db.xxh3_5ac7edbb3363b203.csm`) |
| 2 | P2 | `native_function_value_forms_refused_2026-12-31` | **CLOSED** | Single-module (`7.0 10.5 10.5 10.5 3.0`, `RC=0`), cold-skeleton (`SIMPLE_FRONTEND_CACHE=0 SIMPLE_UNIT_TLDR_IMPORTS=0`) & warm-cache `file->obj` multi-module `B07_EXACT_MULTI_REPRO` (`void 2.5` / `10.5 3.0 4.0`, `RC=0`, 0 false warnings) and `B07_EXACT_MULTI_PREV` (`6.0 4.0`, `RC=0`) all PASS |
| 3 | P3 | `native_string_free_refuses_text_from_list_2026-12-31` | **CLOSED** | All 6 cases of `native_string_free_of_list_text.spl` PASS (`10 of 10` x 4, `1 of 1` x 2, `RC=0`), static/double-free guard PASS (`lit=0 first=3 second=0`), streaming owner reclaim PASS (`owner_reclaimed=8 remaining=0`), and live `phase3:streaming_source_reclaim:done` PASS (`sources=1/2 reclaimed`, `RC=0`) — all under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165` |
| 4 | P3 | `native_importer_takes_value_of_function_without_result_2026-12-31` | **HELD** (`verification_pending`) | `B12_REPRO` PASS (`() 4`, `W-UNIT-VALUE-USED count=1`) and `B12_PREV` now emits exact `W-UNIT-VALUE-USED count=2` (0 false positives), **but** `B12_PREV` printed `() () 40 56 60` (`5<<3=40`, `7<<3=56` tagged-int mismatch on imported untyped-return methods `Buf.read()` / `Buf.give(2)`) instead of `() () 5 7 60` under cold `file->obj` |
| 5 | P1 | `stage2_run_memory_grows_with_every_call_2026-12-31` | **HELD** (`verification_pending`) | Large 6,000-round reduction (`add`: 636 MB vs 983 MB; `mk`: 690 MB vs 1,754 MB; `meth`: 583 MB vs 3,360 MB), **but** 60,000 rounds still grows above the `< 64 MB` criterion (`add`: 2,522 MB / +1,886 MB; `mk`: 4,708 MB / +4,018 MB; `meth`: 3,795 MB / +3,212 MB) |

---

## Detailed Live Verification Transcripts

### 1. `bug_add_rc78_ignores_flags_2026-12-23` -> CLOSED
- Command 1: `SIMPLE_LIB=src "$S2" bug-add` -> `Error: --id is required` + usage, `BUGADD_NOID_RC=1` (PASS).
- Command 2: `SIMPLE_LIB=src "$S2" bug-add --bogus` -> `Error: unknown option: --bogus` + usage, `BUGADD_BOGUS_RC=1` (PASS).
- Command 3: `SIMPLE_LIB=src "$S2" bug-add --id=probe_wm2_2027-01-02 --severity=p3 --title="Stage-2 wM2 live bug-add probe" --file=src/app/bug_add/main.spl --date=2027-01-02 --db="$PWD/build/tmp_gate/probe_bug_db.sdn"`:
  - Output: `Added bug probe_wm2_2027-01-02 to .../probe_bug_db.sdn`
  - Exit: `BUGADD_WRITE_RC=0`
  - Artifacts: `probe_bug_db.sdn` (845 bytes, contains `probe_wm2_2027-01-02, P3, open, Stage-2 wM2 live bug-add probe, src/app/bug_add/main.spl, ...`) and `probe_bug_db.xxh3_5ac7edbb3363b203.csm` (40 bytes).
- Unit specs: `test/01_unit/app/bug_add/bug_add_dispatch_forward_args_spec.spl` (4/4 PASS), `test/01_unit/app/bug_add/bug_add_flag_validation_spec.spl` (6/6 PASS), `test/01_unit/app/bug_add/bug_add_unreadable_db_rejection_spec.spl` (2/2 PASS), `test/01_unit/compiler/backend/interpreter_file_sync_abi_spec.spl` (2/2 PASS).

### 2. `native_function_value_forms_refused_2026-12-31` -> CLOSED
- Single-module 6-form probe (`$S2 native-build --backend llvm`): `B07S_BUILD_RC=0`, output `7.0 10.5 10.5 10.5 3.0`, `B07S_RUN_RC=0`.
- Cold-skeleton multi-module `file->obj` (`SIMPLE_FRONTEND_CACHE=0 SIMPLE_UNIT_TLDR_IMPORTS=0`):
  - `B07_EXACT_MULTI_REPRO`: `B07R_BUILD_RC=0`, output `void 2.5` / `10.5 3.0 4.0`, `B07R_RUN_RC=0`, zero false-positive `W-UNIT-VALUE-USED`.
  - `B07_EXACT_MULTI_PREV` (`val f_pick = if true: f_helper else: Ops.halve`): `B07P_BUILD_RC=0`, output `6.0 4.0`, `B07P_RUN_RC=0`.
- Warm-cache multi-module `file->obj`:
  - `B07_EXACT_MULTI_REPRO`: `B07R_WARM_BUILD_RC=0`, output `void 2.5` / `10.5 3.0 4.0`, `B07R_WARM_RUN_RC=0`.
  - `B07_EXACT_MULTI_PREV`: `B07P_WARM_BUILD_RC=0`, output `6.0 4.0`, `B07P_WARM_RUN_RC=0`.

### 3. `native_string_free_refuses_text_from_list_2026-12-31` -> CLOSED
- All 6 cases of `test/fixtures/repro/goal_p2/native_string_free_of_list_text.spl` (`$S2 native-build --backend llvm`, executed with `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):
  - `SF_BUILD_RC=0`, `SF_RUN_RC=0`
  - Output: `for field 10 of 10`, `for text 10 of 10`, `index field 10 of 10`, `index text 10 of 10`, `local 1 of 1`, `parameter 1 of 1`.
- Static/literal refusal + double-free guard (`SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):
  - `SFR_BUILD_RC=0`, `SFR_RUN_RC=0`, output `lit=0 first=3 second=0`.
- Hardened streaming owner list reclaim (`OwnerSim.reclaim_owner()`, `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`):
  - `SFO_BUILD_RC=0`, `SFO_RUN_RC=0`, output `owner_reclaimed=8 remaining=0`.
- Live compiler build trace (`SIMPLE_COMPILER_PHASE_PROFILE=1 SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165 SIMPLE_FRONTEND_CACHE=0`):
  - `phase3:streaming_source_reclaim:sources:done reclaimed=1` / `reclaimed=2`, `phase3:streaming_source_reclaim:done sources=1 owners=0` / `sources=2 owners=0`, `Artifact published`, `RECLAIM_BUILD_RC=0` (zero UAF / double-free).

### 4. `native_importer_takes_value_of_function_without_result_2026-12-31` -> HELD (`verification_pending`)
- Cold-skeleton `B12_REPRO`: `B12R_BUILD_RC=0`, `W-UNIT-VALUE-USED count=1` on `k = b.plain(4)`, output `() 4`, `B12R_RUN_RC=0` (PASS).
- Cold-skeleton `B12_PREV`: `B12P_BUILD_RC=0`, `W-UNIT-VALUE-USED count=2` (exact: `plain` and `empty_ret` only, 0 false positives), **but** output was `() () 40 56 60` instead of `() () 5 7 60` (`40 = 5 << 3` and `56 = 7 << 3`: untyped-return methods `Buf.read()` and `Buf.give(2)` return tagged `RuntimeValue` ints from `lib.o` while `main.o` reads raw `i64` words; `tail_call(6)` returned `60` because `private_scale` had explicit `-> i64`). Held honestly until the cross-unit untyped-return tagging ABI mismatch is fixed and re-verified on Stage-2.

### 5. `stage2_run_memory_grows_with_every_call_2026-12-31` -> HELD (`verification_pending`)
Live `/usr/bin/time -v $S2 run` on the 3 benchmark shapes from `doc/08_tracking/bug/stage2_run_memory_grows_with_every_call_2026-12-31.md`:
- `add(a, i)`: 6,000 rounds = `636,020 kB` (5.50s, `t=996949`, RC=0); 60,000 rounds = `2,522,252 kB` (11.83s, `t=964603`, RC=0) -> delta `+1,886 MB` (~34 KB/call, down from 80–125 KB/call, still > 64 MB).
- `mk(a, i) -> P`: 6,000 rounds = `690,304 kB` (3.83s, `t=996949`, RC=0); 60,000 rounds = `4,708,308 kB` (17.53s, `t=964603`, RC=0) -> delta `+4,018 MB` (~74 KB/call, down from 195–250 KB/call, still > 64 MB).
- `Box.len_v()` + `Box.at0()` (1,000-element list): 6,000 rounds = `583,376 kB` (3.00s, `t=999985`, RC=0); 60,000 rounds = `3,794,924 kB` (17.42s, `t=999823`, RC=0) -> delta `+3,212 MB` (~59 KB/call, down from 430–510 KB/call, still > 64 MB).
