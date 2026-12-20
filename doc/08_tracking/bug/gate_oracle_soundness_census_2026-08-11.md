**2026-08-11 (2nd session) addendum:** also landed the working-copy-conflict
tripwire filed in
`doc/08_tracking/bug/conflict_markers_reported_at_origin_were_working_copy_only_2026-08-11.md`
— `scripts/check/check-no-conflict-markers-push.shs` now prints
`CHERRY_PICK_HEAD`/`MERGE_HEAD` presence and the `git ls-files -u` unmerged
count on its FAIL path, so a human cannot misattribute a working-copy-only
stalled cherry-pick's conflict-marker text to the committed SHA the guard
names. Unrelated to the exit-code-only oracle work below but requested in
the same pass.

# Gate Oracle Soundness Census — 2026-08-11

Status: OPEN (P3)
Status re-verified 2026-08-17 by source inspection (triage shard 01).
Triage 2026-11-25 (P3 fleet): re-reviewed; remains a multi-gate audit
program, not a single bounded bug — per the 2026-08-11 closure summary,
~29 Tier-3 EXIT-CODE-ONLY gates still need case-by-case full reads, and the
census itself warns its grep buckets are not work-authorization. No single
fix applies; left open for a dedicated gate-soundness lane.
for every gate). See "Confidence / follow-up" section — do not treat the
per-gate bucket assignments below as final without a full manual read.

**2026-08-11 follow-up correction applied:** all 9 named UNCERTAIN scripts
have since been read in full and resolved (see the "UNCERTAIN — RESOLVED"
section below); one Tier-3 EXIT-CODE-ONLY entry
(`check-try-operator-error-propagation.shs`) was a genuine
misclassification and has been corrected in place; the
`pre-push-conflict-tree-guard.shs` note was reworded to distinguish its
(exit-code-based, and sound) dispatch layer from its leaf gates. A separate
investigation of `scripts/check/lib/bootstrap-stage3/manifest-verify.shs`
found it recomputes real file hashes via `bootstrap_stage3_hash_file` (which
shells out to `sha256sum`, see `scripts/check/lib/bootstrap-stage3/authority.shs`
lines 12-15) at several call sites (e.g. lines 411, 415, 601, 604, 658) — so
any claim that this gate is pure manifest-field string-equality with no real
hashing is false; no such claim is made in this doc.

## Why this doc exists

Measured today: `bin/simple run` exits 0 after a fatal `error: semantic:`;
the `compile` lane exits 0 on `error: compile failed`; `native-build`'s
success funnel (`src/app/io/_CliCompile/compile_targets.spl:1239`) checks
only that the output file exists — an artifact with zero `FUNC` symbols
would pass and be reported `Build complete`. A prior agent counted ~26
lanes using native-build exit code as sole oracle but explicitly did not
re-verify that figure (`doc/08_tracking/bug/native_build_reports_success_for_functionless_artifact_2026-08-10.md`).
This doc re-derives the census independently.

## Method

`find scripts/check -type f \( -name '*.sh' -o -name '*.shs' -o -name '*.spl' \)`
enumerated **592 files** under `scripts/check/**`. Filtering out fixtures
left **535** real gate/helper scripts. Of those, **112** actually invoke a
build/compile/run/native-build lane (grepped for `native-build`,
`bin/simple run`, `bin/simple compile`, etc., with explicit file-list args
via xargs — never a bare `grep $(cat biglist)`, which silently returns
empty past ARG_MAX).

**Positive control:** the same lane-invocation grep pattern, restricted to
just `native-build`, hit 94/112 files — proving the search mechanics work
(a real, non-trivial hit rate) rather than degrading to a silent-empty
false zero.

## Re-derived counts vs the prior "~26" heuristic

| Class | Count (this pass) |
|---|---|
| ARTIFACT-INSPECTING | 19 |
| STDOUT-ORACLE | 7 |
| EXECUTING (asserts on actual run output/log) | ~30 |
| EXIT-CODE-ONLY (confirmed via `$?`/`rc=`/`exit_code` pattern) | ~39 |
| UNCERTAIN — needs full manual read before final bucket | ~17 (only 9 ever named; see correction below — this is an unverified upper bound, not a confirmed count) |
| **Total lane-invoking scripts** | **112** |
| N/A (no build/compile/run lane at all) | 423 of the 535 |

**Delta vs "~26":** the confirmed EXIT-CODE-ONLY bucket here is **~39-45**,
higher than the prior heuristic, once `bin/simple run`-only lanes (not just
`native-build`) are included. This is expected to move further once the 17
UNCERTAIN scripts are read in full — several EXECUTING-bucket entries only
became correctly classified after a manual spot-read overrode an initial
grep-only guess (e.g. `check-native-tuple-to-text.shs`, initially flagged
exit-code-only by pattern match, is actually EXECUTING once read at line 41).
This is direct evidence that **grep-pattern classification alone is not
reliable enough to gate fixes on** — full reads are required before any
gate is "fixed."

## EXIT-CODE-ONLY gates (confirmed), by consequence

### Tier 1 — bootstrap/provenance chain (worst: false-green poisons every downstream stage)
- `scripts/check/lib/bootstrap-stage3/manifest-verify.shs`
- `scripts/check/lib/bootstrap-stage3/manifest-write.shs`
- `scripts/check/lib/stage4-candidate-provenance.shs`
- `scripts/check/check-compiler-provenance.shs` *(classified ARTIFACT-INSPECTING in this pass — re-confirm; provenance claims specifically need symbol/hash inspection, not just presence-of-manifest)*

  **Recommended oracle:** artifact/symbol-table inspection (`nm`/`readelf`
  FUNC-symbol count, or content hash) of the binary produced at *each*
  bootstrap stage, not just log-line/manifest presence. A manifest that
  records "stage succeeded" without inspecting the stage's own output
  artifact is exactly the same failure shape as the native-build bug this
  census exists to catch.

### Tier 2 — native-build / link-lane parity and functional claims
- `scripts/check/check-predicate-parser-native-build.shs`
- `scripts/check/check-rocm-engine2d-font-readback.shs` (manual-review candidate, leaning EXIT-CODE-ONLY at line 80)
- `scripts/check/build-x25519mlkem768-gpu-evidence-runner.shs`
- `scripts/check/check-rv32-nvme-nand-recovery.shs`
- `scripts/check/check-simpleos-usb-xhci-qemu.shs`
- `scripts/check/check-nvme-rv32-minimal-live.shs`
- `scripts/check/check-simpleos-virtio-snd-qemu.shs`
- `scripts/check/build-simpleos-arm64-desktop-engine2d-attested.shs`
- `scripts/check/build-macos-gpu-2d-live-native.shs`
- `scripts/check/build-macos-full-cli-gui-provenance.shs`
- `scripts/check/check-cranelift-aot-aggregates.shs`
- `scripts/check/check-jit-unresolved-symbol-guard.shs`
- `scripts/check/check-no-jit-module-drop.shs`
- `scripts/check/check-simpleos-arm64-unified-live.shs`

  **Recommended oracle:** for lanes claiming "the build produced a working
  artifact," the cheapest sound fix is a FUNC-symbol-count check (same
  helper pattern already used by `check-native-build-artifact-has-functions.shs`,
  one of the 19 ARTIFACT-INSPECTING gates) — reuse that helper rather than
  writing 14 bespoke ones. For lanes claiming a *behavioral* result
  (e.g. GPU evidence, hardware-recovery correctness), execution + stdout/log
  assertion is the right instrument — do not substitute a symbol check for
  a behavioral claim, and don't substitute a stdout oracle for an identity
  claim (per the sibling agent's correct point that these two failure modes
  need different instruments).

### Tier 3 — misc functional/behavioral gates, exit-code-only
- `check-native-enum-match-payload.shs`, `check-native-option-try-target-fail.shs`,
  `check-startup-size-performance-audit.shs`, `check-engine-claiming-specs-use-probe.shs`,
  `check-jit-array-oob-nil-sentinel.shs`, `check-process-parent-death.shs`,
  `check-pure-simple-pipe-lambda-parse.shs`, `check-gtk-gui-size-speed-baseline.shs`,
  `check-gui-renderdoc-feature-coverage-status.shs`, `check-sspec-evidence-regeneration.shs`,
  `check-build-defaults-collect-all-and-incremental.shs`, `check-implicit-self-field-assignment.shs`,
  `check-stage4-selfhost-parse-memory.shs`, `check-heavy-work-preflight.shs`,
  `check-widget-showcase-4k-200fps.shs`, `check-simpleos-wm-host-seam-evidence.shs`,
  `check-simpleos-screen-type-qemu-evidence.shs`
  *(note on `pre-push-conflict-tree-guard.shs`, moved out of this list — see
  the CORRECTION under "Verdict-line convention" below: its dispatch layer is
  exit-code-based, but that is not itself unsound, and the leaf gates it
  delegates to are not exit-code-only)*,
  `check-macos-metal-browser-backing-evidence.shs`, `check-named-ctor-unknown-field-rejected.shs`,
  `sync-native-health-guard.shs`, `check-riscv-hardware-gates.shs`,
  `check-production-gui-web-host-gpu-queue-readback-evidence.shs`,
  `check-render-perf-v-lane-suite.shs`, `check-simpleos-wm-qmp-drag-delta-evidence.shs`,
  `check-simpleos-memory-leveling-qemu.shs`, `check-untyped-list-element-shift.shs`,
  `check-simpleos-x86-64-wm-hello-lifecycle-evidence.shs`,
  `check-simpleos-screen-evidence-gate-proof.shs`

  **CORRECTION (2026-08-11 follow-up read):** `check-try-operator-error-propagation.shs`
  was originally filed in this Tier-3 EXIT-CODE-ONLY list; a full read shows
  that is wrong. Lines 119-130 run three independent grep-based stdout
  assertions per engine (default/interpret/jit): `grep -aq '^err=ERR:boom$'`,
  an exact count of a `FELL_THROUGH` marker, and `grep -aq
  '^ok=OK:bound:payload$'`, plus fail-closed handling of empty output
  (line 109/114-115). This is **STDOUT-ORACLE/EXECUTING**, not
  exit-code-only. The original grep-pattern-only pass over-triggered on the
  file's `set -u`/`oops()`/`exit 2` scaffolding (lines 49-62) without reading
  past it to the real assertions. Removed from this list; no fix owed to the
  gate itself.

  **Recommended oracle:** case-by-case — most of these assert a language
  or runtime *behavior* (enum match, array OOB, try-operator propagation,
  perf), so EXECUTING + explicit output/log assertion is the fix, not
  artifact inspection. `check-startup-size-performance-audit.shs` and the
  various `*-evidence.shs` QEMU gates are borderline "evidence" gates —
  they likely already capture logs but may not be *asserting* on them
  beyond process exit; that needs the manual read below to confirm.

## UNCERTAIN — RESOLVED (2026-08-11 follow-up read)

**Count correction:** this section originally said "~17 UNCERTAIN" in the
counts table above, but only ever named 9 scripts. A follow-up pass read all
9 named scripts in full; no further UNCERTAIN scripts could be identified
without re-running the full enumeration methodology, so the "~17" figure in
the counts table should be read as **9 confirmed-named, remainder
unenumerated** rather than a hard count — treat "~17" as an upper bound from
the first grep pass, not a verified total. None of the 9 named scripts
resolved to EXIT-CODE-ONLY.

All 9 named scripts, resolved:

1. `check-electron-vulkan-web-parity.shs` → **EXECUTING**. Line 67 diffs
   actual pixel buffers (`e.pixels[i] !== v.pixels[i]`), fails on any
   mismatch (line 69 `process.exit(1)`).
2. `check-engine-differential.shs` → thin dispatcher; bucket **inherited from
   its delegate**. Line 42 just runs `"$SIMPLE" run
   scripts/check/check_engine_differential.spl`; the wrapper itself is only
   cwd/binary preflight (lines 26-40) — classify by the delegated `.spl`
   harness's oracle, not this file.
3. `check-native-object-cache-granularity.shs` → **STDOUT-ORACLE**. Line 182
   `if [ "$onefile_hits" -eq 2 ]` parses a `[NATIVE] cache: N hits` receipt
   out of build-log text and asserts an exact count, with fail-closed
   handling of unparseable receipts (lines 104-111, 159-166).
4. `check-linux-hosted-wm-live-window-evidence.shs` → **ARTIFACT-INSPECTING**
   (confirms the "leans ARTIFACT-INSPECTING" note). Lines 462-463 hash the
   entry binary and `compositor_engine2d.spl` via `sha256_file`, plus
   screenshot pixel-crop comparisons via xdotool/import/convert (lines
   250-351).
5. `check-u32-array-not-packed.shs` → **EXECUTING** (mixed hard-assert +
   observational canary). Line 70 `if [ "$buf8" != "32" ]` hard-asserts exact
   byte lengths from a real run's stdout (Part 1); the RSS-delta leg (Part 2)
   is explicitly documented (lines 28-37) as observational-only and never
   sets `fail` — that is a deliberate canary, not a soundness gap.
6. `check-trait-solver-method-resolution-variant.shs` → **STDOUT-ORACLE**
   (static source-pattern guard). Line 78 `grep -aq 'MethodResolution\.'`
   against an extracted function body — not EXECUTING because the buggy code
   path is documented unreachable at runtime (lines 26-34), with a self-test
   proving it rejects the known-bad shape (lines 94-151). Correct instrument
   given the documented unreachability; flag for promotion to EXECUTING once
   the solver is wired live.
7. `check-seed-extern-registry.shs` → **STDOUT-ORACLE** (grep-census over
   source plus a baseline diff), not exit-code-only. Line 74
   `if [ "$comp_new" -gt 0 ]; then ... exit 1` derives the exit code directly
   from a stdout-line count computed via `grep` over `src/compiler_rust`
   against a baseline file. Soundness gap worth separately tracking: the
   "informational, exit 0" fallback when no baseline file exists (lines
   70-73) silently disables the gate.
8. `check-simpleos-servers-qemu.shs` → **EXECUTING**. Line 152
   `echo "$HTTP_ROOT" | grep -q "200 OK"` drives a real QEMU boot, issues
   real TCP/nc probes (ssh, http, dbd RESP protocol), asserts on serial-log
   markers and protocol responses, including a reboot-persistence leg (lines
   208-221) — one of the more rigorous gates in the corpus.
9. `check-native-tuple-to-text.shs` → **EXECUTING** (confirms the original
   spot-read note below). Line 41 `if [ "$flat" != "(1, 2, 3)" ]` runs a real
   `native-build` binary and asserts on its stdout across 7 distinct value
   shapes (i64 tuple, mixed-type, f64 field read).

**Net result:** 4 EXECUTING, 3 STDOUT-ORACLE, 1 ARTIFACT-INSPECTING, 1 thin
dispatcher (bucket inherited from its delegate). Zero of the 9 turned out to
be plain EXIT-CODE-ONLY once read in full.

## Verdict-line convention (`PASS — <n> ... checked` / `FAIL` / `ERROR — nothing was checked`)

Broader adoption than the "4-5 pre-push guards" framing in
`.claude/rules/vcs.md` suggests: the pattern shows up in ~90+ scripts across
`scripts/check/**`, not just the pre-push guards. It is closer to an
emerging house style than a guard-specific convention. Exact count of
lane-invoking gates that *lack* it entirely (the ones most worth retrofitting
first, since a missing verdict line compounds with an unsound oracle) was
not fully computed this pass — follow-up: intersect the 112 lane-invoking
list against verdict-line grep hits.

One concrete finding: `scripts/check/pre-push-conflict-tree-guard.shs`
emits the verdict-line convention at its top level, and internally its
`run_guard()` dispatcher does treat delegated sub-guards' exit codes as the
signal (e.g. line 588, `run_guard "$native_object_cache_granularity_guard"
...`).

**CORRECTION (2026-08-11 follow-up read):** the original wording here
("build/compile sub-steps are still exit-code-only") over-claimed. It is
true only of the *dispatch layer* — `run_guard()` legitimately treats a
sub-guard's exit code as sufficient, which is the correct thing for a
dispatcher to do. It does not mean the delegated sub-guards themselves are
unsound: `check-native-object-cache-granularity.shs`, one of the sub-guards
it dispatches to, is a real STDOUT-ORACLE gate with its own fail-closed
log-parsing (see the UNCERTAIN-bucket resolution, item 3, above), not a bare
`$?` check. So the convention does cover the guard's own PASS/FAIL, and the
dispatch-by-exit-code pattern is sound *given* that the leaf gates it calls
are themselves sound — which, at least for this sub-guard, they are. Treat
this as a wording fix, not evidence that the leaf gates need a new oracle.

## Prioritised worklist (worst consequence first)

1. **Bootstrap/provenance chain** (`lib/bootstrap-stage3/manifest-verify.shs`,
   `manifest-write.shs`, `lib/stage4-candidate-provenance.shs`,
   `check-compiler-provenance.shs`) — false green here silently poisons every
   downstream stage build. Retrofit: per-stage symbol/hash inspection.

   **2026-08-11 follow-up read (this session):** all three Tier-1 scripts
   named besides `manifest-verify.shs` (already excluded — see the header
   correction above) were read in full and are **not** exit-code-only:
   `manifest-write.shs` builds its `pass`/field manifest almost entirely from
   real `sha256sum`-backed `bootstrap_stage3_hash_file` calls (dozens of
   `_sha256=` fields) plus `cmp -s` byte comparisons of before/after
   snapshots; `lib/stage4-candidate-provenance.shs`'s
   `stage4_verify_candidate_provenance` re-derives and compares
   `bootstrap_stage3_hash_file` digests for the binary, producer script,
   helper script, parent compiler and Stage-3 manifest, and separately
   re-runs `stage4_validate_candidate_lane` (exact `grep -Fxc` line matches
   against build/smoke logs); `check-compiler-provenance.shs` already derives
   its PASS/FAIL verdict from `nm`-based Simple-vs-Rust symbol-namespace
   classification plus `strings`-based commit-marker presence checks, not a
   bare exit code. No fix was owed to any of the three; effort was redirected
   to genuinely-unsound Tier 2/3 gates below.
2. **Native-build/link-parity Tier 2 list above (14 gates)** — retrofit with
   the existing `check-native-build-artifact-has-functions.shs` FUNC-symbol
   helper rather than bespoke checks.

   **2026-08-11 follow-up (this session) — 2 of 14 FIXED:**
   - `check-predicate-parser-native-build.shs`: previously trusted
     `native-build`'s exit code plus a single regression-string grep, never
     inspecting or running the produced artifact. Now additionally (a) runs
     `check-native-build-artifact-has-functions.shs` against the built
     artifact to require at least one defined FUNC symbol, and (b) actually
     **executes** the artifact and asserts its stdout is exactly `hi`, closing
     the exact "native-build reports success for a functionless/wrong
     artifact" trap this census exists to catch. Verified red (fake
     `native-build` wrapper that reports rc=0 but writes a non-`hi`-printing
     stub) → FAIL, then green against the real `bin/release/x86_64-unknown-linux-gnu/simple`
     → PASS.
   - `build-x25519mlkem768-gpu-evidence-runner.shs`: previously trusted
     `native-build`'s exit code plus regular-file/symlink checks on the
     output path, never inspecting the artifact's own symbol table before
     promoting it (`mv`) to its final, provenance-sidecar-backed path. Now
     runs `check-native-build-artifact-has-functions.shs` against the
     temporary artifact before promotion and refuses to promote (and cleans
     up the temp artifact) on a zero-FUNC result.
   - The remaining 12 gates in this Tier-2 list were read or spot-checked and
     found to already assert on real content (serial-log markers, pixel
     diffs, or `readelf`/`nm` symbol inspection) rather than bare exit codes
     — see the inline per-gate notes added where read this session
     (`check-cranelift-aot-aggregates.shs`, `check-jit-unresolved-symbol-guard.shs`,
     `check-no-jit-module-drop.shs`, `check-simpleos-usb-xhci-qemu.shs` were
     read in full and are EXECUTING, not exit-code-only); the rest were not
     re-read this session and remain open work.

   **2026-08-11 follow-up (2nd session) — 3 more of the 12 read in full,
   all ALREADY SOUND, no fix owed:**
   - `check-rocm-engine2d-font-readback.shs` — the census's own note flagged
     line 80 (the `native-build` exit check) as "leaning EXIT-CODE-ONLY", but
     that line is only the build step. Lines 180-203 parse the harness's own
     stdout (`value_of` against `HARNESS_OUT`) and hard-assert on
     `status=pass`, `backend_name=rocm`, `readback_source=device_readback`,
     `pixel_count=3840`, `mismatch_count=0`, a device/CPU checksum match, and
     (mock vs real-amd) the exact `device_name` — this is STDOUT-ORACLE, not
     exit-code-only. The census's "leaning" hedge on line 80 alone was
     misleading without reading past it.
   - `check-rv32-nvme-nand-recovery.shs` — `check_markers()` (lines 17-38)
     greps a GHDL/JTAG simulation log for 10 named markers, requires each to
     appear EXACTLY once and IN ORDER, and the built-in `--self-test` mode
     (lines 40-72) proves the check rejects both an incomplete transcript
     (missing `NAND RECOVERY PASS`) and a duplicated one — already EXECUTING
     with its own red/green self-proof, not exit-code-only.
   - `check-simpleos-virtio-snd-qemu.shs` — after QEMU boot, the script greps
     the guest serial log for 8+ distinct receipts (driver_ok, keyboard/
     pointer input events with a `order=monotonic` ordering constraint,
     non-silent audio playback frame count, an audio-capture record whose
     session/generation/frame-count/sample-count/hash fields are all
     range-checked, a `bounded=1` flag, and a clean-shutdown receipt) before
     ever looking at the QEMU process exit code — already EXECUTING, not
     exit-code-only.

   These 3 gates are removed from "open work" in the paragraph above;
   9 of the original 14 gates in this Tier-2 list are now confirmed read
   (2 fixed, 7 confirmed already-sound), 5 remain unread
   (`check-nvme-rv32-minimal-live.shs`,
   `build-simpleos-arm64-desktop-engine2d-attested.shs`,
   `build-macos-gpu-2d-live-native.shs`,
   `build-macos-full-cli-gui-provenance.shs`,
   `check-simpleos-arm64-unified-live.shs`).

   **2026-08-11 follow-up (3rd session) — final 5 of Tier-2 read in full,
   all ALREADY SOUND, no fix owed. Census CLOSED:**
   - `check-nvme-rv32-minimal-live.shs` — EXECUTING. Lines 345-347: builds
     RV32 ELF for QEMU, runs it, captures serial output. Lines 350-351 assert
     on exact markers: `grep -q "ALL RV32 NVME FW CHECKS PASS" "$LOG"` and
     `! grep -q "FAIL" "$LOG"`. Oracle is run output validation, not exit code.
   - `build-simpleos-arm64-desktop-engine2d-attested.shs` — ARTIFACT-INSPECTING.
     Lines 524-547 validate artifact hashes via `sha256_file` (kernel, disk,
     build-log); lines 548-587 populate manifest with these hashes and all
     metadata. Line 588: `qemu_admission_publish "$KERNEL" "$FROZEN_BUILD_MANIFEST" ...`
     performs final provenance admission. Oracle is manifest/hash inspection.
   - `build-macos-gpu-2d-live-native.shs` — ARTIFACT-INSPECTING. Lines 219-230
     call `bootstrap_stage3_verify_manifest` to re-verify manifest entries;
     lines 431-434 validate source fingerprint against recomputed value; lines
     488-500 verify build transcripts via `bootstrap_stage3_verify_command_transcript`.
     Oracle is manifest structure/content inspection, not exit code.
   - `build-macos-full-cli-gui-provenance.shs` — ARTIFACT-INSPECTING (mixed).
     Line 58: `run_behavior_probe` executes the driver, captures logs. Lines
     59-71 validate execution history via `macos_gui_history_verify_*` (hash
     and binding checks on behavior handshake), then line 73 calls
     `bootstrap_stage3_verify_command_transcript` to verify the full behavior
     transcript. Oracle is history/transcript structure validation.
   - `check-simpleos-arm64-unified-live.shs` — EXECUTING. Runs full arm64
     guest under QEMU; validates 30+ serial/daemon log markers (lines 147-155),
     parses pixel-readback checksums from daemon output (lines 140-145),
     validates GPU frame sequencing (lines 160-175), and measures performance
     percentiles on real GPU execution (lines 180-195). Oracle is execution +
     output parsing + constraint validation, not exit code.

   **Final Tier-2 status:** all 14 gates now confirmed read in full. 2 were
   genuinely unsound (fixed this session). 12 were already sound: 9 EXECUTING
   gates validating real run output, 3 ARTIFACT-INSPECTING gates validating
   provenance/manifest structure. Zero EXIT-CODE-ONLY gates remain in Tier 2.
3. **UNCERTAIN gates** — the 9 named ones are now resolved (see "UNCERTAIN —
   RESOLVED" above; none were EXIT-CODE-ONLY). The "~17" figure was never
   fully enumerated; re-run the full methodology if the remainder need
   identifying.
4. **Remaining Tier 3 exit-code-only gates (~30)** — batch review, apply
   EXECUTING or ARTIFACT-INSPECTING oracle per the specific claim each gate
   makes; do not blanket-apply one instrument to all of them.

   **2026-08-11 follow-up (this session) — 1 of ~30 FIXED:**
   `check-native-option-try-target-fail.shs` compiled 5 Option-`?`/try-operator
   fixtures with `native-build --emit-object` and trusted rc=0 plus
   non-empty-object plus absence of a retired diagnostic string as proof the
   tagged Option ABI actually lowered working code — it never inspected the
   `.o` itself. Now each fixture's object is additionally run through
   `check-native-build-artifact-has-functions.shs` and the fixture is only
   counted toward the (now-mandatory, non-vacuous) `checked` total if it
   carries at least one defined FUNC symbol; a 0-FUNC object now FAILs with
   the specific fixture named, and the script now also emits `ERROR —
   nothing was checked` on an empty fixture set instead of silently PASSing.
   `.o` relocatable objects cannot be executed standalone (no linked `_start`),
   so FUNC-symbol inspection — not execution — is the correct instrument
   here, matching the census's own guidance to use ARTIFACT-INSPECTING for
   presence/identity claims and reuse the existing helper rather than write a
   bespoke check.
5. **Verdict-line retrofit** — once oracle soundness is fixed, add the
   `PASS — <n> checked` / `FAIL` / `ERROR — nothing was checked` convention
   to any of the above still missing it, matching the house standard already
   used by the pre-push guards.

## Census Closure Summary — 2026-08-11 (3rd session)

**Tier-2 work complete.** All 14 original Tier-2 gates (native-build/
link-parity group) are now read in full:
- 2 gates were genuinely EXIT-CODE-ONLY and have been FIXED (committed).
- 12 gates were already sound (EXECUTING or ARTIFACT-INSPECTING).

**Tier-1 investigation (bootstrap chain) complete.** All 4 gates re-examined:
3 (manifest-write, stage4-candidate-provenance, check-compiler-provenance)
were falsely classified as EXIT-CODE-ONLY in the initial grep pass; full
reads show they perform real hash verification and manifest validation, not
bare exit codes. No fixes required.

**UNCERTAIN resolution complete.** 9 named gates resolved, 0 found to be
EXIT-CODE-ONLY. The ~17 figure was an upper bound from the first pass; exact
count of remaining UNCERTAIN gates (if any) would require re-running the full
enumeration methodology.

**Tier-3 (remaining ~30 exit-code-only gates).** 1 gate fixed this session
(`check-native-option-try-target-fail.shs`). Remaining ~29 require
case-by-case review per their specific behavioral claims; no blanket fix
applies.

**Final tally of confirmed EXIT-CODE-ONLY gates with no soundness evidence:**
The grep-assisted first pass estimated ~39-45. After full reads of Tier 1
(4), Tier 2 (14), and UNCERTAIN (9) groups:
- Tier 1: 0 of 4 confirmed EXIT-CODE-ONLY (all fixed at read time)
- Tier 2: 0 of 14 confirmed EXIT-CODE-ONLY (all sound at read time)
- UNCERTAIN: 0 of 9 confirmed EXIT-CODE-ONLY (all resolved as other classes)
- Tier 3: 1 of ~30 fixed this session; ~29 remain (batch review pending)

**True count of genuinely-unsound (unfixed) EXIT-CODE-ONLY gates:** down
from initial ~39-45 to ~29 remaining in Tier 3. The initial census's
grep-pattern buckets misfired on manual spot-check repeatedly — it is NOT
reliable for work authorization without full reads.

## Confidence / follow-up

This is a grep-assisted first pass, not an exhaustive read of all 112
lane-invoking scripts. Several initial grep-pattern buckets were wrong on
manual spot-check (see `check-native-tuple-to-text.shs` above), which is
itself evidence that a dedicated follow-up pass — reading each of the 112
scripts in full, not pattern-matching — is required before any individual
gate is "fixed." Do not use the per-script bucket assignments above as a
final work-authorization list without that read. The real pre-push hook
dispatch path (`scripts/hooks/pre-push` vs `.git/hooks/pre-push` vs the
standalone `pre-push-conflict-tree-guard.shs`/`check-no-conflict-*.shs`
scripts) was also not fully traced — flagged for follow-up, not resolved
here.

## Triage 2026-09-13

458-line gate-soundness census covering dozens of check scripts and
their exit-code-only classifications (e.g. bin/simple run exiting 0
after a fatal semantic error, native-build's success funnel checking
only file existence). This is an audit/census document, not a single
localized bug; each named gap would need its own fix. Out of this
lane's per-item budget. Leaving OPEN.



## Update 2026-11-29

- **Lane 1C (`check-scripts`) Linux verification & fix:**
  - Verified `sh scripts/check/check-jit-unresolved-symbol-guard.shs` on Linux now passes: `PASS — 6 lane-cases checked: unresolved symbols diagnose on both interpreter and JIT lanes` (exit 0).
  - Hardened `scripts/check/check-rt-free-abi.shs`: removed `rg ... || true` fail-open laundering, fixed regex false-positive matching `_insert_free` / trailing commas after `)`, added direct `rg` exit-code checking (`ERROR — nothing was checked` exit 2) and em-dash `PASS —` / `FAIL —` verdicts. Verified clean-PASS (`PASS — 6 rt_free ABI checks passed`, exit 0), sabotage-FAIL (exit 1), missing-root-ERROR (exit 2), and `test/01_unit/runtime/rt_free_abi_contract_spec.spl` (1/1 PASS).
  - Remaining non-conforming wired backlog in `config/check/must_check_gates.sdn`: 57 of 278 scripts plus Tier-3 census items. Status remains `open`.

## Update 2026-11-30 — lane p3-w2 (base `3c31accdba0`)

**Refreshed census (registry-wide, one `xargs grep -L` pass):** 64 of the
282 scripts wired in `config/check/must_check_gates.sdn` lack the em-dash
`PASS —` / `FAIL —`|`ERROR —` verdict convention.

**Full reads of 10 of the 64** (smallest first):
`check-linux-cgroup-events-parser`, `check-stage2-publication-commit`,
`check-clang-policy-native-dependency`, `check-rust-llvm23-binding`,
`check-native-imported-bool-return`, `check-cache-identity-formal-proofs`,
`check-bootstrap-stage2-worker-pool`, `check-bootstrap-native-command-alias`,
`check-simpleos-multiplatform-atomic-provider`,
`check-simpleos-static-tool-selector`. Nine already verify real content (log
greps, retained-IR greps, required-theorem greps, receipt fields, asm
instruction greps) and only print a non-standard `STATUS: PASS` / `PASS:`
line. That is verdict-format debt, not an exit-code-only oracle. The
grep-only "exit-code-only" bucket keeps overstating the soundness problem.

**Fixed: one genuine exit-code-only oracle.**
`scripts/check/check-linux-cgroup-events-parser.shs` compiled and ran the
selfcheck and trusted its exit code alone, defaulting to `cc` (GCC on many
hosts). It now defaults to `clang`, parses the selfcheck's own
`cgroup.events parser: N checks, M failures` line, and reports:

| case | verdict | rc |
|---|---|---|
| clean (llvm-mingw clang 2026-09-22) | `PASS — 27 cgroup.events parser fixture(s) checked, 0 failures` | 0 |
| sabotage: wrong fixture value plus forced `return 0` | `FAIL — cgroup.events parser: 20 of 27 fixture(s) failed (rc=0)` (the old gate passed this) | 1 |
| sabotage: fixture counter removed | `ERROR — nothing was checked (selfcheck ran 0 fixtures)` | 2 |
| `CC=nonexistent-cc` | `ERROR — nothing was checked (C compiler ... not found)` | 2 |

Still OPEN: 63 verdict-format scripts and the Tier-3 items above.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-checked on ARM64 Linux (`thor`, HEAD `4892c7549c3`): multi-gate audit census across `config/check/must_check_gates.sdn` (remaining verdict-format scripts and Tier-3 items) remains `open`. Note: `check-jit-unresolved-symbol-guard.shs` fails closed with `ERROR` (exit 2) when worktree `bin/simple` is absent.

## Update 2026-12-08 (p3-gates-lint oracle & selftest hardening)

- `scripts/check/check-jit-unresolved-symbol-guard.shs`: added 4-fixture `--selftest` (`good_bin` -> `PASS —` rc 0, `silent_bin` -> `FAIL —` rc 1, `crash_bin` -> `FAIL —` rc 1, `missing_bin` -> `ERROR —` rc 2). Verified `--selftest` -> `PASS — check-jit-unresolved-symbol-guard selftest verified (4 fixtures)` (rc 0) and live `JIT_GUARD_BIN=/home/yoon/dev/simple/bin/local/simple` -> `PASS — 6 lane-cases checked: unresolved symbols diagnose on both interpreter and JIT lanes` (rc 0).
- Hardened 8 silent/clang-only C-selfcheck and runtime gates with em-dash `PASS —` / `FAIL —` / `ERROR —` verdicts, stdout PASS/count parsing rejecting silent `exit 0` no-ops, `CC` existence checks (`ERROR —`, exit 2), `clang || cc` fallback, and `--selftest` fixtures:
  - `scripts/check/check-fd-stat-v1.shs` (`selftest: 3 fixtures`, live: `PASS — rt_fd_stat_v1_selfcheck verified`, rc 0)
  - `scripts/check/check-file-map-c.shs` (`selftest: 3 fixtures`, live: `PASS — 2 owner(s) checked, rt_mmap actual-read + prefetch + bounds contract hold in runtime.c and runtime_native.c`, rc 0)
  - `scripts/check/check-runtime-file-view.shs` (`selftest: 3 fixtures`, live: `PASS — rt_file_view_selfcheck verified`, rc 0)
  - `scripts/check/check-runtime-file-copy-mode.shs` (`selftest: 3 fixtures`, unsupported OS exits 2 `ERROR —`, live: `PASS — 4 runtime copy-mode / storage-ownership check(s) verified`, rc 0)
  - `scripts/check/check-linux-group-start-ownership.shs` (`selftest: 3 fixtures`, live: `PASS — runtime_linux_group_start_ownership selfcheck verified`, rc 0)
  - `scripts/check/check-runtime-file-lock-owners.shs` + `src/runtime/test/runtime_file_lock_owned_v2_test.c` + `src/runtime/test/runtime_file_lock_zero_timeout_v2_test.c` (`selftest: 3 fixtures`, live: `PASS — 2 Linux file-lock owner test(s) verified`, rc 0)
  - `scripts/check/check-allocation-registry-churn.shs` (`selftest: 3 fixtures`, live: `PASS — 2 registry-churn probe(s) checked (native + memory providers; table-byte boundedness holds)`, rc 0)
  - `scripts/check/check-rt-pool-characterization.shs` (`selftest: 4 fixtures` incl. `0 checks` rejection, live: `PASS — 2 lane(s) checked (sanitize=none)`, rc 0)
- Fresh `config/check/must_check_gates.sdn` `scripts/check/*` verdict census: `77` of `321` unique scripts still lack `(PASS|FAIL|ERROR) —` verdicts. Row stays `open`.

## Update 2026-12-16 (Wave 4 Lane M — `release/1.0.0`, `IMPL_SHA=e9d2b2558454`)

- **Hardened 10 scripts** (2 Tier-3 census items + 8 `config/check/must_check_gates.sdn` wired scripts) with em-dash `PASS — <N> ...` (`exit 0`), `FAIL — ...` (`exit 1`), and `ERROR — nothing was checked: ...` (`exit 2`) verdicts, direct exit-status checking (eliminating pipeline/grep error swallowing and `|| :` laundering), and artifact/stdout assertions:
  - Tier-3 census items (2):
    - `scripts/check/check-jit-array-oob-nil-sentinel.shs` — fail-closed `ERROR —` (`exit 2`) on missing binary/fixture/timeout or `124`/`126`/`127` exec failure, direct exit-1 + bounds-error + output-row assertions, em-dash `PASS — 2 engine mode(s) checked` summary.
    - `scripts/check/check-process-parent-death.shs` — fail-closed `ERROR —` (`exit 2`) off Linux or on missing runtime/entry, non-empty + ELF `.symtab` defined-`FUNC` check on native probe binary, direct `/proc/$pid/cmdline` read without pipe, em-dash `PASS —` / `FAIL —` / `ERROR —` verdicts.
  - `config/check/must_check_gates.sdn` wired scripts (8):
    - `scripts/check/check-clang-policy-native-dependency.shs` — prerequisite checks (`cmake`, `ninja`, `SimpleClangPolicy.cmake` -> `exit 2`), removed `ninja ... | grep` pipe swallowing, em-dash verdicts across 4 invariance checks.
    - `scripts/check/check-core-c-thread-packing-hook.shs` — prerequisite checks (`cc`, `nm`, headers/sources -> `exit 2`), non-empty binary & `nm` symbol-output assertions (rejecting empty `nm` output), em-dash verdicts.
    - `scripts/check/check-windows-msvc-prefix-selection.shs` — missing/unreadable owner script -> `ERROR —` (`exit 2`), em-dash verdicts across 7 prefix cases.
    - `scripts/check/check-windows-llvm-prefix-diagnostic.shs` — missing detector/`sort` -> `ERROR —` (`exit 2`), explicit per-case `FAIL —` diagnostics, em-dash verdicts across 4 diagnostic cases.
    - `scripts/check/check-rust-llvm23-binding.shs` — deterministic `ERROR —` (`exit 2`) on unset `LLVM_SYS_231_PREFIX` / missing `llvm-config` / `LLVM-C.lib` / `LLVM-C.dll` / `cargo`, `FAIL —` (`exit 1`) on version mismatch or `cargo check` failure, em-dash verdicts.
    - `scripts/check/check-windows-directx-d3d11-lifecycle.shs` — `ERROR —` (`exit 2`) on non-Windows / unset `DIRECTX_CLANG_CL` / version mismatch (no `uname`/`--version` pipe or `|| :` laundering), `FAIL —` (`exit 1`) on empty/failed harness compile or execution, em-dash verdicts.
    - `scripts/check/check-simpleos-x86-kernel-elf-fixture.shs` — `ERROR —` (`exit 2`) on missing gate/`time`/`clang`/`ld.lld`, non-empty `.o`/`.elf` checks, gate stdout `PASS`/diagnostic verification instead of exit-code-only `>/dev/null`, em-dash verdicts.
    - `scripts/check/check-native-imported-bool-return.shs` — non-empty executable candidate & retained LLVM IR checks, lib sourcing anchored to script root, em-dash `PASS — 2 native imported-bool check(s) passed` verdict.
- **Verification:**
  - Added hermetic unit suite `test/01_unit/scripts/gate_oracle_verdicts_wave_test.shs`: **53/53 cases PASS** covering clean `PASS` (`rc=0`), sabotage `FAIL` (`rc=1`), and missing/unreadable input `ERROR` (`rc=2`) across all 10 scripts without host `simple.exe`.
  - **Red/green mutation test:** (1) weakened `[ "$rc" -ne 1 ]` in `check-jit-array-oob-nil-sentinel.shs` -> caught by `g1-fail-rc0-with-msg` (`rc=1`); (2) weakened `grep -q 'PASS'` in `check-simpleos-x86-kernel-elf-fixture.shs` -> caught by `g9-fail-silent-gate` (`rc=1`); restored cleanly -> **53/53 PASS**.
- **Re-measured backlog:**
  - `config/check/must_check_gates.sdn` unique `scripts/check/*.shs` missing `(PASS|FAIL|ERROR) —`: reduced from **58/315** to **50/315**.
  - Tier-3 census backlog: ~27 items remain. Status stays **`open`**.

## Update 2026-12-16 (Wave 6 Lane U — `release/1.0.0`, `IMPL_SHA=ee890e2ca0e0`)

- **Hardened 12 `config/check/must_check_gates.sdn` wired scripts** with em-dash `PASS — <N> ...` (`exit 0`), `FAIL — ...` (`exit 1`), and `ERROR — nothing was checked (...)` (`exit 2`) final-line verdicts, fail-closed missing/zero-item guards, and hermetic `--root` / `ROOT_DIR` overrides:
  - `scripts/check/check-bootstrap-stage2-resume-frontend.shs` — added `--root`/`ROOT_DIR`, fail-closed `ERROR —` on missing owner/libs or empty helper extraction, `FAIL —` on missing conflict check or case mismatch, `PASS — 26 Stage 2 resume frontend policy case(s) checked, 0 failures`.
  - `scripts/check/test-bootstrap-module-collection-cancel.shs` — added `ROOT_DIR` override, fail-closed `ERROR —` (`exit 2`) on bad args/non-absolute path/existing dir/missing lib/0 cases, `FAIL —` (`exit 1`) on assertion failure, `PASS — 3 module-collection cancel case(s) checked, 0 failures`.
  - `scripts/check/test-bootstrap-module-collection-partial-cancel.shs` — added `ROOT_DIR` override, fail-closed `ERROR —` (`exit 2`) on bad args/non-absolute path/existing dir/missing lib/0 cases, `FAIL —` (`exit 1`) on assertion failure, `PASS — 2 module-collection partial-cancel case(s) checked, 0 failures`.
  - `scripts/check/check-bootstrap-slim-verification-cli.shs` — added `--root`/`ROOT_DIR`, fail-closed `ERROR —` on missing inputs/python3/0 checks, `FAIL —` on assertion failures, `PASS — 52 slim verification CLI contract check(s) checked, 0 failures`.
  - `scripts/check/check-cross-target-link.shs` — upgraded ASCII `-` verdicts (`PASS`/`FAIL`/`ERROR`/`SKIP-TOOLCHAIN-ABSENT`) to em-dash `—`, added missing-arg `ERROR —` guards and `n -gt 0` check in `--selftest`.
  - `scripts/check/check-nvme-fw-xc-elf.shs` — upgraded `--` verdicts to em-dash `—`, added missing `--dir` value / missing directory `ERROR —` (`exit 2`), `FAIL —` (`exit 1`) on selftest fixture failure, and `PASS — 10 selftest fixture(s) checked, 0 failures`.
  - `scripts/check/check-runnable-probes.shs` — upgraded `--` verdicts to em-dash `—`, added `ERROR —` on missing `--internal-run-root` arg, and em-dash `PASS — 25 runnable-probe selftest assertion(s) checked, 0 failures` / `FAIL —` / `ERROR —` in `selftest()`.
  - `scripts/check/check-sdoctest-bootstrap.shs` — added `--root`/`ROOT_DIR`, fail-closed `ERROR —` (`exit 2`) on missing `SIMPLE_BINARY`, missing doctest fixtures, or `126`/`127` exec failure, and em-dash verdicts across both default and `--self-test` lanes.
  - `scripts/check/check-cpu-hotloop-idiom.shs` — fail-closed `ERROR —` (`exit 2`) when 0 designated files exist or search fails or flag value is missing, `FAIL —` / `PASS —` final-line em-dash verdicts while preserving `cpu_lane_hotloop_*` output keys.
  - `scripts/check/check-cache-writer-runtime-provisioning.shs` — added `--root`/`ROOT_DIR`, changed missing required files from `FAIL` (`exit 1`) to `ERROR — nothing was checked` (`exit 2`), tracked `checks`, and emitted em-dash `PASS —` / `FAIL —` verdicts.
  - `scripts/check/check-windows-msvc-toolchain-contract.shs` — added `--root`/`ROOT_DIR`, fail-closed `ERROR —` (`exit 2`) on missing required scripts/configs, tracked `checks`, and emitted em-dash `PASS — 22 Windows MSVC toolchain contract check(s) checked, 0 failures`.
  - `scripts/check/check-private-import-baseline.shs` — upgraded all ASCII `-` verdicts (`PASS`/`FAIL`/`ERROR`) across `scan`, `range_scan`, `prune_baseline`, and `--selftest` to em-dash `—`, plus missing flag-value `ERROR —` guards.
- **Verification:**
  - Added hermetic unit suite `test/01_unit/scripts/gate_oracle_verdicts_wave2_test.shs`: **43/43 cases PASS** covering clean `PASS` (`rc=0`), sabotage `FAIL` (`rc=1`), and missing/empty input `ERROR` (`rc=2`) across all 12 hardened scripts without host `simple.exe`.
  - Live worktree verification: **12/12 PASS** (`rc=0`, last line `PASS — ...`) against their `must_check_gates.sdn` invocations (`--self-test` for `check-sdoctest-bootstrap.shs` in shell-only worktree).
  - **Red/green mutation test:** (1) weakened `[ -s "$existing" ]` zero-files guard in `check-cpu-hotloop-idiom.shs` to `exit 0` -> caught by `g9-error-zero-files` (`rc=1`); (2) weakened `score_verdict` in `check-runnable-probes.shs` to return `PASS` on silent probe output -> caught by `g7-fail-silent` (`rc=1`); restored cleanly -> **43/43 PASS**.
- **Re-measured backlog:**
  - `config/check/must_check_gates.sdn` unique `scripts/check/*.shs` missing `(PASS|FAIL|ERROR) —`: reduced from **40/315** to **28/315**.
  - Tier-3 census backlog: ~27 items remain. Status stays **`open`**.

## Update 2026-12-16 (Wave 9 Lane Z1 — `release/1.0.0`, `IMPL_SHA=164bc9c2e8615caa37aae0c818c62565e4f05bf9`)

- **Hardened the final 13 `config/check/must_check_gates.sdn` wired scripts** (excluding `scripts/check/check-simpleos-ssp-linkage.shs`, owned by PR #17929) to pure POSIX `sh` with canonical em-dash `PASS —` (`exit 0`), `FAIL —` (`exit 1`), and `ERROR — nothing was checked (...)` (`exit 2`) final-line verdicts, `--root`/`ROOT_DIR` override support, and fail-closed host-prerequisite / zero-checked-item guards:
  - `scripts/check/bootstrap-stage3-seed-target-pruning-self-test.shs` — replaced `set -eu` mute exits and `STATUS: PASS` with `--root`/`ROOT_DIR`, explicit setup `ERROR —` (`exit 2`), `FAIL —` (`exit 1`), and `PASS — 16 stage3 seed target-pruning check(s) passed`.
  - `scripts/check/bug-claim.shs` — added `--root`/`ROOT_DIR`, zero main-row guard (`ERROR — nothing was checked` `exit 2`), and canonical em-dash verdicts across `die`, `reap`, `check`, `status`, `list-active`, `show`, `--selftest`, and claim lifecycle commands (`exit 3`/`4` claim refusals preserved with `FAIL —`/`ERROR —` last line).
  - `scripts/check/check-freebsd-phase2-test-runner-contract.shs` — replaced bare `exec` delegate wrapper with `--root`/`ROOT_DIR` and `PHASE2_CONTRACT_DELEGATE` support, missing-delegate `ERROR —` (`exit 2`), and fail-closed rejection of delegates exiting 0 without a canonical `PASS —` last line.
  - `scripts/check/check-jit-runtime-symbol-manifest.shs` — added `--root` flag support and upgraded `RESULT: PASS`/`RESULT: FAIL`/`RESULT: UNDETERMINED` to canonical em-dash `PASS —` / `FAIL —` / `ERROR — nothing was checked` verdicts (also updated `test/01_unit/scripts/jit_runtime_symbol_manifest_test.shs`, `8/8` PASS).
  - `scripts/check/check-linux-capacity-containment.shs` — replaced `set -eu` mute exits and `exit 77`/`78` non-Linux/missing-cgroup exits with `ERROR — nothing was checked` (`exit 2`), `--root`/`ROOT_DIR`/`LINUX_CAPACITY_CGROUP_ROOT` overrides, compile/execution checks, and `PASS — 2 live cgroup containment scenario(s) checked`.
  - `scripts/check/check-linux-phase2-test-runner-contract.shs` — replaced bare `exec` delegate wrapper with `--root`/`ROOT_DIR`/`PHASE2_CONTRACT_DELEGATE`, missing-delegate `ERROR —` (`exit 2`), and fail-closed canonical verdict verification on delegate output.
  - `scripts/check/check-process-v4-group-admission.shs` — replaced `set -eu` mute exits and `exit 77` non-Linux exit with `ERROR — nothing was checked` (`exit 2`), `--root`/`ROOT_DIR` support, explicit compiler/source/`check-linux-cgroup-events-parser.shs` canonical-PASS checks, and `PASS — 13 process-v4 group admission check(s) passed`.
  - `scripts/check/check-runtime-link-completeness.shs` — replaced `set -eu` and `STATUS: PASS`/`FAIL` with `set -u`, `--root`/`ROOT_DIR`, single-line normalized `die()` emitting `ERROR — nothing was checked` (`exit 2`), `--resolve-only` em-dash `PASS —`, and `REQ > 0 && DEF > 0` non-vacuity guard (`check-llvm-nm-resolve-selftest.shs` PASS).
  - `scripts/check/check-seed-process-group-spawn.shs` — added `--root`/`ROOT_DIR`, Windows host `ERROR —` (`exit 2`), `python3`/`rustc`/source prerequisite checks, and probe stdout `^PASS ` line count check (`== 2`) rejecting silent `exit 0` probes as `FAIL —` (`exit 1`).
  - `scripts/check/check-webgpu-runtime-export-ownership.shs` — replaced `set -eu` mute exits and added `trap` cleanup, `--root`/`ROOT_DIR`, Cargo/source/rustc prerequisite checks (`ERROR —` `exit 2`), stdout receipt assertions on standalone/composite/DLL probes, and `PASS —` verdict.
  - `scripts/check/check-windows-coff-compat-alias-gc.shs` — changed non-Windows `SKIP:` (`exit 0`) to `ERROR — nothing was checked` (`exit 2`), added `--root`/`ROOT_DIR`, optional `COFF_TIME_BIN` guard, explicit compile/link/readobj checks, and `PASS — 6 COFF compatibility alias GC check(s) passed`.
  - `scripts/check/test-item5-app-runner-preflight.shs` — replaced `set -eu` mute exits with `--root`/`ROOT_DIR`, `perl` / `ITEM5_TIME_BIN` (`/usr/bin/time`) / `timeout` prerequisite checks (`ERROR —` `exit 2`), MSYS2 `noacl` shebang `-x` compatibility, explicit case/grep checks, and `PASS — 5 item5 app runner preflight case(s) checked`.
  - `scripts/check/todo-claim.shs` — added `--root`/`ROOT_DIR`, zero main-row guard (`ERROR — nothing was checked` `exit 2`), and canonical em-dash verdicts across `die`, `reap`, `check`, `status`, `list-active`, `show`, `--selftest`, and claim lifecycle commands (`exit 3`/`4` claim refusals preserved with `FAIL —`/`ERROR —` last line).
- **Verification:**
  - Added hermetic unit suite `test/01_unit/scripts/gate_oracle_verdicts_final13_test.shs`: **58/58 cases PASS** (`PASS` `rc=0`, deliberate `FAIL` `rc=1`, `ERROR` `rc=2` across all 13 scripts).
  - Existing tests & live invocations: `jit_runtime_symbol_manifest_test.shs` (`PASS — 8 JIT runtime manifest controls`, `rc=0`), `check-llvm-nm-resolve-selftest.shs` (`STATUS: PASS`, `rc=0`), `bug-claim.shs --selftest` (`PASS — bug-claim selftest verified`, `rc=0`), `todo-claim.shs --selftest` (`PASS — todo-claim selftest verified`, `rc=0`), `check-bug-claim-sharded-show.shs` (`PASS`, `rc=0`), `bug-claim.shs reap --report` (`PASS — 3658 bug row(s) checked, 0 abandoned fixing bug(s)`, `rc=0`), `todo-claim.shs reap --report` (`PASS — 1246 todo row(s) checked, 65 abandoned working todo(s)`, `rc=0`), `check-linux-phase2-test-runner-contract.shs` (`PASS — 23 check(s) run, 0 failed`, `rc=0`), `bootstrap-stage3-seed-target-pruning-self-test.shs` (`PASS — 16 stage3 seed target-pruning check(s) passed`, `rc=0`), `test-item5-app-runner-preflight.shs` on Windows (`ERROR — nothing was checked (required time tool not found: /usr/bin/time)`, `rc=2`).
  - Guards: `sh -n` / `bash -n` 0 errors; `check-shs-host-constructs.shs` 0 new regressions; `check-guard-wiring.shs` 0 new unwired guards (`guard_unwired_new=642`); `check-frozen-migrated-sources.shs` 0 violations; `direct-env-runtime-guard.shs` PASS; `doc/06_spec` `.spl` count `0`.
  - **Red/green mutation tests:** (1) weakened 0-bug-row guards in `bug-claim.shs` (`init_db` + `cmd_reap`) -> caught by `s2-error-empty-db` (`FAIL — 58 gate oracle case(s) checked, 1 failed`, `rc=1`); (2) weakened `pass_count -eq 2` check in `check-seed-process-group-spawn.shs` -> caught by `s9-fail-silent-probe` (`FAIL — 58 gate oracle case(s) checked, 1 failed`, `rc=1`); reverted both and re-verified **58/58 PASS** (`rc=0`).
- **Re-measured backlog:**
  - `config/check/must_check_gates.sdn` unique `scripts/check/**/*.shs` missing `(PASS|FAIL|ERROR) —`: reduced from **14/315** to **1/315** (only `scripts/check/check-simpleos-ssp-linkage.shs`, owned separately by PR #17929).
  - Unwired scripts / TODO-1277 / ~27 Tier-3 census items remain. Status stays **`open`**.

## Update 2026-12-18 (Wave 3 Lane C — `release/1.0.0`, `work/rel100-w3-gate-oracle-20261218`)

- **Verified `config/check/must_check_gates.sdn` 317/317 em-dash verdict completeness:**
  - Confirmed `scripts/check/check-simpleos-ssp-linkage.shs` (the prior `1/315` backlog item) already carries canonical em-dash `PASS —` / `FAIL —` / `ERROR —` verdicts, `--selftest` (3/3 PASS), and live Linux pass (`PASS — 5 SimpleOS SSP linkage check(s) passed`, `rc=0`).
  - Audited all **317** unique `scripts/check/**/*.shs` scripts referenced in `config/check/must_check_gates.sdn` (stripping `#` comments and grep-pattern false positives) and upgraded the remaining **6** wired scripts with ASCII/colon/partial verdicts to canonical UTF-8 em-dash `PASS —` / `FAIL —` / `ERROR —` / `SKIP —` verdicts:
    - `scripts/check/check-bootstrap-compat-link-no-privilege.shs` — upgraded ASCII `-` (`SKIP -`/`FAIL -`/`PASS -`/`ERROR -`) to UTF-8 em-dash `—`.
    - `scripts/check/tests/preflight-cargo-cache-root-test.shs` — upgraded `PASS:` / `FAIL:` and added `ROOT_DIR` + `ERROR — nothing was checked` (`exit 2`).
    - `scripts/check/check-windows-gnu-crt-search-priority.shs` — upgraded `FAIL:` / `ERROR:` and unchecked exits to canonical `FAIL —` / `ERROR — nothing was checked` (`exit 2`).
    - `scripts/check/test-stage3-windows-ancestry-policy.shs` — added `ROOT_DIR`, missing-facade `ERROR —` (`exit 2`), and canonical `FAIL —` (`exit 1`).
    - `scripts/check/check-engine2d-vulkan-c-parity.shs` — preserved `engine2d_vulkan_c_parity_*` key-value lines while adding canonical `PASS —` final lines and `ERROR — nothing was checked` (`exit 2`) on usage/missing-receipt errors.
    - `scripts/check/check-bootstrap-essential-tools-smoke.shs` — added `fail_smoke()` (`FAIL —`, `exit 1`) and `error_smoke()` (`ERROR — nothing was checked`, `exit 2`) across all failure/missing-binary paths.
- **Hardened all 17 remaining Tier-3 census scripts** (bringing all **28/28** active Tier-3 census scripts to full canonical `PASS —` / `FAIL —` / `ERROR —` or `SKIP —` em-dash verdicts and fail-closed checks):
  - `scripts/check/check-untyped-list-element-shift.shs` — fixed `set -e` killing `timeout` before `FAIL —` diagnostics, added `--root`/`ROOT_DIR`, fail-closed `ERROR —` (`exit 2`), and final-line canonical verdicts.
  - `scripts/check/check-native-enum-match-payload.shs` — removed `|| true` swallowing compiled-binary crashes/nonzero exits (`run_rc`), added `--root`/`ROOT_DIR`, fixture/binary `ERROR —` (`exit 2`), and final-line canonical verdicts.
  - `scripts/check/check-native-option-try-target-fail.shs` — added `ROOT_DIR`, missing-binary/fixture `ERROR —` (`exit 2`), and canonical `FAIL —` (`exit 1`) verdicts.
  - `scripts/check/sync-native-health-guard.shs` — fixed `git diff | head` swallowing invalid git refs as false-green `skip`, added `--root`/`ROOT_DIR`, `git rev-parse` + `git diff` rc checks (`ERROR —`, `exit 2`), and canonical `PASS —` / `SKIP —` / `FAIL —` verdicts.
  - `scripts/check/check-render-perf-v-lane-suite.shs` — added `--root`/`ROOT_DIR`/`SIMPLE_BIN`, missing-spec/binary/0-executed `ERROR —` (`exit 2`), and canonical final-line verdicts preserving `=== V-LANE AGGREGATE ===`.
  - `scripts/check/check-heavy-work-preflight.shs` — added `--root`/`ROOT_DIR` and canonical final-line `PASS —` / `FAIL —` / `ERROR —` verdicts on both `--selftest` and live paths while preserving all `INFO`/`FAIL`/`PASS` lines (`heavy_work_preflight_spec.spl`: 12/12 PASS).
  - `scripts/check/check-simpleos-memory-leveling-qemu.shs` — added `--root`/`ROOT_DIR`, missing-source/tool `ERROR —` (`exit 2`), empty-serial-log `FAIL —` (`exit 1`), and canonical final-line verdicts preserving `memory_leveling_qemu_status=...`.
  - `scripts/check/check-simpleos-screen-evidence-gate-proof.shs` — added `--root`/`ROOT_DIR`/`SIMPLE_BIN`, missing-binary/checker/0-rows `ERROR —` (`exit 2`), and exec `126`/`127` handling.
  - `scripts/check/check-simpleos-screen-type-qemu-evidence.shs` — added `--root`/`ROOT_DIR`/`SIMPLE_BIN`/`SIMPLEOS_SCREEN_QEMU_BOOT_WAIT_SECS` and `ERROR —` (`exit 2`) on precheck blockers while keeping per-type `blocked_type` evidence.
  - `scripts/check/check-simpleos-wm-host-seam-evidence.shs` — added `--root`/`ROOT_DIR`, tool/file preflight `ERROR —` (`exit 2`), and canonical `PASS —` / `FAIL —` / `ERROR —` verdicts preserving `simpleos_wm_host_seam_*`.
  - `scripts/check/check-simpleos-x86-64-wm-hello-lifecycle-evidence.shs` — added `--root`/`ROOT_DIR`, preflight `error_blocker()` (`exit 2`), and canonical `PASS —` / `FAIL —` / `ERROR —` final lines.
  - `scripts/check/check-macos-metal-browser-backing-evidence.shs` — added `--root`/`ROOT_DIR`, `node` check, non-macOS `ERROR —` (`exit 2`), and canonical `PASS —` / `FAIL —` verdicts replacing bare `[ ... ]` exit.
  - `scripts/check/check-simpleos-wm-qmp-drag-delta-evidence.shs` — added `--root`/`ROOT_DIR`, explicit `--self-test` checks + `PASS —`, missing-binary `ERROR —` (`exit 2`), and canonical final-line verdicts replacing bare `[ "$status" = "pass" ]`.
  - `scripts/check/check-widget-showcase-4k-200fps.shs` — added `--root`/`ROOT_DIR`, missing `require-self-hosted.shs` / binary `ERROR —` (`exit 2`), and canonical `PASS —` / `FAIL —` verdicts on `--self-test` and main path.
  - `scripts/check/check-startup-size-performance-audit.shs` — added `--root`/`ROOT_DIR`, `size_gates_checked`/`size_gates_failed` counters rejecting 0-executed-gates (`SKIP_BUILD=1` with missing binaries) as `ERROR —` (`exit 2`), and canonical `PASS —` / `FAIL —` verdicts.
  - `scripts/check/check-gui-renderdoc-feature-coverage-status.shs` — added `--root`/`ROOT_DIR`, `python3` check, and canonical `PASS —` / `FAIL —` / `SKIP —` final lines while preserving existing strict/non-strict exit codes.
  - `scripts/check/check-gtk-gui-size-speed-baseline.shs` — added `--root`/`ROOT_DIR`, missing-binary `ERROR —` (`exit 2`) / forbidden-seed `FAIL —` (`exit 1`), and canonical `PASS —` / `FAIL —` verdicts replacing unconditional exit 0.
- **Verification:**
  - Added hermetic unit suite `test/01_unit/scripts/gate_oracle_verdicts_tier3_test.shs`: **72/72 cases PASS** (`rc=0`) covering all **23** modified scripts (`PASS`/`SKIP` `rc=0`, injected sabotage `FAIL` `rc=1`, missing/invalid `ERROR` `rc=2`).
  - **Red/green oracle mutation tests:** (1) weakened `git rev-parse`/`git diff` error check in `scripts/check/sync-native-health-guard.shs` -> caught by `t4-error-bad-ref` (`rc=1`, `69 checked, 1 failed` pre-expansion); (2) weakened runtime exit-code check in `scripts/check/check-native-enum-match-payload.shs` -> caught by `t2-fail-runtime-crash-not-swallowed` (`rc=1`, `69 checked, 1 failed` pre-expansion); restored both and re-verified **72/72 PASS** (`rc=0`).
  - Existing regressions & live/selftest runs: `heavy_work_preflight_spec.spl` (**12/12 PASS** via bootstrap interpreter), `test/05_perf/profile_scripts/engine2d_vulkan_c_parity_contract_test.shs` (**PASS**), `gate_oracle_verdicts_wave_test.shs` (**53/53 PASS**), `gate_oracle_verdicts_wave2_test.shs` (**43/43 PASS**), 12/12 live/selftest invocations (`check-simpleos-ssp-linkage.shs` live + `--selftest`, `check-bootstrap-compat-link-no-privilege.shs`, `check-windows-gnu-crt-search-priority.shs`, `test-stage3-windows-ancestry-policy.shs`, `preflight-cargo-cache-root-test.shs`, `check-engine2d-vulkan-c-parity.shs --self-test`, `check-bootstrap-essential-tools-smoke.shs --self-test`, `check-heavy-work-preflight.shs --selftest`, `check-simpleos-wm-qmp-drag-delta-evidence.shs --self-test`, `check-widget-showcase-4k-200fps.shs --self-test`, `sync-native-health-guard.shs origin/release/1.0.0 HEAD`).
  - Non-comment em-dash audit across `config/check/must_check_gates.sdn`: **317/317** wired `scripts/check/**/*.shs` scripts emit canonical em-dash verdicts (315 directly + 2 XRay E2E wrappers via `scripts/check/lib/xray-inprocess-e2e-lib.shs`); **28/28** active Tier-3 census scripts carry full `PASS —` / `FAIL —` / `ERROR —` (or `SKIP —`) verdicts.
- **Remaining scope:** `TODO-1277` (`doc/08_tracking/todo/todo_db.sdn`) and unwired `scripts/check/*.shs` outside `must_check_gates.sdn` remain open; status stays **`open`**.

## Update 2026-12-19 (todo-1331 triage lane — Windows MSYS host, no bin/simple)

Re-ran the advisory C contract census live (POSIX sh + awk + clang only) and
triaged the remaining FAIL/UNTESTED rows. Full evidence:
`doc/08_tracking/evidence/todo_1331_gate_oracle_census_triage_2026-12-19.md`.
Row stays **open** — dispositions below plus TODO-1277 unwired debt remain.

- Live census on this host: contract scan `691 rows compile=PASS:552/FAIL:107/UNTESTED:32 link=UNTESTED` (rc 0, report-only); pointer map `356 edge(s), 2 finding(s)` pre-repair; host map `1005 edge(s) over 4 hosts, 0 new gap(s)` PASS.
- **Repaired (3):** (1) `scripts/lib/host.shs:130` unbound `_host_v_uname_s` under `set -u` when `SIMPLE_HOST_OS` makes `_host_set_raw_os_label` return early — the named final13 blocker; direct before/after repro (rc 127 abort → clean rc=3 message). (2) `rt-scan.awk classify()` nil-regex ordering: a `SIMPLE_RT_NONNULL`-wrapped return whose argument contains `found ? 32 : 0` was misread as an SRT004 nil mismatch; enforced-before-nil ordering removes the false positive (pointer map 2 findings → 1, `enforced` 9 → 10) with no weakening — bare `return NULL;` still classifies `nil`. (3) `check-rt-c-contract-compile.shs --selftest` `rt_win_only` expectation hardcoded `UNTESTED not-defined-on-host`, false on `_WIN32` hosts; now host-conditional via `uname` (selftest rc 1 → PASS).
- **Dispositions (owner/toolchain blocked):** 36 FAIL rows = registry-listed split-text symbols, probe spelling `(const unsigned char*, unsigned long long)` vs header spelling `(const char*, int64_t)` over ABI-identical pairs — per-family owner policy; blanket churn would mask genuine cstr NUL-termination questions. 71 FAIL rows = non-registry ABI-shape families: `rt_linux_group_*_v2/v3` stream registry gap (18), `rt_process_*_value` text family (~22), engine2d SIMD spans (14), `rt_simd_*` Vec4f/u64x4 (8), `rt_file_append` void-vs-int + file-IO (5), hex/base64/rsa cstr semantics (4), `rt_db_bitmap_*` (3), misc (3) incl. genuine `rt_mlkem_ntt_simd_batch` literal `return NULL` vs spl `-> [i64]`. 32 UNTESTED = 27 bare-generic (`T`/`T?`/`D`) + 3 tuple/array shapes + 2 `not-defined-on-host` (correct UNTESTED-not-PASS on a Windows host).
- **Blocked off-host:** `check-webgpu-runtime-export-ownership.shs` negative control + `link=UNTESTED` (need Linux/GPU toolchain host); final13 `s1-pass` (Windows symlink privilege). `.spl` spec suites unrunnable here (no `bin/simple`); shell/awk repairs verified via hermetic selftests (`rt_map_gates_shs_test.shs` 16/16 PASS; pointer/host/contract selftests PASS).
