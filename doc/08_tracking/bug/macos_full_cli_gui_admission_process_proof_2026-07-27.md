# macOS Full-CLI GUI Admission Process Proof
## Update 2026-09-21 — focused contracts pass on macOS arm64

Status: verification_pending (2026-12-24): collector and admission code complete with passing source contracts; waits for one live capture with an Apple signing identity that has com.apple.developer.endpoint-security.client

## Update 2026-12-16 (`rel100-closeout4-w3`, `440f06928e84`)

- Promoted shard table `bugs` -> `bugs_active` (`open`) and verified `test/01_unit/security/macos_gui_es_admission_contract_spec.spl` (2/2 PASS) on `rc-1.0.0-rc.71`. Live Endpoint Security proof remains blocked on Darwin host + Apple Developer signing identity and `com.apple.developer.endpoint-security.client` entitlement.

At source revision `20245f731dbe12f3eb93943e2dc3c2f4fc22d76c`, all four
prepared-host focused contracts below returned exit 0 on macOS arm64:

- `macos_gui_execution_history_boundary_contract.shs`
- `macos_gui_full_cli_provenance_contract.shs`
- `macos_gpu_trusted_build_admission_contract.shs`
- `macos_es_history_collector_contract.shs`

The collector contract compiled and linked the real Swift source with
`-lEndpointSecurity -lbsm -framework Security`, executed its test-only state
machine, and passed the builder's immutable snapshot and admission-tamper
self-test. This clears both previously unrerun focused gates described in the
historical record below. The tracked policy still has unassigned signing
identity and `status=unavailable`; build-candidate and verify correctly return
125. Live ES process history, prepared/admitted signing identities, and GUI
qualification remain open and are not implied by these source-contract passes.

## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** open — post-spawn rejection cleanup fixed and Astra reviewed; collector source contract PASS; live Endpoint Security admission unavailable (no approved signing identity)
**Evidence row:** `MAC-WM-GLASS-LOCAL-001`

The cycle-3 source candidate repairs the previously rejected boundary:

1. The canonical `build/bootstrap/full/<platform>/simple` root is classified
   by exact admitted executable identity and role, not a path substring.
2. The EndpointSecurity handler now rejects missing `seq_num` /
   `global_seq_num` support and sequence gaps, clears and validates process/path
   muting, bounds pre-root pressure, retains only exact root lineage, and waits
   on a bounded finalization barrier after the root wait. The normalized v3
   verifier binds original-driver provenance to the immutable private snapshot
   actually executed and rejects incomplete descendant/root exit history.
3. Admission accepts only the tracked collector source and policy identity.
   Arbitrary collector paths or caller-authored receipts cannot cross the
   production boundary.
4. Collector construction and admission are separate. A tracked `prepared`
   policy pins source, build, entitlement, signing identity, compiler, SDK,
   target, exact argv, and deterministic environment before candidate build.
   Only a later reviewed tracked `admitted` update may pin candidate output and
   manifest hashes. The manifest binds a non-circular candidate-policy digest
   and never hashes the final policy that pins it.
5. The builder first authenticates tracked policy and builder bytes, re-execs
   an immutable private builder copy, and uses mode-0400/0500 private snapshots
   for source, entitlement, candidate, manifest, and admission checks. Mutable
   repository/build pathnames are provenance labels only after snapshot.
   Compiler, codesign, SDK, and SDK settings must be canonical root-owned,
   parent-chain non-writable paths; executable tools must retain Apple code
   signatures and the caller must not be root. Full-CLI execution goes through
   `--exec-verified`, which execs the exact immutable admitted collector
   snapshot rather than returning to a mutable collector pathname.

Historical cycle-3 state (superseded for the collector gates by the 2026-09-22
entry below): The candidate is not accepted until its focused gates and independent review
pass. The builder `--self-test` reached its immutable-manifest restore fixture,
but was not rerun after the final mode-0400-to-0600 fixture repair. Swift source
typechecking reached the link step, but the compile/link self-test cap was
exhausted before the final SDK-confirmed `-lbsm` link correction could be
rerun. These are two distinct, exact unrerun gates. The tracked policy remains
`status=unavailable` with unassigned signing and toolchain identity and
therefore exits 125; no live, source-level, link-verified, shell-gate, guard, or
review-accepted PASS is claimed.

## Prepared-host completion

Provision an approved macOS signing team and Endpoint Security entitlement.
First commit a reviewed `status=prepared` policy with every source/toolchain
pin, then run
`sh scripts/check/build-macos-es-history-collector.shs --build-candidate`.
Review the candidate, commit a separate `status=admitted` policy update with
its output and manifest hashes, and run the wrapper's `--verify` admission.
Then bind that admitted provenance to the canonical full-CLI producer. Finally
run these exact focused contracts:

```sh
sh test/01_unit/scripts/macos_gui_execution_history_boundary_contract.shs
sh test/01_unit/scripts/macos_gui_full_cli_provenance_contract.shs
sh test/01_unit/scripts/macos_gpu_trusted_build_admission_contract.shs
sh test/01_unit/scripts/macos_es_history_collector_contract.shs
```

Do not bootstrap or substitute the Rust seed. After the contracts pass against
the provisioned identities and artifact, run:

```sh
sh scripts/check/check-macos-vulkan-gui-widget-live-evidence.shs
sh scripts/check/check-macos-vulkan-web-live-evidence.shs
```

## 2026-09-22 — post-spawn rejection cleanup

Source review found a separate child-lifecycle bug: after successful spawn,
process-group validation or `bindRoot()` rejection could return without
terminating and reaping the owned child. The candidate now retains explicit
ownership until reap, terminates only the unreaped child/its anchored group
on rejection, and makes cleanup idempotent after normal wait. Real-process
Swift self-tests cover pre-root failure, actual process-group mismatch,
sibling survival, reaping, and the successful-wait path. A missing-scope-cleanup
mutation is rejected by the new test. See
`doc/09_report/macos_es_negative_admission_2026-09-22.md` for the bounded run
and resource evidence. Independent Astra review approved corrected source
`d5922bf44e1`; the canonical collector source contract then passed against
that clean commit in 23.15 seconds (sampled process-tree peak 208,064 KiB
under the enforced 5,859,375 KiB cap). This source fix does not supply the
missing Apple identity/entitlement; the canonical bug remains open.


## Update 2026-11-29 — Lane 2B (`runtime-tooling-docs`) live check

**Verdict: FIXING (blocked on Darwin host + Apple EndpointSecurity signing/entitlement).** Re-checked live at `3a5451c3463` on Linux aarch64:

- Host is `Linux ... aarch64 GNU/Linux` (non-Darwin); `sh test/01_unit/scripts/macos_es_history_collector_contract.shs` exits `1` at `[ "$(uname -s)" = Darwin ]` (line 35).
- `config/security/macos_gui_es_collector_policy.env` still records `status=unavailable`, `signing_identity=unassigned`, `team_identifier=unassigned`, `unavailable_reason=endpointsecurity-entitlement-and-signing-team-not-provisioned`.

Shard `doc/08_tracking/bug/db/macos_full_cli_gui_admission_process_proof_2026-07-27.sdn` created preserving `status = fixing`, `bug_fix_claims` (`shared-gui-admission-20261103`), and `updated_at = 2026-11-29`.

## Update 2026-12-08 (ARM64 Linux verification)

- Re-verified on Linux aarch64: `sh test/01_unit/scripts/macos_es_history_collector_contract.shs` exits `1` (non-Darwin host); `config/security/macos_gui_es_collector_policy.env` still records `status=unavailable`, `signing_identity=unassigned`, `team_identifier=unassigned`.
- Shard transitioned `fixing` -> `open` (stale 2026-11-03 claim released; blocked on macOS host + Apple EndpointSecurity signing/entitlement).


## Apple M4 Host Verification (2026-12-09, Wave 4)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `BuildVersion 25F71`, 24 GiB RAM)
- **Contract checks:**
  - `macos_gui_execution_history_boundary_contract.shs`: **PASS**
  - `macos_gui_full_cli_provenance_contract.shs`: **PASS**
  - `macos_gpu_trusted_build_admission_contract.shs`: **PASS**
  - `macos_es_history_collector_contract.shs`: **PASS**
  - `sh test/01_unit/scripts/macos_gui_run_pid_lookup_contract_test.shs`: **PASS** (`CONTRACT=PASS`)
  - `test/01_unit/scripts/macos_gui_run_strict_contract_spec.spl`: 3/4 PASS in interpreter (4th fails on unbound `rt_process_run` in prebuilt interpreter; running the underlying shell command `SIMPLE_GUI_STRICT_EVIDENCE=1 SIMPLE_NO_BOOTSTRAP_DELEGATE=1 SIMPLE_GUI_BINARY=/usr/bin/env bash scripts/gui/gui-run.shs` exits `1` fail-closed as required).
- **Endpoint Security runtime status (`config/security/macos_gui_es_collector_policy.env`):**
  - Remains honestly blocked/unavailable on ad-hoc Mac without Apple signing entitlement (`status=unavailable`, `signing_identity=unassigned`, `team_identifier=unassigned`, `unavailable_reason=endpointsecurity-entitlement-and-signing-team-not-provisioned`).


## 2026-12-09 Apple M4 Verification (`work/mac-fix-bugs-20261209`)

- **Darwin GUI admission shell contracts (all `EXIT=0`):**
  - `sh test/01_unit/scripts/macos_gui_execution_history_boundary_contract.shs` -> `macOS GUI execution history boundary: PASS`.
  - `sh test/01_unit/scripts/macos_gui_full_cli_provenance_contract.shs` -> `macOS GUI full CLI provenance trust boundary: PASS`.
  - `sh test/01_unit/scripts/macos_gpu_trusted_build_admission_contract.shs` -> `macOS GPU trusted admission common outputs: PASS`.
  - `sh test/01_unit/scripts/macos_es_history_collector_contract.shs` -> `macOS EndpointSecurity collector source contract: PASS`.
  - `sh test/01_unit/scripts/macos_gui_run_pid_lookup_contract_test.shs` -> `CONTRACT=PASS`.
- **Interpreter check:** `test/01_unit/scripts/macos_gui_run_strict_contract_spec.spl` (`--mode=interpreter --no-session-daemon`) -> `3 passed, 1 failed` (`59434ms`; the 4th example invokes `rt_process_run`, which is unbound in the Dec 7 prebuilt interpreter).
- **Recommendation:** Keep `open`; `config/security/macos_gui_es_collector_policy.env` still reports `status=unavailable` because Apple EndpointSecurity signing identity / entitlement is unprovisioned on this host.

## 2026-12-11 blocked note (Linux aarch64, `work/sub4-remaining-20261211` at `fd1e1692036`)

Nothing re-run or claimed here: this host is `Linux aarch64`, and every
remaining gate needs Darwin. `config/security/macos_gui_es_collector_policy.env`
at this tip still has `status=unavailable`, `signing_identity=unassigned` and
`team_identifier=unassigned`. Status stays `open`.

What would close it (evidence row `MAC-WM-GLASS-LOCAL-001`):

1. **Provisioning (owner):** an Apple Developer signing team with the
   `com.apple.developer.endpoint-security.client` entitlement granted for the
   collector.
2. **Policy commit 1:** a reviewed `status=prepared` policy env that pins every
   source and toolchain identity and the signing identity and team.
3. **Run on macOS:** `sh scripts/check/build-macos-es-history-collector.shs --build-candidate`.
   This must exit 0, where it exits 125 today. Retain the candidate binary and
   its manifest.
4. **Policy commit 2:** a separate `status=admitted` policy that records the
   candidate's output and manifest hashes.
5. **Run on macOS:** `sh scripts/check/build-macos-es-history-collector.shs --verify`.
   This must exit 0.
6. **Live proof on macOS:** a full-CLI GUI run under the admitted collector
   whose Endpoint Security history shows the exact root lineage and
   descendant exit history. Retain the transcript.
7. **Re-run on macOS:** the four focused contracts
   (`macos_gui_execution_history_boundary_contract.shs`,
   `macos_gui_full_cli_provenance_contract.shs`,
   `macos_gpu_trusted_build_admission_contract.shs`,
   `macos_es_history_collector_contract.shs`), plus the 4th example of
   `test/01_unit/scripts/macos_gui_run_strict_contract_spec.spl` on a binary
   where `rt_process_run` is bound.

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`blk_macos_es_entitlement_host`; `environment`).
