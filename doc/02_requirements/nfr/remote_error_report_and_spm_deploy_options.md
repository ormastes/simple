# NFR Requirement Options: Remote Error Reporting, App Workspaces & SPM Deploy Menu

Status: **Draft Options — Pending User Selection**

Please select one NFR profile (`NFR Option 1`, `NFR Option 2`, or `NFR Option 3`). Unchosen option files will be deleted once selected.

---

## NFR Option 1: Strict Privacy-First, Zero-Network Default & Fail-Closed Atomicity *(Recommended)*
- **Zero-Network Guarantee (`not` / `DO_NOT_TRACK=1`):** `0` child `gh` / `curl` / HTTP socket calls and `0` remote metadata reads when resolved `way == not` or `DO_NOT_TRACK=1` or `SIMPLE_NO_TELEMETRY=1`.
- **CI / Non-TTY Non-Blocking Guarantee:** `0 ms` interactive wait when `!isatty(stdin)` or `!isatty(stdout)` or `CI=true`; always resolves to default `not` (installers) or refuses/skips interactive send (CLI `ask` mode).
- **Secret Redaction & Bounded Payloads:** `100%` of transmitted `gh` issue bodies, titles, URL JSON/SDN payloads, and draft previews pass through `secret_mask_v1`; per-entry outbox payload capped at `<= 32 KiB` (`OUTBOX_MAX_ENTRY_BYTES_V1`); stack frame and evidence lists capped at `16` items.
- **Idempotent Duplicate Prevention:** Every `gh` creation carries `<!-- simple-idempotency-key:<key> -->` and searches open/closed issues in target repo before creating; uncertain in-flight states transition to `InFlightUncertain` rather than double-posting.
- **Atomic & Non-Overwriting Config Persistence:** `~/.config/simple/error_report.sdn` updates use `file_lock` + `file_atomic_write`; existing user/org entries are **never** overwritten by `spk-installer/1` or `npm postinstall` when `configured == true` or org already exists.
- **Warm Resolution Latency & Zero Opt-Out Overhead:** Warm policy lookup `<= 2 ms`; generated app workspaces with `error_report.support: false` introduce `0` bytes of `incident`/`github_adapter`/`http` imports.
- **Zero Silent GPU Driver Initialization:** `0` GPU runtime probes, CUDA/Vulkan/Metal context loads, or device enumerations when effective `gpu_offload == false`; `~/.config/simple/config.sdn` (`compute:` block) and `compute_policy.sdn` updates use atomic file writes with non-overwriting org/app checks.
- **Deterministic Scalar Fallback:** When `simd == false` at default, org, app, or CLI level, `SpkSimdTier.Scalar` is selected deterministically with zero vector-ISA assumptions and warm policy resolution `<= 2 ms`.

- **Pros:** Meets production privacy expectations, guarantees CI never hangs, prevents duplicate GitHub issues and leaked tokens, and protects tiny `no-arg`/`tui-core` binaries from bloat.
- **Cons:** Strict redaction and idempotency pre-checks require `gh issue list` + atomic file locking overhead (~1 extra local lock + 1 idempotency check per `always`/`ask` send).
- **Effort Estimate:** **M** (bundled naturally into Option B implementation).

---

## NFR Option 2: Minimal Best-Effort Guardrails
- Check `way == not` and `CI=true` before network dispatch and run basic token masking on stack frames.
- Write config directly via `file_write` without file locks or idempotency pre-search on `gh`.

- **Pros:** Lower test and implementation surface (~20% faster to wire).
- **Cons:** Concurrent `npm install` runs in workspaces can race on `~/.config/simple/error_report.sdn`; crashed `gh issue create` retries can produce duplicate GitHub issues.
- **Effort Estimate:** **S** (saves ~1 day).

---

## NFR Option 3: Enterprise Hardened + Signed Consent Audit Chain
- Everything in **NFR Option 1**, plus Ed25519-signed append-only consent change ledger (`~/.config/simple/error_report_audit.sdn`) and mandatory TLS pinning / enterprise proxy allowlist checks for custom `url` receivers.

- **Pros:** Cryptographically verifiable enterprise compliance trail for every consent change and export.
- **Cons:** Adds signing-key management and audit rotation UX complexity disproportionate to initial user CLI/package tooling rollout.
- **Effort Estimate:** **L** (adds ~4–5 extra days beyond Option B).

---

## Selection Prompt
**Which NFR Option (`NFR Option 1`, `NFR Option 2`, or `NFR Option 3`) should be finalized for implementation?** *(Recommended: NFR Option 1)*
