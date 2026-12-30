# LLM Strict Host Completion Blockers

Status: VERIFICATION_PENDING (2026-12-24, vpclean-l2). Missing: a host with the five live resources (blocked_gate_count=5 today); see blk_vpl2_llm_strict_host. Earlier: VERIFICATION_PENDING (P3) — Reopened in `ormastes/simple` (`2026-12-19`): required core CI contract `scripts/check/check-llm-strict-host-prereq-doctor.shs` (`ci-llm-strict-host-prereq-doctor-contract` in `config/check/must_check_gates.sdn`) and `check-llm-goal-evidence.shs --strict-host` cover `llm_dashboard`, `vLLM`, `svLLM`/Slang, `libtorch` CUDA optimizer, and fine-tune retry5–7 (`0` references to `llm_caret` or `devhub`).

## Summary

Default LLM evidence is reproducible, but strict-host completion still fails on
five live/runtime/model gates. This tracker is the durable owner for the
remaining blockers recorded in
`doc/09_report/2026/06/llm_goal_strict_completion_audit_2026-06-29.md`.

## Evidence

Default aggregate:

- `STATUS: PASS llm-goal-evidence warn_count=2`
- `warn_gates=vllm_host|torch_optimizer`
- local provenance hardening: context/Ponytail replacement, dashboard route,
  vLLM host, svLLM local readiness, Torch optimizer, and fine-tune guard
  evidence now include checked surface/input manifests with size/SHA-256
  metadata and focused log hashes. Public absence rendering also records
  `vllm_surface_manifest_sha256=9571bfd9aa7148b23a6ebcf7ba5539bf290b9b02c2d2034e04fa8019f7a8842f`,
  `torch_surface_manifest_sha256=3b8aff56a00b45bb3058d00aa11348bb894ca41c36e0248060812d2ba84c86c7`,
  `public_absence_surface_manifest_count=123` and
  `public_absence_surface_manifest_sha256=42efb9a19eddacd1371b8bb24091dab09ab7a8c7dbda20623d3edefddcd83009`
  with `failure_count=0`, so public manuals and generated evidence continue to
  hide internal absence markers from operator-facing text.

Strict-host aggregate:

- `STATUS: FAIL llm-goal-evidence warn_count=0 fail_count=5`
- `failed_gates=dashboard|vllm_host|svllm_local|torch_optimizer|finetune_guard`

Canonical strict completion evidence remains
`scripts/check/check-llm-goal-evidence.shs --strict-host`. For operator setup
triage before rerunning strict evidence, use
`scripts/check/check-llm-strict-host-prereq-doctor.shs`; it is a non-network
prerequisite summary and must not be treated as a completion pass.

## Blockers

### Dashboard Live HTTP

- primary blocker: `live_http_authenticated_request`
- concrete reason: `missing_base_url`
- local proof already hardened: dashboard route/source/spec evidence has a
  manifest and nested dashboard env/log hashes; the live HTTP producer also
  records a surface manifest for its wrapper/source/spec/doc proof path even
  when `LLM_DASHBOARD_LIVE_BASE_URL` is missing
- required evidence: `llm_dashboard_live_http_status=pass` with explicit
  dashboard auth env and non-secret `llm_dashboard_live_http_auth_source`
- next action: set `LLM_DASHBOARD_LIVE_BASE_URL` plus dashboard authentication
  env and rerun `scripts/check/check-llm-dashboard-live-http-evidence.shs`.

### vLLM Host

- primary blocker: `local_vllm`
- current evidence: `vllm_command_path=missing`,
  `python_vllm_module_status=missing`, `local_gpu_status=available`
- local proof already hardened: vLLM host evidence has a checked runtime
  control/readiness source/spec plus operator-guide manifest with
  `vllm_surface_manifest_count=15` and
  `vllm_surface_manifest_sha256=9571bfd9aa7148b23a6ebcf7ba5539bf290b9b02c2d2034e04fa8019f7a8842f`
- required evidence: local `vllm` executable, importable Python `vllm` module
  with non-missing origin, serve preflight, reachable endpoint, and `/v1/models`
  listing the selected base model
- next action: install or expose local vLLM, then rerun
  `scripts/check/check-llm-runtime-vllm-host-probe.shs --strict`.

### svLLM Native Streaming

- primary blocker: `native_read_range`
- current evidence: local readiness passes, local file-backed byte reads are
  ready, but native `read_range`, pinned-buffer registration, and device
  staging are `unsupported`
- local proof already hardened: svLLM local readiness has a checked spec/log
  manifest and per-log hashes; native streaming evidence also records a checked
  wrapper/source/spec/doc surface manifest so strict failures identify the
  exact native capability contract they consumed
- required evidence: `svllm_native_streaming_status=pass`
- next action: implement native streaming capability evidence and rerun
  `scripts/check/check-llm-runtime-svllm-native-streaming-evidence.shs` with
  `SVLLM_NATIVE_CAPABILITY_SOURCE` and a non-empty
  schema-v1 `SVLLM_NATIVE_CAPABILITY_EVIDENCE_PATH` from the native probe
  artifact; the artifact must report probe event/status/exit and native
  capability statuses matching the wrapper inputs.

### Torch Optimizer

- primary blocker: `libtorch`
- current evidence: Python Torch `2.9.1+cu130` has CUDA available with 2
  devices; system/Simple-visible libtorch is missing
- local proof already hardened: Torch optimizer evidence has a checked live
  probe/source/spec/doc manifest with `torch_surface_manifest_count=19` and
  `torch_surface_manifest_sha256=3b8aff56a00b45bb3058d00aa11348bb894ca41c36e0248060812d2ba84c86c7`,
  plus hashed Python Torch discovery, Python wheel path diagnostics, and
  system libtorch probe logs
- required evidence: Simple/libtorch CUDA optimizer probe with parameter on
  CUDA, gradient handle, optimizer step attempted, and parameter sum decrease
- next action: build or install Simple-visible libtorch and rerun
  `scripts/check/check-llm-runtime-torch-cuda-optimizer-probe.shs --strict`.

### Fine-Tune Acceptance

- primary blocker: `retry6_training_eval`
- current evidence: retry7 acceptance is blocked; retry5 licensed cache review,
  retry6 model manifest, eval result, target eval, license, safety,
  deployment, app handoff, and accepted decision are not ready
- local proof already hardened: fine-tune guard evidence has a checked
  process/input/log manifest and per-log hashes; retry7 acceptance evidence
  now also records a checked surface manifest for the acceptance wrapper,
  retry6/retry7 gate scripts and specs, operator docs, and produced gate log
- required evidence: `llm_finetune_acceptance_status=pass`
- next action: complete retry5 licensed cache/checksum review, run retry6
  training/eval to target, then record retry7 normal acceptance evidence with
  `llm_finetune_acceptance_pass_integrity_status=pass` from local attempt,
  model manifest, model artifact, eval result, and handoff artifact hashing
  plus schema/linkage extraction, deployable manifest status, passing eval
  status, dataset checksum, eval sample count, and deployable handoff usage.

## Re-verification 2026-08-09

Status confirmed **ARCHITECTURAL-OPEN**. All five blockers
(`dashboard`/`vllm_host`/`slang_local`/`torch_optimizer`/`finetune_guard`)
require live external resources not present in this environment: a reachable
dashboard base URL + auth, a locally-installed `vllm` binary/Python module,
native `read_range`/pinned-buffer device staging support, a
Simple/libtorch-visible CUDA build, and a completed fine-tune retry6/7
training-eval cycle. None of these are code defects fixable by editing
`.spl`/`.shs` in this pass — each `next action` in the blockers table above is
an infra/install/run step, not a patch. No attempt was made to install vLLM,
libtorch, or run a fine-tune cycle in this isolated worktree (out of scope
and would not be verifiable here). No code changed; doc left OPEN.

This tracker can close only when:

- `sh scripts/check/check-llm-goal-evidence.shs --strict-host` reports
  `STATUS: PASS`
- strict `failed_gates` is empty
- the strict report shows context/Ponytail replacement, dashboard, vLLM, svLLM,
  Torch optimizer, and fine-tune lanes all passing

## Update 2026-11-29 (Lane 2C vp-linux-scripts)

Re-verified on Linux aarch64 (`NVIDIA GB10`) in `/tmp/p3-app-vp-linux-scripts-20261129`:
- `sh scripts/check/check-llm-strict-host-prereq-doctor.shs`: exit 0, `STATUS: FAIL llm-strict-host-prereq-doctor blocked_gate_count=5 blocked_gates=dashboard_live_http|vllm_host|slang_native|torch_libtorch|finetune_retry`.
- `sh scripts/check/check-llm-strict-host-prereq-doctor-contract.shs`: exit 0, `PASS — 10 contract case(s) checked` (`rg` present on host).
- `sh scripts/check/check-llm-goal-evidence.shs --strict-host`: exit 1, `STATUS: FAIL llm-goal-evidence warn_count=0 fail_count=12`.
- Status remains `fix-implemented-verification-pending` (doctor + contract gates pass; strict-host completion blocked on missing live host resources: dashboard base URL/auth, vLLM, `SLANG_NATIVE` capability evidence, libtorch, and finetune retry5/6/7 artifacts).

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — `check-llm-strict-host-prereq-doctor.shs` runs cleanly (`blocked_gate_count=5`); fixed `rg` -> `grep -Eq` in `scripts/check/check-llm-strict-host-prereq-doctor-contract.shs` (`PASS — 10 contract case(s) checked`). Awaits live strict-host resources (`dashboard_live_http`, `vllm_host`, `slang_native`, `torch_libtorch`, `finetune_retry`).

## 2026-12-19 Wontfix Audit — Reopened in Core Simple

- Reopened `wontfix -> verification_pending` and reclassified `developer_tools.caret -> infrastructure.ci` (`doc/08_tracking/evidence/audit_wontfix_close_reopen_2026-12-19.md`).
- Neither `scripts/check/check-llm-strict-host-prereq-doctor.shs` nor `scripts/check/check-llm-goal-evidence.shs` references `llm_caret`, `simple-caret-suite`, or `devhub`; all five strict-host lanes live in `ormastes/simple`.
