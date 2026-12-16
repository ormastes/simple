# HIR lowering inside the Stage 2 backend interpreter peaks at 6.2–6.6 GB

- **Severity:** P2 (owner rule 2026-12-07: a build or test RSS over 6 GB is a bug; never raise caps)
- **Found:** 2026-12-14, lane sub4-s2-me-topup
- **Component:** self-hosted backend interpreter running the frontend/HIR lowering
- **Status:** open

## Evidence

Stage 2 `stage2_af76e2f` (sha256 `e4df4542f5c9a07f`, built from `af76e2feb1d` on the gaps
branch). Each run used `systemd-run --user --scope -p MemoryMax=10G`, one spec at a time,
with `/usr/bin/time %M`:

| Spec | Wall | Peak RSS |
|---|---|---|
| `interpreter_mut_param_copyout_spec` | 362.7 s | 6,406,792 KiB |
| `interpreter_backend_index_store_owned_spec` | 358.2 s | 6,581,140 KiB |
| `interpreter_backend_walker_slice4_spec` | 353.5 s | 6,246,276 KiB |

The same specs on `stage2_0fa4af4` (stopping earlier, at the session extern) peaked at
5.83–5.98 GB. Getting further into HIR lowering pushes them over 6 GB. All three still
fail functionally first (bug `interp_frontend_gap_chain_2026-12-14`).

## Hypothesis (unverified)

The interpreter answers `rt_transient_heap_adopt` / `rt_session_alloc_begin` with
`false` (no session arena). The HIR phase memo caches
(`module_import_resolution.spl` private-dir cache, `bootstrap_hir_store.spl`) may then
treat every entry as unowned and rebuild or retain it instead of adopting it, which would
grow RSS with the module closure.

## Closing gate

Fix memory (never raise the cap): the three specs peak below 6 GB on a Stage 2 with the
gap chain closed, with before/after numbers and binary identity recorded.
