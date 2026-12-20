# CompilerDriverV1 bootstrap activation is blocked on a callable provider loader

- **Status:** wait-verify (2026-12-08 ARM64: `src/app/cli/bootstrap_main.spl` retired in `a6d7d7489b9`; `bootstrap_driver_provider_client_v1_spec.spl` 9/9 PASS and `native_build_bootstrap_lane_contract_spec.spl` 8/8 PASS; `driver_provider_v1_spec.spl` 3/4 on unrelated `atomic_int_new` visibility in `process_ops.spl`; waiting-for self-host bootstrap activation verification in `src/app/cli/main.spl`)

## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Impact

`src/compiler/80.driver/driver_provider_contract_v1.spl` and
`driver_provider_in_process_v1.spl` now define and implement the first coarse,
opaque numeric session/request/result boundary. The adapter keeps
`CompileOptions`, `CompilerDriver`, diagnostics, AST, HIR, and MIR private.

The concrete import in `src/app/cli/bootstrap_main.spl:11` cannot yet be
removed safely. That entry calls the concrete driver at
`src/app/cli/bootstrap_main.spl:330` and
`src/app/cli/bootstrap_main.spl:441`. Its existing comment records that the
previous lazy-library attempt linked undefined driver symbols because no
dynamic compiler artifact existed.

Replacing the import now would either restore that undefined-symbol failure or
invent a fallback that silently claims dynamic activation while still using
the statically linked driver. Both violate fail-closed provider admission.

## Unblock condition

The provider-loader lane must supply all of the following:

1. an independently built compiler-provider artifact exporting a
   process-callable `simple_provider_query_v1` entry;
2. native/SMF loader admission proving artifact digest, ABI/target,
   descriptor prefix, interface major/minor, and process-callable address;
3. a bootstrap-safe client for the numeric CompilerDriverV1 operations;
4. focused link/run evidence that `bootstrap_main.spl` has no concrete driver
   import or undefined driver symbols; and
5. fail-closed evidence for missing, non-callable, incompatible, and malformed
   providers without Rust-seed or static-driver fallback.

Current partial support: `src/os/smf/provider_loader.spl` proves SHA-256
artifact identity, capability/ABI/interface policy, symbol resolution, and
process-callability; `provider_generation.spl` retains pinned in-process
generations. No compiler-provider shared artifact, raw query-call bridge,
signature/target proof, or loader-handle/generation lifetime coupling exists,
so the concrete bootstrap import remains required.

Owner: provider loader / bootstrap-core integration lane.

Bootstrap reason for the current provider-boundary implementation: `none`.
Only the new provider modules and focused tests are expected to rebuild.

## Triage 2026-11-11 (p3fix-p2a-20261111 lane) — prerequisites landing; still blocked, LIVE

Re-verified at release/1.0.0 tip (worktree @ 79d5af6723f6). The unblock
condition is partially met — substantially more than the doc's "Current
partial support" records — but the activation itself (removing the concrete
driver import from `bootstrap_main.spl`) has NOT landed:

- **Unblock item 1 (raw query-call bridge) — landed.**
  `src/compiler/70.backend/linker/linker_pack_entry.spl:26,52` exports
  `@export("C") simple_provider_query_v1(request_address, result_address)`
  and `simple_cli_command_invoke_v1`, implementing the real linker-pack
  command/query over the provider query wire format. The doc's "no raw
  query-call bridge" no longer holds.
- **Unblock item 3 (bootstrap-safe client) — landed, env-gated.**
  `bootstrap_driver_provider_client_v1` exists with an opt-in route: default
  stays on the direct driver; when the provider env is set it pins the
  CompilerDriverV1 interface/ABI in the admission request and fails CLOSED —
  missing artifact → diagnostic + exit code 3, artifact outside approved
  roots → refused.
- **Unblock items 2/4/5 (default activation) — NOT landed.**
  `src/app/cli/bootstrap_main.spl:13` still imports
  `compiler_driver.driver.{compiler_driver_create, compiler_driver_run_compile}`
  and still calls both at :711-712 and :845-846. The independently built
  compiler-provider artifact with link/run evidence that bootstrap_main has
  no concrete driver import is still pending, and that proof needs native
  builds of the bootstrap entrypoint — provider-loader / bootstrap-core
  integration work owned by another lane.

Fresh spec evidence (tracked seed binary, interpreter, --no-cache):
`bootstrap_driver_provider_client_v1_spec.spl` 9/9,
`provider_cli/compiler_driver_provider_v1_spec.spl` 5/5,
`driver_provider_v1_spec.spl` 4/4, `driver_provider_compile_wire_v1_spec.spl`
4/4 — all green at tip.

Status stays open (LIVE): gated on the provider-loader/bootstrap-core lane's
native activation evidence, not on further code from this lane.

## Triage 2026-11-25 (p2w1-ab lane) — still blocked, unchanged

Confirmed at release/1.0.0 tip (38265c7f249): the concrete driver import is
still present in `src/app/cli/bootstrap_main.spl` (its header comment still
records the undefined-`compiler_driver_create`/`run_compile` dynload dead
end), so the 2026-11-11 triage verdict stands — activation is gated on the
provider-loader / bootstrap-core lane's native build+link evidence, which
this Windows lane cannot produce (pinned Rust seed only, and it rejects the
`@representation_boundary` decorator tree-wide). No code change; status
remains open.

## Wave 5 Update (2026-11-27) — `fix-implemented-verification-pending`

- **Wired callable driver provider loader into `src/app/cli/bootstrap_main.spl` (`w5-2-simpleos-kernel-boot`)**:
  - Imported `BootstrapDriverProviderRouteV1`, `BootstrapDriverProviderOutcomeV1`, `bootstrap_driver_provider_route_v1`, `bootstrap_driver_provider_compile_v1` from `app.cli.bootstrap_driver_provider_client_v1` (backed by `os.smf.provider_loader`).
  - Both positional native-build (`run_native_build_bootstrap` -> `run_native_build_bootstrap_leased`) and SMF compile (`run_compile_bootstrap`) now check `bootstrap_driver_provider_route_v1()` before creating `compiler_driver_create(options)`. When `provider_route.requested` is true (`SIMPLE_BOOTSTRAP_DRIVER_PROVIDER`), compilation dispatches through `bootstrap_driver_provider_compile_v1(provider_route, options)` and fails closed with `provider_outcome.exit_code` (`3`) on loader refusal without falling back to the statically linked driver.
  - Default bootstrap builds keep the existing statically linked route until self-hosted bootstrap produces and verifies the live dynamically loaded `CompilerDriverV1` provider artifact.
- **Host specs run post-edit (interpreter, 3-slot semaphore)**:
  - `test/01_unit/app/cli/bootstrap_main_driver_provider_wiring_spec.spl` -> `2 examples, 0 failures`.
  - `test/01_unit/app/cli/bootstrap_driver_provider_client_v1_spec.spl` -> `9 examples, 0 failures`.
  - `test/01_unit/app/cli/native_build_bootstrap_lane_contract_spec.spl` -> `11 examples, 0 failures`.
- **Verification pending**: `waiting-for: self-host bootstrap activation verification`.


