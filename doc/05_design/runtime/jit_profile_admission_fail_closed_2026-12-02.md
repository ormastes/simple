# JIT profile admission: observations and baseline compilation

Requirement: REQ-09 of the combined JIT/loader plan. This source slice is not
native qualification or completion of the compiler-issued analysis contract.

## Source findings

At `3d65bbd567d75fbc4255d497cd46f90aa2792d19`, the `.sprof` bridge converts
nonempty source into `typed_mir=true` and `safe_deopt=true`. Default manager
registration and automatic discovery make the same claims without running
analyses. Explicit registration methods accept caller Boolean claims, including
one that can choose a different source string as a proven specialization.

The existing MIR optimizer owns typed transformations, but no compiler-issued,
identity-bound `AnalysisHandle` or equivalent admission registry was found in
the inspected common/optimizer/session surfaces. Adding a public record of
Boolean fields or digests would not repair that missing authority.

## Implemented boundary

The `.sprof` bridge retains names, counts and supplied source. It never creates
typed-MIR, deoptimization or semantic proof flags. Hot filtering for layout is
unchanged. Hot source-bearing observations report `missing typed_mir` for
optimization admission.

All manager registration forms retain their existing signatures but treat
Boolean claims and specialization source as advisory. Default and discovered
profiles also start without proof. A plan query cannot elevate a stored
unknown proof by passing `true` as a query argument.

Hotness separately requests baseline compilation of the original source via
the existing `_compile_function` provider path. It does not select the supplied
specialization source or invoke the source-pattern specialization provider.
This keeps useful baseline compilation available without inventing prior
analysis. Success/failure, native readiness, failed-source backoff and tier
accounting retain their existing provider checks. No Tier-2 implementation is
added, and successful specialization accounting remains zero in this manager.

The existing Rust interpreter extern owner
`src/compiler_rust/compiler/src/interpreter_extern/jit_native.rs` parses source,
lowers HIR and MIR, and compiles through its execution manager, returning errors
at each failed stage. This audit inspected that contract only; it does not
authorize running the Rust seed or claim the pure-Simple runtime supplies a
qualified native binding. `app.io.jit_sffi` is an interpreter-backed service and
cannot supply native proof. Missing or unqualified providers remain separate
execution-routing blockers.

## Evidence and remaining work

Updated bridge scenarios assert source-only rejection, exact advisory facts,
malformed-source retention and layout filtering. The new manager scenarios
assert default/discovered registration, rejection of caller proof claims and
original-source selection despite a claimed specialization. These are pure
policy checks; none enters native compilation. No tests or builds were run by
this lane, as instructed by the integration owner.

Before optional source rewrites can be re-enabled, the compiler analysis owner
must issue an opaque handle bound to exact semantic IR, target, pass identity,
dependencies and required exit/state maps. Publication must revalidate it.
Stale/cross-target/cross-generation handles and forged external records need
negative integration tests. Baseline provider failure, valid compilation and
actual native entry require source-aligned execution evidence. Neither the new
policy tests nor this design note claim that remaining route exists.
