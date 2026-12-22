# GPU freestanding `ud2` / no-vtable unblock checklist — 2026-12-22 (lane ct-k)

Companion to todo_db row **302** (`src/lib/gc_async_mut/gpu/engine2d/engine.spl:2279`,
release `origin/release/1.0.0` @ `5f1e910f36e`).

## What row 302 is actually blocked on

The TODO claims the freestanding `ud2` / no-vtable behaviour of the terminal
`else self.backend` rung "has never been confirmed by actually compiling", and
that the confirming evidence — *a cranelift `x86_64-unknown-none` build of an
engine2d primitive path, showing whether the trait call lowers to a trap* —
"cannot be produced without a bootstrap".

Concretely, the dependency chain is:

1. `self.backend` is declared as the **trait-typed** field
   `backend: RenderBackend` (`engine.spl:1717`). Every terminal
   `else: self.backend.<m>()` is therefore a trait-typed (duck) call. On the
   release branch there are now **41** direct `self.backend.` call sites and
   **69** `emu_*(self.backend, ...)` routes (TODO text still says 24 / 65 —
   drifted upward; the pin-everything workaround comment at `:2279-2304`
   defends all of them).
2. The trap mechanism is already proven *for the seed compiler* and *for a
   different call path*: `doc/08_tracking/bug/native_with_trait_impl_no_vtable_duck_trap_2026-07-28.md`
   decoded a real SimpleOS guest fault (`rip` → `0f 0b` = `ud2`, immediately
   after the 210-byte duck-dispatch diagnostic) through
   `compile_method_call_virtual`'s `DUCK_DISPATCH_UNSUPPORTED_SLOT` sentinel,
   reached when a trait-typed receiver's conformances are all mixin-form
   (`class X with Trait`) and no `impl Trait for Type` exists. That bug doc's
   status line reads "**compiler gap OPEN**".
3. What is still unconfirmed is the *same question under the self-hosted
   pure-Simple codegen* for the specific terminal rung — and per the repo's
   bootstrap rules the Rust seed is bootstrap-only, so the freestanding lane
   must be compiled by the admitted self-hosted binary. That binary does not
   exist yet on Windows: hence "BLOCKED ON BOOTSTRAP".

## Campaign state at 2026-12-22 (mid-lane check by ct-k)

- Latest evidence: `doc/08_tracking/evidence/win_bootstrap_2026-12-22d/README.md`
  (lane wb5, run 5): **P3a attempt 4 COMPILE-IN-PROGRESS and HEALTHY** —
  0 failed objects across every phase, and the run survived the
  `native_compile` tool-spawn window that killed attempt 3
  (diagnosis_07 cascade did not repeat). P3b/P4a/P4b not yet reached.
- Fresh check by this lane on the live build tree (`/d/wb/build/phased-selfhost/logs/stage3-a.log`):
  `grep -c '=== \[P3a\] PASS'` = **0**; log tail shows an HIR round still
  running (`remaining=1765`, `failed=0`, codegen RSS ~6.4 GiB). The Windows
  self-hosted binary has **not landed yet**; row 302 stays blocked/open.

## Queued verification (execute in order once the bootstrap lands)

1. **Admit the binary.** Wait for P3a→P3b→P4a→P4b PASS on the wb5 lane and the
   parent's admission of the self-hosted `simple` (per
   `win_bootstrap_2026-12-22d` continuity notes: do not clean `/d/wb`, keep
   `SIMPLE_LLVM_MINGW_ROOT` and the msys64/clang64 PATH prefix).
2. **Build a minimal freestanding fixture.** A tiny entry-closure program that
   constructs `Engine2D.create_offscreen(w, h)` (software lane) and issues
   `clear` + `draw_rect_filled` + one `emu_*`-routed primitive, targeting
   cranelift `x86_64-unknown-none` (the SimpleOS baremetal lane;
   `scripts/check/check-simpleos-native-surface.shs` is the existing harness
   for surface bring-up and can host it).
3. **Observe the terminal rung.** Run it (SimpleOS WM guest or the
   native-surface harness) and/or disassemble the emitted object around the
   `clear`/`draw_rect_filled` else-rung call site. Record: direct call
   (devirtualized — premise FALSE) vs `ud2` sentinel / `0f 0b` + duck-dispatch
   diagnostic (premise TRUE). Keep the receipt under
   `doc/08_tracking/evidence/` with command/status/time/RSS.
4. **Branch on the result.**
   - *Premise FALSE:* the workaround at `engine.spl:2279-2304` (pin every
     optional field to `None` in `create_offscreen`) is defending against a
     trap that does not occur. Remove it incrementally, keeping
     `engine_software_lane_contract_spec.spl` and
     `engine_branch_coverage_spec.spl` green on the hosted lane, and re-prove
     the original garbage-`vulkan_backend` defect (defaulted-field
     zero-init) is independently fixed before dropping the pins.
   - *Premise TRUE:* file/fix the pure-Simple compiler gap (mixin-form
     `class X with Trait` registers no vtable; see the 2026-07-28 bug doc),
     then rerun step 3 until the trait call devirtualizes or a typed rung
     replaces the terminal else for every reachable freestanding lane.
5. **Only then** revisit row 303's closure criterion ("shown to avoid the
   trait call on freestanding") — the two rows share the same evidence.

## Related rows

- **303** (`engine.spl:2292`): software/CPU dispatch rung — partially
  delivered on this branch (see the 2026-12-22 ct-k note in todo_db.sdn).
- **312**: detached `software_backend` copy — resolved per the software-lane
  contract spec ("Resolved defect" section).
