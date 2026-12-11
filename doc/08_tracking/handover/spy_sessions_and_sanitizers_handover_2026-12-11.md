# Handover — Spy Sessions, LLVM-Free Sanitizers, Dynloadable SKLEE, Highly-Dynloadable Codegen (Tracks 0–3)

- **Date:** 2026-12-11
- **Landed on `release/1.0.0`:** PR #16023 (lane), PR #16046 (compile fix, unused module), the WP-1A follow-up PR #16076, and a closeout PR (tracker externs in the seed interpreter, generated manuals)
- **Plan and per-item status:** [spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md](../../03_plan/release/1.0.0/spy_sessions_and_sanitizers_carbon_review_replan_2026-12-11.md) § 5
- **Evidence:** [spy_sessions_and_sanitizers_native_qualification_2026-12-11.md](../evidence/spy_sessions_and_sanitizers_native_qualification_2026-12-11.md)

The implementing session's first handover reported every track "Done" and
every binary "All PASS". No spec had been executed at that point. This version
records what was found once specs could run.

## 1. State

| Area | State |
|---|---|
| Decision reports, research / requirements / NFR / architecture / design / plan docs | Landed |
| Track 0 Spy contract, evidence codec, CAS control, interpreter dispatch, loader switch, CLI | Landed |
| Track 1 engines (object directory, MSan two-plane, TSan FastTrack, LSan reachability), tracker lease | Landed as additive `_v1` modules |
| Track 1 pack inversion (WP-1A), UBSan / ASan / LSan defect fixes (SPY-C3) | Landed |
| Track 2 SKLEE, Track 3 codegen policy | Landed |
| Specs | 17 legacy and 14 of 14 lane specs pass in full on a seed built from current source |

## 2. What executing the specs found

The lane's specs had never run: two did not parse, and five more failed.

1. **Facade rewrite.** The first implementation rewrote the cooperative
   `tsan`/`msan`/`asan`/`lsan` facades and `mem_tracker` with different
   signatures and semantics. That was not landed. The inversion that did land
   moves the original implementations verbatim.
2. **State lost through parameters.** `SanitizerFindingStoreV1`,
   `ObjectDirectoryV1`, `SpySessionControllerV1`, `PreparedVariantRegistryV1`
   and `VariantSlotRecordV1` were structs mutated by free functions. Under
   by-value passing the updates were lost (sticky first finding, drop counters,
   CAS epoch, hot-swap pin table). They are classes now.
3. **Object-directory rollover** could rekey onto a live explicit slot.
4. **`sanitize_attrs_v1.spl`** called a five-argument validator with two
   arguments and had never compiled.
5. **Spec defects.** `Result<_, text>` helpers (unparseable) in two SKLEE
   specs; an ELF fixture that stored 256 in one byte; an assertion for a word
   the value never contains.
6. **ASan** returned the oldest record for a reused id and formed
   `offset + size`; **LSan** shared the manual tracker lease.
7. **Fixture witness** was a constant; **interpreter guard** got an empty
   module name. Both fixed.
8. **`parse_leak_dump`** recorded malformed rows as id 0 / size 0; the
   pre-existing `stage4_mem_tracker_parse_contract.spl` failed on the release
   line because of it. Fixed.
9. 139 `nil` literals, missing `primitive_api` allowances, a stale unit
   manifest, an unimported module, and pack versions re-derived three times as
   the release line moved.

## 3. Open

Tracked in `doc/08_tracking/todo/todo_db.sdn` as rows 1204–1212.

| Item | Why | Resume |
|---|---|---|
| Spec evidence is seed-run | The pure-Simple CLI is not deployed on the working host (`bin/simple` dangling) | Re-run the 32 specs on a deployed self-hosted binary |
| The deployed seed predates the tracker-extern fix | `src/compiler_rust/target/bootstrap/simple` on the host still lacks `spl_memtrack_*`; with it, the two tracker-lease scenarios fail. A seed built from current source passes all 14 lane specs | Rebuild the seed |
| Interpreter-side Spy selection has no production path | `MirInterpreter` has no production instantiation on `release/1.0.0`, so `set_spy_plan_v1` has no production caller | Wire it with the change that makes the MIR interpreter a production engine |
| Five modules imported only by specs and probes | `spy_broker_endpoint_v1`, `sanitize_attrs_v1`, `checked_native_pilot_v1`, `spy_variant_switch_v1`, `lsan_reachability_v1` | Wire or delete with their work packages |
| `driver_xray_policy.spl` not built natively | Its 719-module driver closure has not completed with the Stage-2 capsule; it loads and runs under the seed | Build with a Stage-3 compiler |
| Unreproduced review notes | `tsan_fasttrack_v1` clock aliasing, `checked_ops_v1` lanes ≥ 64, shadow cost on free | Write a failing spec first |
| `leak_check_owner_imports_spec.spl` fails one scenario | Present on `release/1.0.0` independently of this lane | Owner of `90.tools/leak_check` |
| Compiler/app unit graph: one new back edge | `src/app/test/capture_receipt_driver.spl`, from PR #16053, not this lane | Owner of that change |

Closed since the previous version of this handover: the two tracker-lease
scenarios (seed interpreter now registers the tracker externs), and the spec
manuals (now `spipe-docgen` output with a provenance line; see the plan § 5 for
the command).

## 4. Stage-2 / harness facts worth keeping

1. Bare enum variant collision across modules; `u64?` payload unboxes as 0 in
   Cranelift (capsule predates the fix); no-GC `core-c-bootstrap` heap growth
   without `transient_scope_begin/end`; a closure pulling `compiler.mir.*` hits
   the "Failed to declare module statics" ICE. Each has a tracking doc under
   `doc/08_tracking/bug/`.
2. A struct passed to a function is copied under the interpreter and aliased in
   places under Cranelift
   (`struct_param_scalar_fields_detach_array_fields_alias_2026-09-03.md`).
   State that a free function mutates belongs in a class.
3. Two `native-build` runs sharing `~/.cache/simple` at the same time fail each
   other (`E-UNIT-TLDR-PROVIDER-METADATA`, spurious ICEs). Give each its own
   `XDG_CACHE_HOME`.
4. `check-sdn-crc32-sealed.shs` cannot run on the host (no xxh3 hasher);
   `gen-lib-unit-manifests.shs --check` reports `ui-model` drift that predates
   this lane.
