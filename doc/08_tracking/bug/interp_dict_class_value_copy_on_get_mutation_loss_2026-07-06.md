# Interpreter: `Dict<K, ClassInstance>.get()`/`.set()` copies the value — mutations through the fetched instance are silently lost

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Resolved by ruling 2026-09-27 — copy is the specified behaviour (not a defect)

Owner ruling 2026-09-27: classes are value types
(`doc/07_guide/language/capability_library_authoring.md:33`, "`val b = a`
copies"). The interpreter's copy-on-`get` is therefore correct, and the
in-tree `caches.set(id, cache)` write-backs in `host_compositor_entry.spl` are
the required idiom, not a workaround. Gate retargeted to value semantics:
`test/01_unit/compiler/interpreter/dict_class_value_identity_spec.spl`
(interpreter engine 16/16). The JIT engine still aliases — filed separately as
`doc/08_tracking/bug/jit_class_instances_alias_instead_of_copy_2026-09-27.md`.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Date: 2026-07-06
- Severity: high (silent state loss — any cache/accumulator held in a Dict misbehaves)
- Found during: task #15 S1 cache wiring (WebRenderPixelArtifactCache in HostCompositor)

## Symptom
Fetching a class instance from a `Dict` and mutating it does NOT persist: the next `.get()`
returns the pre-mutation state. Hit/store counters and last-rendered-content fields on a
cache object stored in `HostCompositor.content_caches: Dict<window_id, WebRenderPixelArtifactCache>`
were silently reset every frame.

## Root cause direction
Interpreter `Dict` get/set copy class values instead of sharing the reference (same family
as the known "Value::Dict deep-clones on cache hits" memory note and the earlier
`self.x.arr.push()` non-persistence landmine).

## Workaround (in tree, at both call sites in host_compositor_entry.spl)
Explicitly write the mutated instance back into the dict after each use:
`caches.set(id, cache)` following mutation — documented inline. Verified empirically (n=3):
nested mutation + write-back persists; without write-back it does not.

## Fix direction
Make interpreter Dict value access share references for class instances (align with class
reference semantics elsewhere), or document + lint the copy semantics. Add a regression
spec: mutate-through-get persists without manual write-back.

## Repro sketch
1. `var d: Dict<i64, C> = {}` with `class C: n: i64`
2. `d.set(1, C(n: 0))`; `val c = d.get(1)`; `c.n = 5`
3. `d.get(1).n` → expected 5, observed 0.

## Re-probed 2026-09-06 — REPRODUCED, NOT FIXED

Binary probed: `bin/release/aarch64-unknown-linux-gnu/simple` (Rust seed,
aarch64). Both engines exercised: `SIMPLE_EXECUTION_MODE=interpret` (tree-walk)
and `env -u SIMPLE_EXECUTION_MODE` (default Cranelift JIT). Probe sources are
listed with each entry; they were run on both lanes and compared.

Still live on the interpreter, exactly as the record's repro sketch predicts:

```
DICT_MUT=0        # expected 1
```

after `d["a"] = Counter(n: 0)`, `d.get("a").unwrap().bump()`, re-`get`. Probe
`_scratch/p_cls.spl`. (The JIT lane could not be compared on the same probe: it
stops earlier on an unrelated `Option<ClassInstance>` receiver-resolution defect
— `.is_some()` on a `Dict.get()` result of class type binds as
`Counter.is_some`. That is noted in
`doc/08_tracking/bug/jit_is_some_is_none_method_dispatch_gap_2026-08-17.md`
under "Still open, adjacent".)

**Deliberately not fixed here, and why.** The value representation already has
the right carrier: `Value::ClassInstance(Arc<ClassInstance>)` shares identity,
while `Value::Object { fields: Arc<HashMap<..>> }` is copy-on-write and is what
class values actually use. Switching classes onto `ClassInstance` is not a local
edit — `compiler/src/value.rs:1756-1765` records that neither primary resolution
path has a `ClassInstance` arm (field access in `interpreter/expr/calls.rs` and
method dispatch in `interpreter_method/mod.rs` both match only `Value::Object`),
so flipping the constructor without adding both arms plus an audit of every
remaining `Value::Object` site would trade silent state loss for silent
resolution failure. That is a semantics change with its own verification pass,
not a bug fix to fold into an unrelated session.
## Re-verification 2026-09-06 (bug-db closeout pass) — FIXED under JIT, STILL BROKEN under the interpreter

A regression spec already exists for this exact bug:
`test/01_unit/compiler/interpreter/dict_class_value_identity_spec.spl`. Ran it
on this host's deployed seed:

```
✓ persists a mutation made through Dict.get without a manual write-back
✓ persists a mutation made inside a callee through a dict-valued field
✓ keeps identity through other container kinds, not just Dict.get
✗ behaves identically on both engines and reports no failure
    expected true to equal false
Results: 4 total, 3 passed, 1 failed
```

The three JIT-mode checks (run under `SIMPLE_EXECUTION_MODE=jit`) all pass —
`Dict.get()`/callee-field-dict/array-element identity are all fixed under
JIT. The failing fourth example compares BOTH engines. Running the sibling
probe directly under `SIMPLE_EXECUTION_MODE=interpreter`:

```
FAIL dict_get_mutate_int got=0 want=5
PASS dict_get_mutate_text
FAIL dict_text_key got=10 want=99
FAIL callee_field_dict_hits got=0 want=2
FAIL callee_field_dict_last got=none want=seen
FAIL array_elem_identity got=1 want=42
FAIL two_handles_alias got=0 want=77
DICT_CLASS_IDENTITY PROBE: FAILURES=6
```

The tree-walk interpreter — the ORIGINAL reported lane, per this doc's title
and its "Root cause direction" section — still reproduces the defect almost
completely (6 of 7 checks fail). **Conclusion: PARTIALLY FIXED.** The
production-relevant JIT path (`bin/simple run`, the default engine) is fixed;
the interpreter path (what `bin/simple test` spec BODIES execute, and what
this bug was originally filed against) is not.


## Suite-fix rerun 2026-09-20 — REPRODUCED on post-spawn-fix seed

Suite-fix lane (`suite-2026-09-18`, Windows) re-ran
`test/01_unit/compiler/interpreter/dict_class_value_identity_spec.spl` with the
rebuilt seed carrying the test-mode child-spawn fix (0b28248caa3,
1f557a02987). Child spawns now work, so the real residual pin is visible
unmasked: examples 1-3 (JIT probe) pass; example 4 (both-engines parity) fails
with `expected true to equal false` because the direct interpreter probe still
prints the identical 6-of-7 failure block quoted above. No change vs the
2026-09-06 verdict — the interpreter-lane class-instance copy remains a
semantics-change debt, deliberately not folded into the spawn-fix lane.

## 2026-11-04 note (fix-classref lane): FIXED by the default flip

`Dict.get` on a class value now returns the SAME handle in the seed interpreter:
`Value::aggregate` yields `Value::ClassInstance` by default
(`class_instance_storage_enabled`, src/compiler_rust/compiler/src/value.rs;
`SIMPLE_INTERP_CLASS_REF=0` is the legacy opt-out). The gating spec
`test/01_unit/compiler/interpreter/dict_class_value_identity_spec.spl` and its
probe were retargeted from the 2026-09-27 value-type oracle to the reference
contract (design: `class_instance_reference_storage_2026-11-03.md`) and pass
5/5 on the rebuilt seed; the probe now also pins the `struct` copy half.
Coordinator owns the bug_db status change.

## Verification 2026-11-25 (P1 ledger sweep, Windows worktree) — RESOLVED stands

Re-verified on the pinned tracked binary (`bin/simple.exe`, 38,403,072 B, Rust
seed v1.0.0-rc.1) by running the spec's sibling oracle probe
`test/01_unit/compiler/interpreter/probe_dict_class_value_identity.spl`
directly:

- Interpreter lane (`SIMPLE_EXECUTION_MODE=interpret`): **20/20 PASS** —
  `DICT_CLASS_VALUE PROBE: ALL PASS`. The bug's original lane (mutation
  through `Dict.get`, callee-field dicts, array elements, two handles,
  `val b = a`, plus the struct copy half) is fully fixed.
- JIT lane (default): 18/20 — two rows fail: `struct_dict_get_original_unchanged`
  (a JIT struct copy-semantics residual, family of
  `jit_struct_assignment_aliases_not_copies_2026-08-10.md`) and
  `dict_write_back_idempotent` (`d.set(1, c)` write-back of a class instance
  then `d.get(1).hits` reads a tagged artifact `103079215111` instead of 5 —
  a JIT dict-set artifact, not the copy-on-`get` interpreter defect this
  record gates). Every copy-on-`get` row — the defect filed here — passes on
  BOTH lanes; the two JIT failures are adjacent JIT-lowering residuals
  outside this record's scope and are not re-filed here.

The gating spec `dict_class_value_identity_spec.spl` is not runnable end-to-end
at HEAD: the default runner fails on `unknown decorator
'@representation_boundary'` (pinned-seed/source drift at release/1.0.0 HEAD)
and the Rust-runner lane cannot spawn the probe subprocess verdict cleanly on
this host. The direct probe runs above are the same oracle the spec wraps.
