# Loader provider invalidation qualification

Reviewed source: `12c4576dea8a47c3d1675e5d2bc4f9764d57f4ad`.
Scope: `ObjectProvider.invalidate_module` in the loader-owned provider.
This is a source audit and authored regression specification, not a
validated defect, performance result or native execution qualification.

The provider assigns `cache.remove(path)` back into each byte dictionary.
The historical native/interpreter return mismatch is recorded in
`doc/08_tracking/bug/dict_remove_return_value_differs_native_vs_interpreter_2026-09-13.md`,
and the semantic-cache owner carries a retained-entry rebuild workaround.
Those older records do not prove a defect in the reviewed producer source:
`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:4886` explicitly
discards `rt_dict_remove`'s status and returns `receiver_local`, preserving the
mutated dictionary for `d = d.remove(key)`. The reviewed C runtime's
`rt_dict_remove` returns an `int8_t` presence status. Adding an unconditional
survivor rebuild here would therefore introduce linear work without a
demonstrated current-source defect. No production code is changed.

`test/01_unit/compiler/loader/object_provider_invalidation_spec.spl` exercises
survivor bytes through real provider hit paths, missing and repeated
invalidation, and independent membership in the two byte caches. No test or
build was run for this slice; the prior six-attempt native-build cap remains
in force. The specification needs actual interpreter and native execution
against identified producers before it establishes parity. In particular,
an older embedded compiler does not prove the reviewed MIR routing was used.

The broader zero-compiler cache-hit requirement remains open. A loader hit
for an already loaded module returns before service creation, but first
provider acquisition calls `moduleloader_ensure_obj_taker`, which creates a
compiler context even for byte intake. Removing that dependency requires a
separate read-only provider/compiler-port ownership change; this slice does
not introduce an invalid placeholder compiler context. These in-process
path-keyed byte caches are also not a validated persistent native artifact
cache and do not establish semantic/provider/target identity admission.

This qualification slice does not change cache keys, invalidate additional
modules, or authorize artifacts using name-only identities. No speed or
memory improvement is claimed.
