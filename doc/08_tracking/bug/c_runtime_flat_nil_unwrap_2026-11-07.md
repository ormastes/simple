# Flat-nil unwrap in the C runtime — verification waiting

Canonical flat nil passed through rt_unwrap_or_trap because enum probing returned a negative enum id. The helper now compares the full word with rt_core_nil before that passthrough and reuses the existing boxed-None diagnostic, flush and abort. Zero, false, true and Char carriers remain distinct; other enum/Result handling and ABI are unchanged. Rust and PureCore are separate providers.

The permanent fixture is src/runtime/test/rt_unwrap_flat_nil_selfcheck.c. Its present mode requires 21 exact checks over seven canonical carriers through direct unwrap, real Array.push/pop and boxed Some. Separate nil, empty-pop and boxed-none modes print a pre-call marker and must abort without returning. Link it only against the actual selected canonical core-C archive, using the pinned runtime_value.h and normal provider provenance. An extracted helper, weak stub or duplicate-provider link is not qualification.

STATUS: WAIT_VERIFY. Direct C runtime verification and the historical comparison are complete. Source-matched downstream qualification remains open. The historical Array.pop aggregate-payload issue is not closed by this repair. Source landing does not imply runtime PASS. The qualification oracle must require platform abort status, exactly one established None diagnostic and pre-call marker, empty stdout, and no normal-return marker. Generic nonzero exit is insufficient. Retain the artifact/archive/tool/link bindings and each child stdout/stderr/status.

## Direct C runtime verification, 2026-12-01

The Linux x86-64 capsule from [#13283](https://github.com/ormastes/simple/pull/13283) passed all 76 canonical checks. Its
`libsimple_runtime.a` SHA-256 is `f875b6199b2e735a8dd89303e64fe9d532fcad889931ab2092a8dd7f96fa56c5`
and its capsule manifest SHA-256 is `b3f327d19dfa4127a3d2743030f39b69e10445addcd1431c026be04ded8d3677`.
The permanent fixture linked `rt_unwrap_or_trap` to the archive's real
`runtime_native.o` and passed all 21 present-value assertions. Each of
`nil`, `empty-pop` and `boxed-none` received `SIGABRT`. Each child's
stderr contained exactly its pre-call marker and the established None
diagnostic, stdout was empty, and no child returned from unwrap.

The pre-fix `ec58a326503a500c8aff5c66aded346d03a9bca1` comparison
passed the 21 present-value assertions and the boxed-None abort. Flat nil
and empty pop returned normally from unwrap and produced the fixture's
unexpected-return status 67. This archive was built by its canonical
builder and failed its separate oversized raw-scope timing gate, so it
serves as a behavioral comparator.

The pinned Phase 2 native probe lowered the method through
`rt_unwrap_or_self` and `rt_panic`. Qualification still requires a
source-matched downstream native build that exercises `rt_unwrap_or_trap`
and retains the actual provider binding and child results.
