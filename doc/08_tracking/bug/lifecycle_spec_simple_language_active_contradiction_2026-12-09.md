# lifecycle_spec asserts simple-language both active and inactive — 2026-12-09

Spec: `test/01_unit/lib/editor/extensions/lifecycle_spec.spl`, example
"builtins register (unactivated) and activate lazily through their own
declared events, without wildcard activation" (line 79).

- Line 82: `expect(host.is_active("simple-language")).to_equal(true)`
- Line 88: `expect(host.is_active("simple-language")).to_equal(false)`

Both are evaluated on the same `extension_host_with_builtins()` host with no
call between them that changes activation, so the example cannot pass on any
implementation. Lines 82-86 (active languages, `markdown.toggle_bold`
registered, `.md` -> markdown) also contradict the example's own title and the
lazy-host contract pinned by the next example (line 96: the builtin host
activates nothing). It reads as a stale eager-host assertion block left above
a lazy-host assertion. Not caused by the change that found it
(PR #15822, studio profile): seed run gives 9/10 with that one example red.

Measured on the seed (`src/compiler_rust/target/bootstrap/simple run`):
`SPEC FILE VERDICT ... outcome=ERROR declared>=10 executed=10 passed=9 failed=1`.

Unblock: the owner of the builtin-lazy contract
(`doc/08_tracking/bug/builtin_extensions_activate_eagerly_2026-07-30.md`)
decides the example's intent: most likely activate the languages through
their declared events (`host.activate_language("simple")`, `"markdown"`,
`"sdn-graph"`) before lines 82-86 and assert a neighbour (not
`simple-language`) stays inactive at line 88. The assertion is not weakened
here.
