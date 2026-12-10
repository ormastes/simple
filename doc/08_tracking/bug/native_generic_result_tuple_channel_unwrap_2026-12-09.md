# Native MIR rejects generic nominal slots in checked-channel constructor Result

- Status: open, native build failed before execution.
- Owner: compiler MIR Result tuple layout and generic specialization.
- Reproducer: `test/fixtures/runtime/channel_checked_native_probe.spl:31`.
- Source revision: `47691785414`; admitted Phase 2 producer from attempt 4
  (compiler identity recorded in the producer receipt).
- Actual command: native-build with entry closure, core-c-bootstrap runtime
  and two workers. Exit 1. Build log SHA-256
  `c27be3fb236691e3830c685db5c8dd8b38995eebee22c143dbece84a10df098b`.
  A preceding single-worker invocation failed admission, not compilation.

The constructor has return type `Result<(Sender<T>, Receiver<T>), text>`.
The native fixture's `bounded_typed_channel<text>(1).unwrap()` fails with
`unsupported Result unwrap payload type: slot 0 is Named(args=1)`. The
subsequent unresolved methods on the tuple's sender and receiver follow
the missing inferred payload type. No assertion ran.

`_MirLoweringExpr/result_tuple_payload.spl::result_try_tuple_nominal_owner`
currently rejects any Named with nonempty generic arguments before resolving
declaration or checking relocated layout identity. The existing
unimported-record Result tuple repair addresses non-generic declarations;
generic instantiations additionally need a proven specialization identity,
concrete field shape and method targets. Do not simply relax the argument
count guard or substitute a raw handle for the public typed contract.

Closure: a native build and execution of the original constructor/checked
send scenario, positive and negative generic nominal layout cases, and
the existing non-generic tuple/provider cases. A narrower raw-provider
fixture is retained separately to isolate the checked status ABI; it
cannot qualify the generic channel contract or UnsupportedTransfer.

The separate raw provider executable built successfully from `73a2aef9e583`
with the same attempt-4 compiler; binary SHA-256
`79502a81c025d8b08e18f3d90240dc93e8c224f6c89ac0351ee0607c26dd1ffe`.
Run exit 4: `FAIL: provider retry or duplicate delivery` after passing the
initial accepted/full and first-receive checks. Build log SHA-256
`4447dd041998344693162919afa0b940b02519c8caac68b01e1278eabc896005`;
run log SHA-256 `589f324445b8e2b5505bd36e4811519d47db70b4a39043eb3c8d6778101d9129`.
The combined assertion has three independent checks (retry accepted, exact
second item, empty receive nil); the next diagnostic separates exit codes
without weakening any assertion. This is a further actual failure, not
proof of the typed constructor or provider behavior.

Follow-up source repair admits only a layout-invariant generic class with
primitive concrete arguments, an exact qualified owner and arity, unique
layout proof, and binder-independent stored fields. Generic structs/enums,
nested generic arguments and binder-dependent stored fields still fail
closed. Added local and imported-constructor MIR regressions including a
same-leaf decoy class; the provider test requires exact qualified calls and
both concrete projected argument types from explicit type arguments.
This source change is unexecuted, and does not establish that the original
channel call now lowers or that its provider passes. The raw receive
failure is independently tracked in
[native_channel_empty_receive_nil_2026-12-09.md](native_channel_empty_receive_nil_2026-12-09.md).
