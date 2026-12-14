# Checked channel adapter collapses provider send status

**Status:** repair implemented; failed-before and fixed-after installed execution pending.
**Priority:** P2 (bounded service worker correctness).
**Owner:** existing `std.nogc_sync_mut.concurrent.channel` adapter, runtime provider and compiler runtime dispatch owners.
**Revision:** 64b7d8c82b8adb46c18634f288bc11f7fabb647f.
**Trace:** REQ-STRONGER-TYPES-P4-CHANNEL, REQ-PROD-005, NFR-PROD-003;
completion plan A10/S4/C4.

## Observed source mismatch

- `src/lib/nogc_sync_mut/concurrent/channel.spl` declares
  `rt_channel_send<T>` as a 1/0 compatibility ABI and calls that function
  inside `Channel.try_send_status`. It tests for status 2, then consults
  `is_closed` again to distinguish Closed from UnsupportedTransfer.
- `src/compiler_rust/runtime/src/value/channels.rs` exposes
  `rt_channel_send_checked` with explicit 0/1/2/3 outcomes, but maps all
  rejections to 0 in `rt_channel_send`.
- `src/runtime/runtime_native.c` likewise normalizes the checked outcome to
  1/0 in the legacy entry point. Its checked path can return 2 for a bounded
  provider at capacity. Provider transfer restrictions differ by runtime.
- The typed sender's own finite-capacity gate can detect Full before invoking
  the adapter, which is why a capacity-one test alone cannot prove the
  underlying provider status mapping.

This makes the documented atomic checked decision untrue for the current
adapter. On a provider with a smaller finite queue than the caller's typed
capacity, an open full provider rejection can become UnsupportedTransfer;
a later close observation can also change the reported cause.

## Reproduction to execute

Use an admitted full CLI/provider with the Rust runtime's finite provider
queue. Construct a typed endpoint with capacity above that provider's
capacity, fill the actual provider using supported scalar payloads, and
attempt one extra item. The expected result is `CheckedSendError.Full`
with that item retained; drain one and retry it. A compatibility-only
rejection is not proof of the checked status. Separately exercise a
known provider-rejected mutable payload and verify the value is retained,
the endpoint remains open, and no new item is delivered. Keep the direct
provider ABI checks in `channels.rs` as separate evidence.

At the evidence revision, the existing direct C harness
`sh scripts/check/check-serial-baud-and-channel-checked.shs` exited 0 with
`rt_serial_baud_and_channel_checked_selfcheck: PASS`. Among its assertions,
a full capacity-one provider returns 0 from legacy send and 2 from checked
send for the same rejected value. This proves the C ABI distinction, not
execution of the Simple adapter. It is not a Rust provider or installed
SDK receipt.

The missing installed Linux full CLI blocks an executed reproducer now.
Do not classify this as a confirmed runtime failure until the exact
producer/provider and observed result are recorded.

## Repair / acceptance

After failed-before evidence, use the checked ABI in the existing Simple
adapter with direct status mapping, and verify runtime dispatch registration
in each supported engine. Keep legacy boolean operations unchanged.
Provider capabilities must stay honest: UnsupportedTransfer may be
inapplicable to an unrestricted provider. Test actual provider-full,
closed, transfer rejection, accepted, and typed capacity-one/legacy
compatibility outcomes; use a provider-specific fixture rather than
inventing a portable rejected representation. Do not close this bug until
the relevant installed backends have current receipts.


## Pending candidate repair

The Simple adapter now calls the existing `rt_channel_send_checked<T>`
once and maps 0/1/2/3 directly; unknown values fail rather than silently
inventing a provider outcome. Raw and typed legacy `send`/`try_send` keep their boolean entrypoint
and capacity/closed compatibility behavior without requiring checked dispatch. The prior admitted Stage2 executable has a defined
`rt_channel_send_checked` symbol (observed with `nm -g`); this is only link
evidence, not a new runtime test. The new
`test/fixtures/runtime/channel_checked_provider_posix_spec.spl` creates
an actual capacity-one provider handle, checks Full while open, drains and
retries the same value, and checks Closed. This bypasses the typed sender's
software capacity gate so the original provider-status mismatch is exposed.
Run this suite against both the original adapter and the repaired adapter
with the exact native producer, and qualify every advertised dispatch mode.
The Rust seed interpreter registry source still exposes the legacy bool
entrypoint; it is not a release test producer. Do not infer that a checked
symbol exported by the native binary is callable in every execution mode.

Astra found the legacy typed methods previously depended on checked dispatch.
They are now routed through the existing boolean provider API, still sharing
the typed capacity gate; checked status itself has no fabricated fallback.
The native POSIX fixture is explicitly selected rather than discovered in the
generic suite. Windows provider stubs and interpreter-owned handles require
separate capability/dispatch qualification.

Source-only SFFI audit on this candidate: pointer/reference checker returned
22 findings; host mapping returned zero new gaps but all link/runtime
qualification remained untested; C contract checker reported 65 compiled
PASS / 152 FAIL / 461 UNTESTED rows, link UNTESTED. The checked send symbol
was not among the emitted contract rows. These broad audits do not qualify
the new declaration. The general SFFI backlog inventory also failed.
Record installed provider execution before closing.
