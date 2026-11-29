# Unknown processing completion and supervisor acknowledgement

The native async owner can reach Unknown deterministically through the test device in `src/compiler_rust/runtime/tests/vulkan_async_session_injected.rs`. This test includes the production Vulkan async owner and recovery modules. A failed fence observation produces Unknown in those modules. The injected device controls only fence observation and the outcome of waiting for device idle.

## Native ownership regression

Run the existing standalone Rust fixture with the Vulkan feature enabled.

```sh
rustc --edition=2021 --test --cfg 'feature="vulkan"' \
    src/compiler_rust/runtime/tests/vulkan_async_session_injected.rs -o /tmp/processing-unknown-native-test
/tmp/processing-unknown-native-test --exact \
    injected_status_failure_releases_only_after_exact_session_quiescence --test-threads=1
```

The exact session receives no native completion receipt. Recovery on a foreign session leaves the device untouched. Failed idle retains its command and payload. Successful idle releases both exactly once and prevents further admission. Closing the native session does not publish a receipt or free the payload twice. This is a CPU-only native owner test.

## Configured and activation lifecycle qualification

The configured Vulkan standby entry can be tested separately. App activation still rejects Vulkan, so this revision cannot reach a departing Vulkan ticket through the app. The existing injected fixture also lacks a hosted Simple provider entry. Complete the following test with an admitted standby stage and a test-only hosted adapter before claiming the full regression.

1. Extend the isolated injected runtime harness to package the existing async owner exports and the Vulkan identity, pipeline, buffer and command capabilities needed by one real configured Scan or Tile fixture. Use the existing `SIMPLE_VULKAN_PROVIDER_PATH` and matching digest and receipt through `runtime_dynload.c`. Keep the fault control in the injected device implementation of that test binary. Assert Unknown originates at the existing async owner from a failed fence query. No operation status is replaced in Simple.
2. Use one exact `ProcessingActivationOwnerV1`, a staged environment lease and a caller-serialized operation scope. Activate a replacement with a distinct admitted environment provider handle. Keep the original ticket and validate its original environment lease while the replacement is active. Wrong ticket or wrong generation must refuse recovery without attempting idle or releasing either lease.
3. Request supervisor recovery after an injected idle failure. Require Unknown observation, a retained take, live payload and live original environment lease. Retry explicitly after setting idle success. Require confirmed configured close, one physical release and invalidation of only the old environment lease. Require the original ticket still observes Unknown and a take still retains it. The replacement must remain usable.
4. Assert that one held tombstone prevents a second recovery and prevents owner shutdown from forgetting it. Acknowledge using the exact original ticket. A foreign ticket and a duplicate acknowledgement must fail. After acknowledgement the original ticket becomes stale, with zero synthesized Terminal results and zero replay.

A standalone hosted adapter can qualify the Configured boundary before the app guard is lifted. The full runner joins that proof to the Simple owner and environment lease assertions. Neither injection lane establishes hardware device-loss behavior, a driver wall-clock bound, or public Vulkan deployment support.
