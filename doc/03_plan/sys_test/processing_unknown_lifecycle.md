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

## Dynamic ABI smoke

`sh test/01_unit/runtime/run_vulkan_hosted_unknown_abi.shs` builds a test-only shared object with all 18 exact async symbols from `runtime_dynload.c::simple_vulkan_async_v1`, the optional static-origin query, the two legacy ABI identity queries, and one injected-device installer. The shared library must return zero for static-origin evidence. It checks the extension manifest and calls the real native session state machine through typed declarations from `runtime.h`. The smoke authenticates which function it resolved by exact symbol name, then verifies Unknown, foreign-session refusal, exact recovery and close with zero published receipt. It uses ordinary `dlopen` and `dlsym`.

The test adapter also binds the selected device token and UUID pair, bounded storage buffers and uploads, and the shader, pipeline, descriptor, push and dispatch recording sequence used by a compact scan. Shader setup validates the test header and creates a fixture handle. No shader executes. Binding the descriptor attaches its buffer lease to the actual async command record. An Unknown submission retains it and blocks update, descriptor destruction and free. The exact session's recovery releases the command and the 256-byte async lease. The harness then destroys the remaining fixture objects exactly once. It asserts that presentation is unavailable.

At this step the shared object exports 15 of 48 entries required by `runtime_dynload.c::simple_vulkan_required`, two additional device identity entries, and the complete async extension. The typed bind smoke exercises the raw provider ABI directly. Full production `simple_gpu_validate_surface` remains fail-closed. The smoke saves the missing capability inventory.

| Hosted control point | Remaining requirement |
| --- | --- |
| `ConfiguredSosixProcessingExecutor.open` and `_vulkan_standby_refusal_v1` | Host marshalling of `rt_vulkan_get_device` and `rt_vulkan_selected_device_identity_v1`, then admission under a test-only hosted provider. The raw fixture validates both directly. |
| `ProcessingVulkanRingDispatch.prepare`, `_create_active_program`, `submit` and `_record_program_dispatches` | The hosted Simple runner must reach the exact fixture recording operations through its existing facade. No selected-device FP32 or numerical shader qualification. Use compact Scan. |
| `ProcessingVulkanRingDispatch.shutdown` and `_drop_payload` | The hosted Simple test must demonstrate that those release calls only occur after the native proof. The typed C caller currently reproduces the required call ordering and asserts the retained buffer. |
| `ProcessingVulkanRingDispatch.observe` normal completion branch | Real readback functions are unavailable in this fixture. An Unknown must stay on the existing recovery branch, with no result generated. |
| Loader admission | Account for the 33 missing legacy operations. The inventory includes window/presentation, alternate submit/fence operations, and readback. A test loader can exercise the supported subset. A registered production provider must meet the existing full loader checks. |

## Configured and activation lifecycle qualification

The configured Vulkan standby entry can be tested separately. App activation still rejects Vulkan, so this revision cannot reach a departing Vulkan ticket through the app. The dynamic ABI fixture still lacks full legacy core compatibility and hosted Simple provider admission. Complete the following test with an admitted standby stage and a test-only hosted adapter before claiming the full regression.

1. Use the test DSO and a scoped hosted adapter to run one configured Scan fixture through the already-bound identity, pipeline, buffer and command operations. Use the existing `SIMPLE_VULKAN_PROVIDER_PATH` and matching digest and receipt through `runtime_dynload.c`. Keep the fault control in the injected device implementation of that test binary. Assert Unknown originates at the existing async owner from a failed fence query. No operation status is replaced in Simple.
2. Use one exact `ProcessingActivationOwnerV1`, a staged environment lease and a caller-serialized operation scope. Activate a replacement with a distinct admitted environment provider handle. Keep the original ticket and validate its original environment lease while the replacement is active. Wrong ticket or wrong generation must refuse recovery without attempting idle or releasing either lease.
3. Request supervisor recovery after an injected idle failure. Require Unknown observation, a retained take, live payload and live original environment lease. Retry explicitly after setting idle success. Require confirmed configured close, one physical release and invalidation of only the old environment lease. Require the original ticket still observes Unknown and a take still retains it. The replacement must remain usable.
4. Assert that one held tombstone prevents a second recovery and prevents owner shutdown from forgetting it. Acknowledge using the exact original ticket. A foreign ticket and a duplicate acknowledgement must fail. After acknowledgement the original ticket becomes stale, with zero synthesized Terminal results and zero replay.

A standalone hosted adapter can qualify the Configured boundary before the app guard is lifted. The full runner joins that proof to the Simple owner and environment lease assertions. Neither injection lane establishes hardware device-loss behavior, a driver wall-clock bound, or public Vulkan deployment support.
