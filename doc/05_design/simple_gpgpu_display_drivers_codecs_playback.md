# GPGPU, display, codecs, and playback detail design

This design implements the [release architecture](../04_architecture/simple_gpgpu_display_drivers_codecs_playback.md) incrementally on `release/1.0.0`. The names below describe contracts. The release architecture owns the performance and product targets. Each qualification row needs an executed receipt before promotion.

## Shared compute ownership

Extend `ExecTarget` and backend capability resolution in `src/lib/nogc_async_mut/compute/exec_target.spl`. A prepared operation records the requested target, its enforcement mode, the admitted actual provider, the provider-issued session, the operation and numeric policy, and the pipeline binding. An admitted provider checks the supported operation against resource layout, device residency, precision and work geometry. Resolve once per prepared operation and reuse the binding while the device generation and pipeline configuration match.

The NoGC GPU provider owns native sessions, resources and submissions. Use `native_session_owner_v1.spl` for ticket ownership and retain the v1 provider ABI. Introduce a versioned extension only for capabilities that require native command batches or typed resources. A buffer view carries an allocation identity and an offset and byte count. Check offset against capacity before checking count against remaining capacity. A surface additionally carries compatible plane and synchronization information. Consumers hold leases through the last provider dependency. Thin profile adapters preserve current resource and operation entry points.

For a required unsupported route return a typed selection error before recording. A suggested route may choose an admissible CPU implementation before submission. A submission that may have reached the device retains resources in the owner until provider resolution or teardown. Publication and presentation each consume independent observations. On reset, invalidate the old generation before accepting new work. An adapter may report software execution only with the actual executor identified.

The GPU lane first wraps the real reduction and resident adapters, then pilots one upload, resident transform, reduction and readback call chain. D3D12 enters via ProcessingIR with the standalone probe as a hardware control. GPU consumers switch defaults independently once direct and shared paths meet the architecture's paired evidence requirements.

### D3D12 batch ticket

The ProcessingIR adapter in `src/lib/gc_async_mut/processing/directx_hlsl_d3d12.spl` goes through the provider/session owner. The batch runtime in `src/runtime/spl_d3d12/spl_d3d12.c` owns command and resource references. The current fence-only ticket and early retirement need to change together. Each ticket binds the device/session generation, queue, recording slot, retained inputs and outputs, and the fence target when one was armed.

| Phase | Owner action |
| --- | --- |
| Recording | Validate before recording. Reject and release immediately if preparation or command-list close fails before execution. |
| Submitted | Mark the ticket as submitted as soon as `ExecuteCommandLists` is issued. If `Signal` succeeds, associate its fence target. An incomplete fence or wait timeout leaves the ticket pending and keeps its references. |
| Submission unresolved | If `Signal` fails after execution, return a positive ticket whose typed status reports uncertainty. Quarantine the recording slot and resources. Deny reset, reuse, replay and new device-generation admission while the owner resolves the old work. |
| Terminal and retired | Establish completion from the armed fence or from a provider-confirmed safe terminal teardown. A completion result is available only for observed successful execution. Explicit retirement claims terminal ownership once under the owner lock, detaches the ticket, then releases its held references exactly once. Early or repeated retirement cannot release resources. |

Device teardown closes admission first, drains armed submissions or establishes a safe terminal outcome for the affected queue, then releases orphaned ticket references. Reopen admission with a new generation only after the previous native owner is fully torn down. The Simple adapter treats a positive unresolved ticket as owned work and preserves the distinction between execution completion, readback and presentation.

Exercise failure before execute, signal failure after execute, timeout followed by completion, early and duplicate retirement, device removal and stale generation rejection. Verify retained command, allocator, descriptor and resource lifetimes with a counted fault harness. The physical AMD Windows gate requires actual D3D12 execution and exact readback from ProcessingIR, with the standalone probe as control.

## C0 media and decoder boundary

The media lane owns `src/lib/common/media/container.spl` and the media facade. Keep bounded structural parse APIs callable. A separate bounded WebM block splitter produces packet ranges or owned packets, with exact frame-count and payload-consumption validation. Validate lacing arithmetic, signed deltas and aggregate byte limits before slicing. Treat unknown-size EBML master elements through an explicit nesting policy. Validate ISO BMFF extended sizes against remaining input. Higher-level readers build track configuration and sample indexes from these bounded elements and boxes.

A demux packet identifies the track, configuration generation, decode timestamp, presentation timestamp, duration when known, keyframe status and a bounded payload. Rescale with checked arithmetic using the existing rational timebase in `src/lib/common/media/core.spl`. Parse partial input into a bounded owned staging buffer. Consume committed elements only once. On seek or discontinuity, retire old queued packets and surfaces and increment the generation before restarting decode.

A decoder admits a codec, profile, bit depth, format and configuration. Its results distinguish output, need for input, drain completion and error. CPU output is owned PCM or pixel storage. Hardware output is a provider surface lease. Browser MSE and the local player consume the same packet and decoder interfaces. Their buffering and presentation policies remain at the consumer boundary. Protected samples stay within the approved playback provider and use its surface and output policy.

Each software codec lands by profile, beginning with AMD Windows scalar conformance and then AVX2 parity and timing. Ubuntu Spark and SimpleOS confirm separate NEON and product rows. Update the format policy only after the claimed profile and route meet the required conformance and performance checks.

## Display producer and monitor evidence

The display lane owns SimpleOS drivers and the Ubuntu userspace adapter. Extend the existing display boundary and use `render_surface_contract.spl` for submission and surface identity. The connector snapshot records output identity, generation, mode and connection status. Hotplug or reset invalidates snapshots and leases from prior generations. Mode and EDID decoding are pure and bounded. The first driver slice adds `os.drivers.gpu.edid_base.edid_parse_base` to validate the base header and checksum and expose ordered base detailed timings and the extension count. Extension negotiation stays with a later driver slice. The driver or compositor owns resource binding and presents using authenticated platform observations. Keep submitted, complete, presented and released as separately correlated events.

Reuse the QRB2210 DRM/KMS binding and receipt checks where the selected board uses that path. Ubuntu browser windows use Wayland and PipeWire. Direct KMS is a separate exclusive-ownership test or kiosk route. DMA buffer import needs matching device, layout and synchronization. Other supported routes use counted staging. VirtIO scanout, Venus rendering and host offload each retain their actual executor and visibility evidence.

Fixture EDID and hotplug cover clear display capabilities. Protected output depends on live platform protection observations and approved provider admission. Loss closes protected presentation before another protected frame is published. A subsequent successful provider observation on the current generation is required to resume. Preserve the distinction between connector identification and the provider's protection state.

## Verification handoff

| Lane | SPipe scenarios | Required acceptance evidence |
| --- | --- | --- |
| GPU | Require rejects unsupported operations, stale resource and cross-device views fail, known-good resident output matches the oracle, uncertain submission preserves ownership | Actual native device, operation, artifact, copy counts, output and matched performance on each named backend |
| Media | Truncated and oversized boxes, lacing budgets, partial append, timestamp discontinuity, seek and stale-output rejection | Independent decoding evidence per codec profile plus actual runtime and performance receipts |
| Display | Invalid EDID, stale-generation present, hotplug, failed release correlation and protection loss | Clear scanout on the actual connected monitor, then separately an approved protected playback test with genuine platform status |
| Playback | Local A/V, seek and display transition; public YouTube guest journey; approved commercial playback by service | Packaged browser launch, observed audio and displayed frames, actual path, timing and driver identity |

The media and display lanes can land bounded parser and evidence-contract slices independently. The shared GPU owner controls session and surface changes. Integrate browser and player once the media and display facades have executable tests. The integration owner checks source identity, runtime, hardware and assertion counts before accepting a lane as qualified. Compile failures, fixture-only results and disconnected monitors leave the dependent hardware rows open.
