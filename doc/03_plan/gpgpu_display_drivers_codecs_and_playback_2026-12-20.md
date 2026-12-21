# Simple GPGPU, display drivers, codecs, and playback

Final architecture, specification changes, refactoring and verification plan · 20 December 2026 KST · [Simple release/1.0.0][simple-pin] · [SimpleOS main][os-pin]

**Extend the existing Simple GPU provider and execution-target contracts into one compute path for scalar CPU, SIMD, Vulkan, CUDA, Metal and D3D12.** Wrap proven backend paths before changing defaults. Implement codec algorithms in Pure Simple, start codec qualification on AMD Windows, qualify the Pure Simple Linux adapter on Ubuntu 26.04, and deliver public YouTube in Simple Browser inside SimpleOS on Spark. Netflix, Disney+ and Prime Video remain native Spark Linux Simple Browser targets through authorized CDM and service paths.

Repository findings come from static source review and checked-in evidence. Proposed thresholds below require hardware measurement. This document consolidates the earlier [media][previous-media], [SimpleOS desktop][previous-os], [browser and assets][previous-assets], and [Pure Simple runtime][previous-pure] plans.

## 1. Existing implementation and specification gaps

| Area | Pinned evidence | Decision |
| --- | --- | --- |
| Public compute API | `Context.new` uses `gpu_none()` for Vulkan, Metal and DirectX. The GPU route of `GpuArray` owns Torch-backed resources. Generic `compute_ops` accept `ExecTarget` but their core loops are CPU reference implementations. `GpuQueue` models dependency and completion on CPU. | Retain legacy behavior through adapters. Introduce native buffers and asynchronous queues behind the same resource and execution contract. [Context][context] · [GpuArray][gpumem] · [Generic operations][ops] · [Queue][queue] |
| Target selection | `ExecTarget` has `Suggest` and `Require`. The portable backend enum omits DirectX. The separate i64 reduction really dispatches selected operations to Vulkan, CUDA, Metal and HIP. Engine2D has its own selection policy. | Extend the existing target vocabulary. Reuse the real dispatch adapters and retain per-operation capability checks and scalar oracles. [Target][target] · [Reduction][reduce] · [Engine2D selection][e2] |
| Provider ABI | ABI v1 defines device/session, resource, submission and readback calls, with a narrow operation vocabulary. Simple has a typed facade, native session tickets, admitted provider descriptors and surface receipts. | Retain v1. Add a size/version-negotiated extension for typed resources and batches where needed. Reuse the session and resource owners. [ABI][abi] · [Facade][provider] · [Session owner][session] · [Admission][descriptor] · [Surface contract][surface] |
| Vulkan and CUDA | GB10 Vulkan recorded physical and device-retained Browser/Engine2D evidence. Selected CUDA operations have physical readbacks and resident paths. | Adapt existing queues, resident allocations, caches and NVIDIA interop before common defaults change. [GB10 Browser][browser-vk] · [GB10 runtime][gb10] · [Provider evidence][provider-proof] |
| Metal and DirectX | Metal has reported native macOS pixel parity and readback. DirectX has a D3D11 compute path. The D3D12 DXIL probe passed exact readback on Intel UHD 770. Shared ProcessingIR still rejects DirectX HLSL. | Keep D3D11 compatibility. Wire in-process D3D12 into shared ProcessingIR and keep the standalone probe as a control. Qualify the shared route on physical AMD Windows. [Metal][metal-proof] · [D3D11][d3d11] · [ProcessingIR][processing] · [D3D12][d3d12-proof] |
| SimpleOS and codecs | Existing display boundary, VirtIO-GPU/Venus, sound, input and network code. The ledger still records guest browser and Venus qualification gaps. The guest entry renders local VFS HTML/fonts. Video Player has controls and sample metadata. Media includes PCM/FLAC, Y4M and bounded container primitives; the policy disables or restricts several streaming codecs. | Reuse the drivers and media facade. Prove packaged ring-3 browser launch and actual decode, audio, and scanout. Promote each codec profile and operation on evidence. [SimpleOS GPU][os-gpu] · [VirtIO][os-virtio] · [Guest browser][guest] · [OS ledger][os-ledger] · [Video player][os-player] · [Media facade][media] · [Format policy][media-policy] |

The earlier async-device-port review rejected a candidate that could construct apparent device state without proof of native ownership. The shared path must use actual provider-issued device/session identities, a single recording owner, and distinct completion and presentation observations. Kernel emission tests qualify emitted artifacts. Live execution requires the admitted device, actual submission and a verified result. [Async review][async-review] · [Emission spec][emit-spec]

**Specification verdict.** The intended layering agrees with Simple’s Robust and SoSIX/HAL design. The public API and implementation are inconsistent where a device target selects the CPU without a checked native result, where requested and actual backend are conflated, or where an API-specific session bypasses the portable ownership model. Close those contract gaps through additive adapters.

## 2. Revised GPGPU specification

```mermaid
flowchart TD
    APP["Simple algorithms, Engine2D, and media"] --> SELECT["Execution target and placement"]
    SELECT --> CORE["Typed session, resources, and commands"]
    CORE --> CPU["Scalar and SIMD providers"]
    CORE --> GPU["Vulkan, CUDA, Metal, and D3D12 providers"]
    CORE --> MEDIA["Surface and presentation interfaces"]
    MEDIA --> OS["SoSIX, HAL, and platform media"]
```

| Contract | Proposed behavior |
| --- | --- |
| API and runtime profiles | Extend `std.gpu` and the existing `ExecTarget` rather than add a parallel GPU namespace. Use one NoGC-owning implementation and thin GC, sync and async adapters. Keep the current source, ABI and runtime profiles callable during migration. Preserve existing launch grammar. Use typed library launches for queues, ranges and dependencies. |
| Selection | Admit by operation, resource kinds, geometry, numeric requirements and residency. Bind provider and pipeline at session/prepared-job creation and cache the result. `Require` returns a typed unsupported/error result when the target cannot execute. `Suggest` may select CPU/SIMD before submission and records the actual route. Keep the same algorithm call for all three execution classes. |
| Ownership and memory | Give buffers, images, pipelines and events provider/device/session/generation ownership. Validate typed layout, bounds, alignment, usage and alias/access rules. Use bounded views for subranges. Carry compatible format, plane geometry, modifier and synchronization metadata for imported surfaces. Transfers, staging and readback are explicit operations. Keep buffer and surface leases through their last dependent operation. |
| Asynchronous execution | Distinguish rejected, accepted, device-completed, published, presented and source-released states where applicable. Cancel unsubmitted jobs directly. After uncertain submission quarantine resources and resolve via the owning provider. Replay is permitted only for pure uncommitted jobs after the old execution is resolved. Invalidate stale resources on device loss, and retire only after the relevant event or provider teardown guarantees safety. |
| Robust semantics | Use domain enums for availability, lifecycle, ownership and numeric mode, typed errors for failures, and unit for successful absence of payload. Confine host pointers, sentinels, raw native statuses and `unsafe` to reviewed HAL/SFFI code. Preserve deterministic order when promised. Permit relaxed math, fused arithmetic or reassociation through an explicit numeric policy. Align with existing Simple syntax and Robust guidance. [Robust guide][robust] · [Robust layer design][robust-layers] · [SoSIX/HAL][host-access] |
| Provenance | Report requested target, actual executor/provider and device, operation/profile, completion, result validation, fallback reason and copy/readback counters. Distinguish native GPUs, software emulation and translated paths. Byte/layout checks precede command recording. Receipts used for promotion come from real provider submissions. |

Common scope is typed allocations and views, transfers, bindings, kernel dispatch, queues/events, timers and surface leases. Keep API-specific details behind capability-checked providers. Vulkan owns SPIR-V, barriers and queue families. CUDA owns PTX/CUBIN, streams/events, graph capture and warp-specific tuning. Metal owns MSL/metallib, encoders, storage modes and drawable or IOSurface interop. D3D12 owns DXIL, descriptor/root layouts, resource states, fences and DXGI interop. SIMD owns ISA probing and tails. Expose fixed-function video decode and native presentation through explicit capabilities alongside compute. Authorized protected playback stays in approved media providers. [Vulkan synchronization][vk-sync] · [CUDA guide][cuda-guide] · [Metal compute][metal-doc] · [D3D12 barriers][d3d-barriers] · [D3D12 Video][d3d-video]

Reuse existing placement and residency contracts for plan-time decisions. Use the existing portable kernel emitters and ProcessingIR wherever they cover an operation. Share typed bindings and numeric semantics. Let providers register fast specialized variants (fusion, tiling, subgroup kernels or layout-specific interop) under the same operation and result contract. Validate element layout, numeric widths, workgroup/shared-storage limits, barriers and aliasing before execution. Default application code selects capabilities and policy. Spec exceptions identify owner, device/OS predicate, reason and conformance test. Add no host/provider lookup to ordinary scalar arithmetic. [Existing SIMD/GPU/SoSIX variation design][variation] · [Existing unified kernel plan][kernel-plan]

## 3. Migration and performance equivalence

| Stage | Work | Cutover evidence |
| --- | --- | --- |
| **G0 · Inventory and spec** | Resolve backend imports and FFI edges, including aliases/re-exports, across compiler, runtime, Engine2D, browser, WM, media and processing/DB. Classify each site as shared API, provider, reviewed exception, test, or legacy caller. Extend existing specs for typed resources, required/suggested routing, precision, completion and interop. Pin current artifacts, drivers and timings. | Matrix of current call sites, owners, coverage and hardware baselines. Published spec changes and old-call compatibility. |
| **G1 · Wrap native paths** | Bind the canonical session/buffer/event interface to existing provider owners and revocable tickets. Keep ABI v1 loadable. Create a narrowly versioned extension for native queues, typed resources, batch commands or dependencies as needed. Preserve cached shaders, queues, graphs and resident allocations. | Common calls issue the same native commands and use the same artifacts and transfers. Invalid ranges, device mismatch, unknown submission, cancel and device loss exercise cleanup and errors. |
| **G2 · Cross-provider pilot** | Through one Simple call path run upload → resident transform → reduction → final readback. Cover scalar and SIMD, Spark Vulkan/CUDA, Apple Silicon Metal and AMD Windows D3D12, with AMD Vulkan as an additional route where available. Land the in-process D3D12 ProcessingIR route. | Matching declared results and actual native device identities. Required GPU rows execute with zero CPU fallbacks. Compare both paths on each same backend. |
| **G3 · Consumer slices** | Migrate shared algorithms and processing first, then Engine2D and image/media conversion, browser/WM presentation, and additional DB/compiler producers. Migrate each complete resource lifetime. Keep native command reuse, barriers, fusions, and device-resident consumer chains. | Same-backend equivalence and end-to-end product gates per workload. Record readback, interop and true present paths independently. |
| **G4 · Default and cleanup** | Change defaults only where both tests and parity pass. Preserve provider overrides and supported old packages. Add an import/host-access lint for migrated application boundaries with scoped provider exceptions. Retire superseded paths once callers and build profiles pass. | Compatibility matrix, explicit rollback configuration and evidence for each removed direct route. |

**No performance regression is the target.** Compare legacy and shared routes on the same hardware, OS, driver, build profile, kernel artifact, precision policy and workload. Require zero added native submissions, hard waits, transfer/readback bytes and steady-state allocations on the matched path. Keep fused work, legacy launch geometry and asynchronous behavior during wrapping. Measure first initialization/compile and warmed resident paths separately, with cold-start DSO loads, host-bound work, queue depth 1/N and interactive tails. Log end-to-end latency, GPU timings, throughput, host CPU, peak RSS/pinned memory/VRAM, cache bytes and the number of native operations. Test focused microbenchmarks and whole Browser, WM, codec and processing workloads.

Use at least 30 randomized paired A/B blocks across sessions, continuing when uncertainty remains. Proposed starting margins are a one-sided 95% upper bound of **1.03×** new/old p50 and p95 time, and lower bound of **0.97×** throughput, with unchanged hard product budgets. These are measurement margins. Keep the legacy route if equality is inconclusive or a hard gate fails. Tune automatic selection only after same-backend equivalence is established. Use resident and transfer-aware cost measurements when comparing different backends. [Existing paired benchmark protocol][gpu-perf]

SSpec covers checked sizes and overlapping ranges, device loss, concurrent retirement, timeout, cancellation, fallback, stable reductions and unchanged integer or declared floating-point semantics. Use a bounded lifecycle model for ownership through submission and release, backed by hardware tests with observed native events. Track syntax check, interpreter, JIT, AOT/SMF, and seed versus admitted P3/P4 results explicitly. Software/translated results and compiled-only kernels have their own evidence rows. [Physical reduction spec][reduce-spec]

## 4. Display drivers and Ubuntu 26.04

The common display interface tracks connectors, modes, hotplug, frame and present leases, device reset and output-protection status. Use one display owner and account independently for frame submitted, device complete, presented and released. Add Simple source at the driver/provider boundary where the hardware interface and compiler support it.

| Lane | Deliverable and boundaries | Verification |
| --- | --- | --- |
| **SimpleOS virtual display** | Extend existing Pure Simple VirtIO-GPU 2D, input, network and sound. Expose ordinary mode/EDID fixtures and hotplug for local clear media. Add host offload and guest Venus as distinct routes after CPU scanout works. Isolated negative fixtures exercise unavailable/lost protection. | ARM64 guest on Spark uses KVM when available. x86 guest on Spark is TCG; x86 KVM is a separate native host route. Verify local A/V plus public YouTube with actual guest audio and input. Guest GPU rendering and hardware video decode have distinct receipts. [QEMU Arm][qemu-arm] · [VirtIO-GPU][qemu-gpu] |
| **Physical SimpleOS and monitor** | Start on one reference board via checked boot framebuffer. Implement Pure Simple EDID/mode parsing, scanout, hotplug/IRQ, buffer/DMA ownership, vblank and page flips for one supported controller. Use documented registers or authorized vendor interfaces. Keep SoSIX/HAL placement for I/O, mappings and interrupts. | Pin board, controller, monitor and firmware. Prove actual visible output and audio, repeated mode changes, scaling/stride, hot unplug, reset and suspend/restart where supported. Advance from firmware framebuffer to native mode setting and then to accelerated paths with separate evidence. |
| **Ubuntu 26.04 Linux driver in Simple** | Ship a **Pure Simple userspace display/media driver adapter** over the supported stock Linux kernel drivers. Default to Wayland for normal browser windows and PipeWire for audio. Provide a separate direct-KMS test/kiosk lane, with render-node/primary-node roles, permissions and compositor ownership respected. [Render nodes][linux-uapi] · [PipeWire streams][pipewire] Import dma-buf surfaces only on matching device, format/modifier and synchronization support. Use bounded counted staging elsewhere. | Canonical documents Ubuntu 26.04 or later for supported Spark hardware. Pin the actual kernel, NVIDIA graphics driver, firmware, Vulkan ICD/decoder, compositor and monitor. Run Ubuntu independently from DGX OS. Test native window, audio, hotplug, suspend, long playback and loss/reconnect. Optional VKMS exercises clear display state. [Ubuntu on Spark][ubuntu-spark] · [Release notes][ubuntu-release] · [Linux KMS][kms] · [DMA-BUF][dmabuf] · [VKMS][vkms] |
| **Linux kernel driver feasibility** | If stock Linux lacks a required capability, choose one documented device for a minimal Simple-authored driver and an isolated test image. Prove freestanding build, kernel-compatible object/layout/calling conventions, Kbuild/modpost, interrupt and DMA rules, teardown and module signing. Use an audited narrow C ABI bridge only where needed. | A recorded load/attach/remove/recovery result on pinned 26.04 hardware. This is a separate engineering gate from the first Linux playback deliverable. [Kbuild][kbuild] · [Ubuntu Secure Boot][secure-boot] |

For protected output, test with a real compatible monitor and the platform’s authentic status. Linux connector protection is verified through the driver/compositor where the installed stack exposes it. AMD Windows uses the vendor display driver, Windows Protected Media Path and Microsoft public PlayReady fixtures. Linux Spark requires a separately authorized ARM64 CDM and service acceptance. Physical SimpleOS protected playback is conditional on an authorized board/firmware, secure media/display provider and vendor onboarding. Stop presenting protected frames if genuine output protection is lost; resume through the approved provider when protection returns. The virtual monitor qualifies clear display behavior. [Linux KMS protection][kms] · [Windows protected media][pmp] · [Microsoft test fixtures][pr-test] · [Widevine][widevine] · [HDCP compliance][hdcp]

## 5. Pure Simple codec delivery

### Quick picks by use case

| Use case | First choice | Delivery and efficiency decisions |
| --- | --- | --- |
| **Bandwidth-efficient VOD** | **AV1 Main + Opus or AAC-LC** | Prefer AV1 on clients that sustain the target resolution and frame rate. Benchmark equal visual quality against H.264 and HEVC by title class, encoder and preset. Software encoding is an offline workload until it meets the chosen deadline. Retain an H.264 or VP9 rendition for clients with better support or power efficiency on those codecs. AOMedia publishes AV1 under its royalty-free patent policy. Keep the existing distribution review. [AV1 features and benchmark context][av1-features] · [Web codec guide][web-codecs] |
| **Broad compatibility and real-time calls** | **H.264 / AVC**, plus **VP8** for WebRTC | MP4 with AAC-LC is the first streaming compatibility route. Calls use H.264 Constrained Baseline or VP8 with Opus, using the low-delay preset qualified on that device. Browser WebRTC requires both VP8 and H.264 Constrained Baseline. [WebRTC video][rtc-video] · [WebRTC audio][rtc-audio] |
| **4K/HDR delivery** | **HEVC Main10**, with **AV1 Main 10-bit** where qualified | Prefer the supported hardware decoder and qualify the exact display/HDR path. Compare HEVC and AV1 at matched quality on the actual target. Keep an SDR rendition for unsupported clients. [Web codec guide][web-codecs] |
| **Editing, proxies, color grading and mezzanine** | **Apple ProRes 422/422 HQ or 4444/4444 XQ** and **Avid DNxHR SQ/HQX or 444** | Use an appropriate 4:2:2 or 4:4:4 profile and verify bit depth and alpha per profile. Preserve high-quality masters and transcode for browser streaming. Intra-frame edit workflows trade media size and disk bandwidth for predictable frame access. [Apple ProRes profiles][prores-apple] · [Avid DNx profiles and data rates][dnxhr-avid] |
| **Open web playback and older-device coverage** | **VP9 + Opus** in WebM, with **VP8** for legacy WebRTC or peers | VP9 is a practical YouTube/web playback route. Admit VP9 in meetings by negotiation. VP8 is a WebRTC baseline and useful for older endpoints. Prefer AV1 for new bandwidth-focused renditions when the receiving hardware and measured cost support it. [VP9][vp9] · [WebRTC video][rtc-video] · [AV1 features][av1-features] |

Treat percentage savings as benchmark results. Report equal-quality bitrate or BD-rate, preset and encoder build, content mix, encode time, decoder throughput and power. AV1 and HEVC often lower delivery bitrate relative to AVC. The gain and ranking vary with the material and implementation. [Netflix AVC/HEVC/VP9 comparison][bitrate-study] · [AV1 benchmark context][av1-features]

### Codec milestones

Use the canonical media facade. Extend existing Ogg/EBML/ISO BMFF primitives into real track and sample readers. Demux yields bounded packets and timestamps. Codecs yield owned PCM or pixel/surface leases. The same decode ABI drives local player and browser. Keep audio on CPU with a preallocated PCM ring, and use existing DSP and color conversion. Use independent references such as dav1d, libvpx, libopus, FFmpeg or official test software in verification tools. Production Pure Simple software paths contain the codec algorithms.

| Stage | Pure Simple implementation | Proof |
| --- | --- | --- |
| **C0 · media platform** | Complete MP4/fMP4 and WebM track/configuration, fragment append, timestamp and seek/index semantics. Preserve PCM/FLAC/Y4M, color transforms and reordering. Add buffering, reset, partial input handling, and bounds for memory, frames, tracks and work. | Clear clips from independent encoders, timestamp and seek/reset tests, PCM/video continuity and out-of-bounds/malformed fixtures. |
| **C1 · H.264 and AAC-LC** | AVC Constrained Baseline first, then Main/High with CABAC, B pictures, reorder and profile-specific tools. AAC-LC mono/stereo first, including bitstream config, spectral decode and overlap. | ITU AVC vectors, ISO audio compliance and paired AMD Windows scalar/AVX2 measurements. Prove declared profiles before advertising them. [AVC vectors][avc] · [Audio conformance][aac] |
| **C2 · VP9 and Opus, VP8 video** | VP9 Profile 0 then Profile 2 at 10-bit with reference frames, tiles and filters. Opus SILK/CELT/hybrid, with loss/concealment behavior for calls. Complete VP8 inter-frame decode separately from existing WebP still-image coverage. | WebM and MSE vectors, timestamp and seek checks, reference plane/PCM comparison, AMD Windows AVX2 then Spark NEON and guest runs. [VP9][vp9] · [Opus][opus] |
| **C3 · AV1 and HEVC** | AV1 Main 8/10-bit: OBU, tile/entropy and reference handling, reconstruction, CDEF/restoration, super-resolution and film grain. HEVC Main/Main10: partition, CABAC, prediction, DPB, transforms, deblock and SAO. | AV1/HEVC conformance, differential video output, 10-bit format/stride and HDR metadata, 1080p and eligible 4K results. [AV1 vectors][av1-vectors] · [HEVC vectors][hevc] |
| **C4 · encode and later formats** | Add native real-time Opus/VP8/H.264 encoding for meetings, then offline AV1 encoding at measured quality. Track AV2 separately from the first release. Evaluate E-AC-3/xHE-AAC where negotiated delivery warrants the implementation. Preserve the existing GIF/JPEG XL work and share the same surface leases and compute backend for image offload. | Independently decode produced media. Compare streaming/meeting bitrate-quality and capture-to-present delay. Qualify G.711 for WebRTC interoperability and VP9/AV1 layers only where negotiated. Preserve separate confidence for JPEG XL partial, hybrid and full GPU routes. [WebRTC video][rtc-video] · [WebRTC audio][rtc-audio] · [AV2][av2] · [Image plan][previous-assets] |
| **C5 · mezzanine ingest and export** | Add ProRes and DNxHR as separate editing/interchange profiles. Reuse the existing ISO BMFF demux for supported QuickTime/MOV tracks and add MXF intake only where a target workflow needs it. Start with decode/import and accurate random frame access. Use a supported provider for the initial interoperability route. Consider Pure Simple native implementations and export profiles after spec access, applicable distribution review, and conformance evidence. | Check profile, bit depth, chroma, supported alpha, color/HDR metadata, frame timestamps, frame-accurate seek, timeline FPS, scratch memory and required storage throughput. Cross-check decoded and exported material with independent workflow tools. Create AV1, HEVC, VP9 or AVC browser renditions from the master through the existing encode/mux pipeline. [Apple profiles][prores-apple] · [Avid profiles][dnxhr-avid] |

Use scalar output as the oracle where the standard defines exact integer pixels, and codec-appropriate comparisons for PCM, optional effects and precision. Test CPU feature/dispatcher evidence and scalar parity for AVX2 and NEON. Benchmark p50/p95 decode and display time, throughput, CPU and memory, queue pressure, GPU copies and power where measurable. Choose CPU/SIMD for small or host-bound operations and GPU for measured resident pipelines. A GPGPU codec receipt identifies which stages executed on device, transfer bytes and whether the final surface stayed resident. Fixed-function decode uses its own typed provider and receipt with exact codec/profile/bit depth/format capabilities. Update release-policy entries per profile, operation and path only after conformance, performance and applicable distribution approval. [Format policy][media-policy] · [Vulkan Video][vk-video]

## 6. Efficient Simple Browser streaming and playback qualification

**Streaming is a release gate for Simple Browser.** Qualify adaptive VOD and live playback in its normal window, with audio, real segment fetching and a bounded playback pipeline. The first live formats are standard HLS and DASH on a controlled origin. Add low-latency HLS only after ordinary live playback is stable. Use WebRTC for calls and interactive streaming where negotiated. Use MSE for web players and YouTube. An origin or player supplies the manifest and bitrate selection for third-party MSE pages. Implement a shared adaptive selector for the bundled player and any native manifest playback. [MSE][mse] · [HLS][hls] · [Low-Latency HLS][llhls] · [YouTube adaptive playback][youtube]

Implement the normal `HTMLMediaElement` browser path and MSE for WebM and fragmented MP4, including append, eviction, timestamp discontinuities, buffering/ABR support, seek, captions and fullscreen. Keep offered MIME, codec and performance capabilities tied to actual profiles and providers. Use pinned clear assets for deterministic regression and ordinary public videos for the live gate. [MSE][mse] · [YouTube adaptive playback][youtube]

Expose `MediaCapabilities.decodingInfo` from exact format/profile, resolution, frame rate, and qualified decode paths. Use each provider’s supported hardware decode for efficiency when device-resident output and measured behavior qualify it. Keep Pure Simple SIMD as the software path and select a lower sustainable rendition when decode time or network capacity is insufficient. Use compact NV12/P010 surfaces where supported, bounded incoming and decoded-frame queues, and batch delivery to the compositor. Keep color conversion on the device when surface import works. Measure staging copies explicitly and avoid repeated host readback and RGBA conversion on the playback path. Pace from the audio clock and keep frame latency independent of download buffer depth. [Media Capabilities][media-capabilities] · [DMA-BUF][dmabuf]

| Streaming release gate | Required evidence |
| --- | --- |
| **S1 · adaptive VOD** | Run local HLS/DASH and ordinary YouTube with real play/seek/pause controls, audio, caption and fullscreen. Force bandwidth to move between supported rungs and confirm the selected codec, rendition, switch time, dropped frames and buffered memory. Cover AVC/AAC-LC and VP9/Opus first, then AV1 and HEVC into applicable profiles. |
| **S2 · live HLS/DASH** | On a controlled origin, play continuously for 30 minutes through manifest refresh, rolling-window eviction, discontinuity, network interruption and recovery. Record startup p95, distance from live edge, rebuffer seconds, A/V skew, rendition transitions and actual decode path. Measure low-latency HLS separately when enabled. |
| **S3 · sustained efficiency** | Compare hardware and Pure Simple SIMD on matched clips and display modes. Record media bytes per played minute, CPU ns/frame, power where available, RSS/VRAM, copy/readback bytes, stalls, frame drops, and first-frame and seek latency. Require stable bounded buffers throughout the soak and preserve the existing A/V and frame-drop targets below. |

| Lane | Required end-to-end run |
| --- | --- |
| **AMD Windows** | Run native scalar and AVX2 codec conformance and throughput. Run the common-GPGPU hardware pilot on AMD D3D12 and Vulkan where supported. Use Edge, a real monitor and authorized PlayReady fixtures as the control; run Simple Browser protected tests only after provider admission. Log actual device, driver, codec, frames, output mode and protection. |
| **Ubuntu 26.04 Linux on Spark** | Run the Pure Simple adapter against the supported stock kernel/vendor stack. Launch the installed Simple Browser in its real window. Test local MP4/WebM and ordinary public YouTube, audio, resize and recovery, then measure native software versus supported hardware codec paths. Run native ARM64 Chrome as a control on the same host. [Chrome on Spark][spark-chrome] DGX OS gets a separate row. Netflix/Disney+/Prime Video qualify per service in native Simple Browser on Spark after authorized client admission. |
| **SimpleOS ARM64 on Spark** | Cold boot QEMU, install/launch the real browser as a ring-3 guest app, exercise VFS, normal keyboard/mouse, guest network/HTTPS and audio output. Play local MP4/WebM, complete the earlier Google search journey, then play a public YouTube video, seek, pause/resume and use fullscreen/captions. Measure the software baseline before qualifying guest Venus or host offload with separate proof. |
| **Physical SimpleOS** | Repeat the same packaged browser journey on the selected display board, with real monitor and sound, first on the framebuffer path and then the native display driver. Include disconnect, resize/mode-change and long-playback recovery. A physical protected route has a separate authorized qualification gate. |
| **Apple Metal and meetings** | Qualify the shared compute pilot and one retained surface on physical Apple Silicon. For Simple meetings, qualify a two-way WebRTC call with reference browsers on native Spark, camera/mic and screen capture, TURN/reconnect, then an eight-person SFU. Bring the meeting client to the SimpleOS guest after capture and audio milestones. |

Initial proposed targets: **720p30** on the ARM64 SimpleOS guest, then **1080p30** after 720p is reliable; **1080p60** local playback on the native Linux and AMD Windows lanes. Run 10 minutes after warm-up with **under 0.1% dropped frames**, **p95 absolute A/V skew at most 40 ms**, and zero audio underruns on deterministic local fixtures. Add a 30-minute soak, seek/release/reconnect and display-mode tests. Record first-frame time, p95 seek, p95 frame intervals, rebuffer time, RSS/VRAM, actual resolution/codec, guest CPU and QEMU host CPU, transfers, and decode/present receipts. Controlled network impairment uses the local test origin. For public YouTube record observed network conditions, adaptive rendition and errors separately. Advance 4K, HDR, fixed-function guest decoding and hardware-secure output as separately proven profiles.

## 7. Delivery and closure

| Workstream | Dependency and closeout |
| --- | --- |
| **Spec and bindings** | G0–G1. Reviewed spec amendment, shared ownership contract, audited import edges, legacy package/ABI compatibility and fault tests. |
| **GPU migration** | G2–G4. Strict native pilot on every required GPU. Gate each migrated consumer by the direct/native control and same-backend equivalence before flipping its default. |
| **Drivers** | Parallel after the shared surface contract. Deliver and verify the virtual SimpleOS route, real SimpleOS controller/monitor, and pure Linux userspace adapter on Ubuntu 26.04. Track a kernel-driver pilot independently where justified. |
| **Codecs** | C0–C5. Close each format/profile/backend on differential results, malformed input and performance evidence. Release playback decoders before declaring meeting or offline encoding ready. |
| **Playback** | Close Linux local and native Browser, SimpleOS guest/browser and physical SimpleOS separately with real launches. Apply S1–S3 by platform and codec capability. Record commercial playback only for approved, observed service/device/quality combinations. |

Record requirement → spec → implementation owner → SSpec → run receipt in existing tracking. Attach source revision, compiler/runtime stage, provider and adapter identity, driver version, fixture and environment, measurements and traceable outcomes. Keep unresolved or unmeasured work open. Change defaults and retire direct APIs only when the affected callers and release packages have a measured equivalent route.

[simple-pin]: https://github.com/ormastes/simple/commit/b1769f08e31bcfe1a921ab21577e9bc71747961b
[os-pin]: https://github.com/ormastes/simple-os/commit/f47fa6a63c6477c2382e1d41aab08abc76e1b679
[previous-media]: https://chatgpt.com/library?file_id=libfile_fde3_f-6e6db16c48d48191bbb43d10112343f4_d42b59d4f8f08191864ae013c9e4242e&account_id=personal
[previous-os]: https://chatgpt.com/library?file_id=libfile_fde3_f-8db431c6821c8191ba25beb074602d3e_d42b59d4f8f08191864ae013c9e4242e&account_id=personal
[previous-assets]: https://chatgpt.com/library?file_id=libfile_fde3_f-d053ef18bb9c81918f0b91c71221305a_d42b59d4f8f08191864ae013c9e4242e&account_id=personal
[previous-pure]: https://chatgpt.com/library?file_id=libfile_fde3_f-c6a57c72bad081919ad97c7fcbae7d88_d42b59d4f8f08191864ae013c9e4242e&account_id=personal
[os-gpu]: https://github.com/ormastes/simple-os/tree/f47fa6a63c6477c2382e1d41aab08abc76e1b679/drivers/gpu
[os-virtio]: https://github.com/ormastes/simple-os/tree/f47fa6a63c6477c2382e1d41aab08abc76e1b679/drivers/virtio
[os-player]: https://github.com/ormastes/simple-os/blob/f47fa6a63c6477c2382e1d41aab08abc76e1b679/apps/video_player/video_player.spl
[vk-sync]: https://docs.vulkan.org/spec/latest/chapters/synchronization.html
[cuda-guide]: https://docs.nvidia.com/cuda/cuda-programming-guide/02-basics/asynchronous-execution.html
[metal-doc]: https://developer.apple.com/documentation/metal/mtlcomputecommandencoder/
[d3d-barriers]: https://learn.microsoft.com/en-us/windows/win32/direct3d12/using-resource-barriers-to-synchronize-resource-states-in-direct3d-12
[d3d-video]: https://learn.microsoft.com/en-us/windows/win32/medfound/direct3d-12-video-overview
[qemu-arm]: https://www.qemu.org/docs/master/system/target-arm.html
[qemu-gpu]: https://www.qemu.org/docs/master/system/devices/virtio/virtio-gpu.html
[ubuntu-spark]: https://ubuntu.com/docs/nvidia-workstation/how-to/dgx-spark/
[ubuntu-release]: https://documentation.ubuntu.com/release-notes/26.04/
[kms]: https://docs.kernel.org/7.2/gpu/drm-kms.html
[dmabuf]: https://docs.kernel.org/driver-api/dma-buf.html
[vkms]: https://docs.kernel.org/gpu/vkms.html
[kbuild]: https://docs.kernel.org/kbuild/modules.html
[secure-boot]: https://documentation.ubuntu.com/security/security-features/platform-protections/secure-boot/
[pmp]: https://learn.microsoft.com/en-us/windows/win32/medfound/protected-media-path
[pr-test]: https://learn.microsoft.com/en-us/playready/advanced/testcontent/playready-test-content
[widevine]: https://developers.google.com/widevine/drm/overview
[hdcp]: https://www.digital-cp.com/compliance
[avc]: https://www.itu.int/rec/T-REC-H.264.1/en
[aac]: https://www.iso.org/standard/86376.html
[vp9]: https://www.webmproject.org/vp9/
[opus]: https://www.rfc-editor.org/rfc/rfc6716
[rtc-video]: https://www.rfc-editor.org/rfc/rfc7742
[rtc-audio]: https://www.rfc-editor.org/rfc/rfc7874
[av1-vectors]: https://aomedia.org/av1-video-decoder-verification-tool/
[hevc]: https://www.itu.int/rec/T-REC-H.265.1
[av2]: https://av2.aomedia.org/
[vk-video]: https://www.khronos.org/news/archives/khronos-announces-vulkan-video-encode-av1-encode-quantization-map-extensions
[mse]: https://www.w3.org/TR/media-source-2/
[youtube]: https://developers.google.com/media/pdf/Youtube-HTML5-VP9-Case-Study.pdf
[context]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/nogc_sync_mut/gpu/context.spl#L70
[gpumem]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/nogc_sync_mut/gpu/memory.spl#L66
[ops]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/nogc_async_mut/compute/compute_ops.spl#L55
[queue]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/nogc_sync_mut/gpu/queue.spl#L1
[target]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/nogc_async_mut/compute/exec_target.spl#L29
[reduce]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/nogc_async_mut/compute/backend_dispatch.spl#L593
[e2]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/gc_async_mut/gpu/engine2d/compute_dispatch.spl#L100
[abi]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/runtime/simple_gpu_provider_abi_v1.h#L40
[provider]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/nogc_sync_mut/gpu/provider.spl#L201
[session]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/nogc_sync_mut/gpu/native_session_owner_v1.spl#L125
[descriptor]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/gc_async_mut/processing/provider_descriptor.spl#L67
[surface]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/common/gpu/render_surface_contract.spl
[browser-vk]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/09_report/browser/simple_browser_phase_three_backlog_and_vulkan_status.md#L75
[gb10]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/08_tracking/evidence/carbon_w1_gpu_rt_2026-12-19.md#L43
[provider-proof]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/09_report/gpu_provider_intensive_tests_2026-08-26.md#L94
[metal-proof]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/09_report/mac_gpu_backend_evidence_2026-07-11.md#L23
[d3d11]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/gc_async_mut/gpu/directx/dx_compute.spl#L4
[processing]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/gc_async_mut/processing/backend_pipeline.spl#L45
[d3d12-proof]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/08_tracking/evidence/goal_win_w2_d3d12_297_500_2026-12-19.md#L69
[guest]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/os/apps/simple_browser/main.spl
[os-ledger]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/08_tracking/os/production_status.sdn#L123
[media]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/src/lib/nogc_async_mut/media/mod.spl
[media-policy]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/config/media/format_policy.sdn#L48
[async-review]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/09_report/gpu_async_device_port_v2_astra_review_2026-09-09.md
[emit-spec]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/06_spec/02_integration/lib/gpu/gpu_kernel_emission_spec.md
[robust]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/07_guide/language/robust_semantic_absence.md
[robust-layers]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/05_design/language/robust_types/robust_types_layer_contracts_2026-11-12.md
[host-access]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/04_architecture/runtime/rt_api/host_access_sosix_hal.md
[variation]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/05_design/compiler/simd_gpu_sosix_variation_final_2026-10-10.md#L34
[kernel-plan]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/03_plan/language/gpu_fpga/sycl_parity_unified_kernel_plan_2026-06-13.md#L11
[gpu-perf]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/doc/05_design/compiler/frontend/gpu_frontend_and_portable_simd_plan_2026-12-07.md#L124
[reduce-spec]: https://github.com/ormastes/simple/blob/b1769f08e31bcfe1a921ab21577e9bc71747961b/test/03_system/lib/gpu/vulkan_cuda_reduce_offload_spec.spl#L22
[linux-uapi]: https://docs.kernel.org/gpu/drm-uapi.html#render-nodes
[pipewire]: https://pipewire.pages.freedesktop.org/pipewire/page_streams.html
[spark-chrome]: https://forums.developer.nvidia.com/t/now-available-google-chrome-as-browser-option/380528
[av1-features]: https://aomedia.org/av1-features/
[web-codecs]: https://developer.mozilla.org/en-US/docs/Web/Media/Guides/Formats/Video_codecs
[prores-apple]: https://support.apple.com/en-us/102207
[dnxhr-avid]: https://kb.avid.com/pkb/articles/en_US/Knowledge/Avid-DNx-naming-scheme-and-data-rates
[bitrate-study]: https://netflixtechblog.com/a-large-scale-comparison-of-x264-x265-and-libvpx-a-sneak-peek-2e81e88f8b0f
[hls]: https://developer.apple.com/documentation/HTTP-Live-Streaming
[llhls]: https://developer.apple.com/documentation/HTTP-Live-Streaming/enabling-low-latency-http-live-streaming-hls
[media-capabilities]: https://www.w3.org/TR/media-capabilities/
