# YouTube Rendering & Adaptive Streaming — Simple Browser Carbon Plan

## 1. Goal & Scope
Enable Simple Browser to render YouTube-class video pages and stream adaptive video/audio with bounded latency and memory use across four decoupled, testable subsystems:
1. **Adaptive Streaming (MPEG-DASH / HLS + Hybrid Throughput/BOLA ABR + Segment Scheduler)**
2. **Browser MSE (`MediaSource` / `SourceBuffer`) + `<video>`/`<audio>` DOM, A/V Sync & DrawIR Video Frame Presentation**
3. **Bounded Compressed Video/Audio Decode Pipeline (VP9 / AV1 OBU / Opus framing + fMP4/WebM demux -> Ring-Buffered Decode & YUV→ARGB)**
4. **Streaming Network Transport (HTTP `Range`/`206` Chunked Fetcher, HTTP/2 Multiplexed Media Streams, QUIC v1 Stream Mux + BBRv2 Pacing)**

All new code must respect:
- Pure Simple (`.spl` only, zero OS/FFI imports in `src/lib/common/**`).
- LIC-001 codec policy in `src/lib/common/media/core.spl` (royalty-free open specs VP9/AV1/Opus cleanly separated from `ProviderOnly` H.264/AAC).
- Frozen `src/app/browser/**` untouched; Chrome 161 8-page catalog preserved at `0.00%` mismatch.

---

## 2. Performance & Memory Budgets (Hard Limits)

| Budget Category | Desktop Limit | Strict Embedded Limit | Enforcement Mechanism |
|---|---|---|---|
| Total media heap | `<= 128 MiB` | `<= 16 MiB` | `ResourceBudget` pre-allocation checks |
| MSE `SourceBuffer` encoded ring | `<= 48 MiB` video, `<= 8 MiB` audio | `<= 6 MiB` video, `<= 2 MiB` audio | Automatic behind-playhead + far-ahead eviction |
| Decoded video frame ring | `<= 6` frames (`<= 22 MiB` @ 720p ARGB / `<= 18.6 MiB` @ 1080p YUV420P) | `<= 3` frames | Fixed-slot ring reuse, zero per-frame heap churn |
| Decoded audio PCM ring | `<= 4 MiB` (~20s @ 48 kHz stereo i16) | `<= 1 MiB` | Fixed ring with overrun/underrun counters |
| Segment fetch chunk window | `256 KiB`–`2 MiB` per HTTP `Range` request | `128 KiB`–`512 KiB` | Backpressure pause at `>= 30s` buffered, resume `< 15s` |
| ABR decision latency | `< 1 ms` per segment boundary | `< 1 ms` | O(R) dual-EWMA + BOLA utility over representation ladder |
| A/V presentation sync | `<= ±16 ms` (1 frame @ 60 Hz) | `<= ±33 ms` | Audio-master clock, drop late video frames > 32 ms behind |

---

## 3. Parallel Carbon Lanes & Strictly Disjoint File Ownership

| Lane | Owner / Model | Deliverables | Writable Scope (Strictly Disjoint) | Verification Spec |
|---|---|---|---|---|
| **YT-1** | `DASH HLS ABR Streaming Carbon` (`Gemini Carbon (High)`) | MPEG-DASH `.mpd` + HLS `.m3u8` parsers, dual-EWMA throughput estimator, BOLA buffer-occupancy ABR + rebuffer guard + hysteresis, bounded segment scheduler with backpressure & HTTP `Range` planner | `src/lib/common/media/streaming_manifest.spl`, `src/lib/common/media/streaming_abr.spl`, `src/lib/common/media/streaming_scheduler.spl` | `test/01_unit/lib/common/media/streaming_dash_hls_abr_spec.spl` |
| **YT-2** | `MSE Video DOM & YouTube Render Carbon` (`Gemini Carbon (High)`) | `MediaSource` / `SourceBuffer` / `TimeRanges` JS & session runtime, `HTMLMediaElement` (`<video>`/`<audio>`), bounded MSE eviction ring, A/V sync clock, DrawIR `<video>` frame/poster blit, YouTube watch-page DOM/CSS parity | `src/lib/gc_async_mut/web/browser_media_mse.spl`, `src/lib/gc_async_mut/web/browser_session.spl`, `src/lib/gc_async_mut/web/browser_session_runtime.spl`, `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_draw_ir.spl` | `test/02_integration/rendering/browser_youtube_mse_video_spec.spl` |
| **YT-3** | `Video Audio Codec Pipeline Carbon` (`Gemini Carbon (High)`) | Pure-Simple VP9 superframe/uncompressed-header + keyframe parser, AV1 OBU (`TD`/`SH`/`FH`/`TG`) parser, Opus TOC/packet framer, bounded `MediaDecodePipeline` connecting fMP4/WebM demux (`container.spl`) -> codec dispatch (LIC-001 compliant) -> bounded video/PCM rings + YUV420P→ARGB + A/V PTS drop/sync | `src/lib/common/video/vp9_obu_parse.spl`, `src/lib/common/audio/opus_packet.spl`, `src/lib/common/media/decode_pipeline.spl` | `test/01_unit/lib/common/media/media_codec_decode_pipeline_spec.spl` |
| **YT-4** | `HTTP2 Range & QUIC BBR Transport Carbon` (`Gemini Carbon (High)`) | HTTP `Range`/`206 Partial Content`/`Content-Range` bounded streaming fetcher, HTTP/2 multiplexed media range streams with flow-control window management, pure-Simple QUIC v1 (RFC 9000) packet/frame/stream-mux state machine + BBRv2 congestion control & pacing wired to `h3_*` | `src/lib/gc_async_mut/gpu/browser_engine/net/media_range_fetcher.spl`, `src/lib/gc_async_mut/gpu/browser_engine/net/browser_http_transport.spl`, `src/lib/gc_async_mut/gpu/browser_engine/net/h2_client.spl`, `src/lib/nogc_sync_mut/http/h3/quic_bbr.spl`, `src/lib/nogc_sync_mut/http/h3/quic_transport.spl` | `test/01_unit/lib/nogc_sync_mut/http/quic_bbr_transport_spec.spl`, `test/01_unit/browser_engine/browser_media_range_h2_transport_spec.spl` |

**Sidecar Lanes**: N/A (all 4 lanes run directly on `Gemini Carbon (High)`).
**Integration / Merge Owner & Final Reviewer**: Coordinator agent.

---

## 4. Integration & Acceptance Criteria
1. All 5 new executable specs pass (`bin/simple test`) with real assertions (zero stubs/placeholders).
2. Existing Chrome 161 8-page catalog pixel diff remains **`0.00%`** across all 8 pages.
3. Existing browser animation, Wave 5, and Chrome differential specs show zero regressions.
4. All push gates pass (`push-lib-common-no-os-import`, `push-primitive-api-added`, `push-nil-outside-unsafe-added`, `push-text-len-unit-mix`, `push-frozen-migrated-sources`, `direct-env-runtime-guard.shs --working/--staged`).
5. Landed cleanly on `main` via reviewed PR.
