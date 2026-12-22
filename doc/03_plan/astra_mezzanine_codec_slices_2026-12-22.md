# ProRes, DNxHR and adaptive VOD implementation slices

This plan implements parts of the [media delivery plan](gpgpu_display_drivers_codecs_and_playback_2026-12-20.md) on release/1.0.0. The starting ProRes implementation reads entropy symbols and predicts slice-plane DC coefficients. Each row below has a separate acceptance decision.

| Owner | Deliverable | Evidence required for the slice |
| --- | --- | --- |
| ProRes entropy | Decode AC runs, levels and signs from the bit position returned by DC prediction. Preserve block and scan position. | Compare an independently encoded slice. Exercise cross-block ordering, adaptive tables, the final legal position, truncated signs, invalid runs and padding. |
| DNxHR intake | Accept bounded progressive 8-bit SQ coding units and expose row intervals. Check CID, dimensions, depth, size and offset table before exposing views. | Compare encoder output and non-aligned geometry. Reject inconsistent row counts, nonzero initial offsets, non-increasing starts and intervals outside the payload. Identify trailing bytes according to the format. |
| Reconstruction and acceleration | Establish a scalar ProRes inverse-quantization and 8×8 transform reference. Bind optimized implementations through the existing compute contracts when that reference is available. | Compare output pixels against independent decode at the declared precision. For SIMD and GPU qualification, exercise odd strides and tails and record the executed ISA or native submission, device identity, transfer counts and fallback outcome. Fixed-function decode requires its own device/profile receipt. |
| Bundled player | Connect bounded HLS playlist intake, rendition choice and segment selection to the player. Progress to controlled-origin segment fetching, decode and presentation. | Exercise an actual player entry point with input playlists and bandwidth changes. Close S1 after observing audio, video, controls, fetching and rendition switches in the browser across the required HLS, DASH and public YouTube runs. |

Use separate worktrees and PRs per slice. Each owner supplies the exact commit, executed SPipe results and remaining coverage to an independent Astra reviewer. Resolve blocking findings and review the resulting head before merging. Full-frame decode, encoding, hardware acceleration and end-to-end playback each require their own evidence.
