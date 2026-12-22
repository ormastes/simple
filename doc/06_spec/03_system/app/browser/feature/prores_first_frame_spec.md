# ProRes first-frame browser surface

The executable document navigation scenarios exercise same-origin loopback media requests, frame decode and software raster output.

- Paints the decoded media surface inside the video box.
- Enforces the document media directive before fetching.
- Rejects malformed media without retaining a decoded surface.
- Preserves a painted poster when frame decoding fails.
- Declines a loopback media source on another port.

- Read the first QuickTime sample and paint its neutral limited-range pixels.

The paint fixture is a 128 × 96 progressive 10-bit 4:2:2 frame with limited-range BT.709 colour. At the sampled coordinate the expected framebuffer pixel is opaque grey (ARGB FF5D5D5D). The failed-decode scenario expects the authored red poster pixel (ARGB FFFA0A19). Each scenario supplies a response to the session API.

[Executable specification](../../../../../../test/03_system/app/browser/feature/prores_first_frame_spec.spl)
