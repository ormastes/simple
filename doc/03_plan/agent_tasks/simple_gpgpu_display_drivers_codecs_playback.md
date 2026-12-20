# Implementation ownership

See the [detail design](../../05_design/simple_gpgpu_display_drivers_codecs_playback.md) for integration boundaries and acceptance evidence.

| Lane | Owner | Writable scope and handoff |
| --- | --- | --- |
| Architecture and detail design | Astra | Detail design and this plan. Reviewed by the integration owner. |
| C0 media | Media agent | Common media container and matching executable specs. Expose bounded packets for later demux work. |
| Clear display | Display agent | Pure Simple base EDID driver parser and matching executable specs. Hand off validated mode descriptors. |
| Compute target vocabulary | Compute agent | D3D12 target identity and fail-closed selection coverage. Native dispatch requires provider admission. |
| GPU providers, codec profiles, browser and protected providers | Integration owner | Subsequent provider and application slices after the associated interface and fixture gates. |

The coordinating agent is the integration owner, merge owner and final reviewer. Combine only reviewed files from these lanes in the release PR. Hardware qualification remains open for lanes without an admitted runtime and target device.
