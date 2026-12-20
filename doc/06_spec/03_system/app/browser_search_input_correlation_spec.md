# Browser Search Input Correlation Specification

- **Source spec:** `test/03_system/app/browser_search_input_correlation_spec.spl`
- **Status:** Executable SPipe manual (`0` stubs)

## Covered Scenarios
1. **Controlled `S1`–`S7` Search Flow:** Executes `AtomicProfileStore` file creation/rename, window drag/resize, HTTPS navigation, two multiword searches (`"QEMU virtual machine"`, `"Vulkan graphics API"`), concurrent editor drag + typing during pending HTTP, wheel scroll + Back, and bookmark persistence across simulated reboot followed by clean deletion.
2. **Stale & Mismatched Rejection:** Confirms the checker explicitly rejects both stale first responses and mismatched-query responses rather than false-passing on a repainted search box.
