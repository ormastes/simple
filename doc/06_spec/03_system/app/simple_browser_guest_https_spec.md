# Simple Browser Guest HTTPS & Manifest Specification

- **Source spec:** `test/03_system/app/simple_browser_guest_https_spec.spl`
- **Status:** Executable SPipe manual (`0` stubs)

## Covered Scenarios
1. **Fail-Closed Peer Verification (`NET-01`):** Rejects empty trust stores, missing system clock (`now_unix < 0`), and mismatched hostnames without an insecure bypass option.
2. **Offline Retry, Connection Reuse & Bounds:** Proves explicit `network-offline` failure and recovery, keep-alive connection reuse, request cancellation, and bounded response buffer rejection.
3. **Unified User Process Manifest (`APP-01`):** Validates `/sys/apps/simple_browser` mapped to `/usr/bin/simple-browser` for `user-elf64` binaries while rejecting direct-kernel substitutes.
