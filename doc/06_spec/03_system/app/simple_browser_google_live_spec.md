# Simple Browser Live Google E2E Verdict Specification

- **Source spec:** `test/03_system/app/simple_browser_google_live_spec.spl`
- **Status:** Executable SPipe manual (`0` stubs)

## Covered Scenarios
1. **Strict Verdict Isolation:** Verifies controlled HTTPS runs and QMP-only runs remain `PARTIAL` (never upgraded to `PASS-SEARCH`), regional consent stays `PARTIAL-CONSENT`, and bot/rate-limit blocks report `BLOCKED-EXTERNAL`.
2. **Honest `thor` Gate & `PASS-SEARCH` Requirements:** Confirms missing physical x86 display / P3 userland prerequisites produce `NOT-RUN`, while `PASS-SEARCH` is emitted only when live Google, physical input, two completed searches, reboot bookmark persistence, and cleanup deletion all succeed.
