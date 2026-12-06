# SDL native presentation array owner — manual acceptance companion

Source policy executable: `test/01_unit/compiler/backend/sdl2_native_array_owner_source_spec.spl`.
Native fixture: `test/fixtures/rendering/sdl2_native_array_present/main.spl`.
Live C controls: `sh scripts/check/check-bootstrap-owner-fixtures.shs --sdl-core` (Linux, actual SDL dummy driver).

| Contract | Actual control |
|---|---|
| Explicit native-owner selection | GNU and MSVC compilation of the SDL object conditionally select the native array view based on the actual runtime source inventory |
| Legacy C / raw provider compatibility | Existing fixture compares raw and legacy surface pixels |
| Native registered generic / packed integer array | Live fixture compares SDL surface pixels with independent raw view, including translucent colors on equivalent frame histories |
| Rejection | Inadequate pixel count, null, overflow, noninteger slot, freed/unregistered array, nonarray and stale window all reject; rejected mixed array does not update the surface |
| Native Simple wrapper | Dedicated program verifies actual checked init, create, valid submission, invalid shape, destroy, stale rejection, quit |

The array view is borrowed synchronously; do not retain it or mutate/free its backing
array during the call. SDL dummy validates software-surface submission, not desktop
compositor presentation. Source-policy SSpec awaits integrated admitted runner;
historical producer and exact-source C controls are distinct evidence.
