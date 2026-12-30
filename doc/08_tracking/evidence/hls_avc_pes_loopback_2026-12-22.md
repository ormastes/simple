# Native HLS AVC acquisition on Linux AArch64

The test executed Simple release candidate `0ea6947a95ea745f881c97e7e8c3f533fdd5cf8e` against a loopback HTTP/1.1 origin. It called `acquire_hls_avc_pes` once with each bandwidth budget. This evidence covers network fetching and PES-to-AVC conversion through the normal media facade.

| Budget (bits/s) | Origin requests, in order | PES payloads | PTS (90 kHz) | NAL units | Length-prefixed bytes |
| ---: | --- | ---: | ---: | ---: | ---: |
| 10,528 | master.m3u8, low.m3u8, low.ts | 1 | 0 | 5 | 640 |
| 21,056 | master.m3u8, high.m3u8, high.ts | 1 | 0 | 5 | 644 |

The origin recorded six HTTP 200 responses and the native executable exited zero. Independent PyAV demux of the fixtures gave NAL byte lengths of 2, 21, 4, 581 and 12 for low, and 2, 21, 4, 581 and 16 for high. Both had zero PTS and DTS. The two budgets were supplied by the fixture. Network bandwidth estimation, browser paint and audio are separate acceptance criteria.

## Replay

Use the [Simple client](../../../test/fixtures/media/hls/native_acquire_avc/main.spl) and [fixture origin](../../../test/fixtures/media/hls/native_acquire_avc/origin.py) from the repository root. Build the entry with the admitted native compiler, entry closure, `src/lib`, and the real hosted TLS object and libraries. The release's [SPipe native build](../../../scripts/check/build-spipe-native.shs) demonstrates the `SIMPLE_LINK_OBJECTS` setup. The measured run compiled with stub fallback disabled. Its initial link reported missing TLS client symbols. It completed using the retained linker inputs plus `runtime_https_openssl_core.c` compiled with `SIMPLE_CORE_HAS_OPENSSL=1` and linked against libssl and libcrypto.

Run `python3 test/fixtures/media/hls/native_acquire_avc/origin.py /absolute/path/to/client`. The origin binds 127.0.0.1:47961 and checks the exact request sequence as well as the client's exit code. This native receipt is independent of the earlier parser-only SPipe checks. The older interpreter still lacks the bindings needed to run the threaded HTTP fixture.
