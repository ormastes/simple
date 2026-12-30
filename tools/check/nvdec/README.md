# Linux NVDEC capability probe

Run from the repository root on a CUDA host. Set CUDA_HOME to the installed
toolkit and NV_CODEC_HEADERS to a checkout of FFmpeg/nv-codec-headers at
`f2053071ea93137255b6dcf42e9b4c9e0965a44e`.

```sh
cc -std=gnu11 -Wall -Wextra -Werror -I"$CUDA_HOME/include" \
  -I"$NV_CODEC_HEADERS/include/ffnvcodec" tools/check/nvdec/query.c \
  -ldl -o /tmp/simple-nvdec-query
/tmp/simple-nvdec-query
```

The standalone process queries device ordinal zero. Exit zero means all
capability queries and context cleanup succeeded. An unavailable driver
library or required symbol exits with code 2. A CUDA operation or query error
exits with code 1. A successful query can report an unsupported tuple.

Each row describes a codec, chroma format and bit depth. The two reported
maximum dimensions are individual limits. Joint resolution, profile, level,
frame processing and presentation require additional qualification. The pinned
header exposes no ProRes or DNxHR codec ID. These formats receive no NVDEC
query. The probe does not change application dispatch.

## AVC frame readback control

Run from the repository root with PyAV 19.1.0, libx264 and a CUDA-enabled FFmpeg build:

    python3 tools/check/nvdec/decode_avc.py test/fixtures/media/hls/low.ts 128 96

On 22 December 2026 the NVIDIA GB10 with driver 580.173.02 decoded the resized, re-encoded control through FFmpeg CUDA hardware acceleration with software fallback disabled. The software decoder and hardware readback agreed on all 18,432 visible YUV420 bytes; their SHA-256 was `b54deffb33bf5f542b4419b362783cf23c866b59fee8cae4aaab8b843e5c6554`. The supplied 32-pixel-high transport streams were below the observed NVDEC minimum height of 64. An earlier replay returned CUDA_ERROR_OUT_OF_MEMORY during context creation. The 256×144 control has no successful receipt.

This measures standalone platform decoding and host readback. Simple provider integration, playback, performance and device-resident presentation require separate tests.
