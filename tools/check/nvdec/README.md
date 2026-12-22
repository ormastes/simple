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
