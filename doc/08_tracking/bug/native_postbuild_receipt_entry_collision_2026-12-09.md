# Native postbuild binary receipt conflicts between distinct entrypoints

**Status:** open; actual local execution and immutable receipt conflict observed. C6/A2 producer ownership. Source `b2242575ebec354ec7c926cd40889b50b2e076ac`, admitted attempt-six compiler SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`.

Two sequential `native-build --source src/app --source src/lib --entry ... --entry-closure --runtime-bundle core-c-bootstrap --threads 2` invocations used the same frozen source and cache but distinct entries and output paths:

| Entry | Actual binary SHA-256 | Build/run |
|---|---|---|
| `test/fixtures/pkg/lock_codec_native/main.spl` | `30dcc22ecaa189e7ad96f08eb30ff5af2c234b397191213d2270b5cee3931d2b` | 0/0 |
| `test/fixtures/pkg/lock_facade_native/main.spl` | `edeb1401e143806cb09313e2713b2ea72d6db9b1e9d355eca1430afa4c588e3a` | 0/0 |

The facade log SHA-256 `4ca79a4a046084294e5b23bbf54c70da508777abd16f2509e70a0f065963ea70` records artifact publication followed by `warning: postbuild: .../postbuild/9b7c6558e576546f8370dcd2f000adbf56581e7ccb973b24ba70587c43abc962/binary.sdn is settled with different bytes`. The actual pre-existing receipt SHA-256 was `3e94a9344f8174d38f319a81be272e56d90b0420244d3db4dd6e63caa84134a6`, with `schema: simple.postbuild/1`, `kind: binary`, `state: ready`, generation above and digest exactly the pure executable. It remains untouched.

Distinct actual artifacts must not claim the same immutable output identity. Investigate whether the generation key omits entrypoint, output role or effective linkage. This evidence does not by itself identify the responsible key field. Correct the owner and add a regression that admits two distinct entries at one source revision without overwriting either receipt; equal-input replay must remain exact. No release artifact or durable postbuild PASS is claimed.
