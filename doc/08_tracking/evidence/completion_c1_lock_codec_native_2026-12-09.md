# C1 active package lock codec and facade native evidence

The active install path owns `package.lock.sdn` in `app.pkg.lock`, not the historical `app.spm.lockfile` reader. The codec extraction preserves existing public types and functions through explicit re-exports; atomic file writes and journal admission remain in the original facade. Direct codec consumers can use `app.pkg.lock_codec` without dragging in filesystem owners. The existing SSpec `test/01_unit/app/pkg/lock_replay_spec.spl` remains on the compatibility import path.

## Actual native diagnostics

Both runs used the admitted attempt-six Stage 2 compiler SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464` with `native-build --source src/app --source src/lib --entry-closure --runtime-bundle core-c-bootstrap --threads 2`, and then executed the published binary. This is a diagnostic producer, not the qualified installed SDK.

| Scope | Source pin and entry | Results and SHA-256 |
|---|---|---|
| Canonical pure codec, including exact emitted version 2, Git URL/commit/version, path/version/input binding, canonical roundtrip, invalid schema and duplicate rejection | `f400c3e846df11d69566f8e1fa2e56211f363b77`; `test/fixtures/pkg/lock_codec_native/main.spl` | Build 0, run 0; binary `492aa1d2cd87aa73514f3b693747e8d1eaa25244d8c4a57acd56c5d9f910dc38`; build log `8706aecc7561af5c291751676e2646456f5158ee62ac1292892039c1047004e4`; run log `59a7b3400ea0970a868bc4b1a17622892d2581508bddd3472d7b532cade74caf`. |
| Existing facade import/type identity with direct codec function and read/write roundtrip through original atomic writer | `fb9470b788df42de63cf29fbdf6b069ad18273a0`; `test/fixtures/pkg/lock_facade_native/main.spl` run only in isolated harness directory | Build 0, run 0; binary `971dd4b7a9e42fafaeee32f8a5406166e207514fe56088941fae03ec063e2e51`; build log `fdbcb7f97b3ebef6c4e8e96a652ef9e69172907853771e1d27ae1b2f98caf6cc`; run log `1bcb038330f6701b7e8e38da0f84e29a1a8dd6549889bac56a711cf01babfe70`. One 197-byte fixture lock written in scratch. |

| Corrected facade with exclusive scratch allocation and cleanup; synthetic caller lock preserved | `89655440f298f25485932565854304885ffc9251`; same facade fixture | Build 0, run 0, isolation 0; binary `a024bc878e6808a34fe26975f6caa2fcaf4aa4c1be4412614aa427e478e33b61`; build log `2290b897541ffcce0c9ce25678c1586d730c89fe86b15009097dcafbfdb0c4b2`; run log `9c9cd1689a02a8d0876b1a8e23089547f16e70ee1a3d2d2d2a604cc2cfdecdab`. |

The facade receipt covers a post-write read through the atomic writer, not concurrent atomicity or interruption recovery. Astra found the first fixture relied on its external scratch directory. The corrected fixture exclusively allocates its own directory, returns parse failures through cleanup, and removes only its own file and empty directory. The corrected facade run executed successfully, and the outer scratch directory retained exactly one file: the synthetic caller lock, SHA-256 `3bbef7d5583c72575ade8aa02dbbf47222e490c1b5ac86b570c24ff78a2fbfd8` before and after. Codec/facade and both fixture bytes are identical in the rebased tree `6c4e710da8e` (release base `c2ddc1fcd77a58614b9a1b267fbfef42b9a3e176`). No real project lock was touched.

Cold/cache/offline package installation, artifact verification, unavailable target, interrupted generation recovery and all platform routes remain open. No installed-toolchain or whole C1 qualification is claimed.
