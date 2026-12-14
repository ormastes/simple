# Interpreter byte-to-text adapter checked API mismatch

Status: closed (P1) — verified 2026-12-14 on simple-bootstrap-1.0.0-rc.74-linux-aarch64
Earlier status: wait-verify — production correction independently landed and ARM64 interpreter specs (`interpreter_binop_bitwise_spec.spl` 11/11, `bytes_to_text_checked_spec.spl` 5/5) PASS; canonical Stage-2/3/4 bootstrap verification pending. No native bootstrap admission claimed.

Frozen554c4e50 MSVC compilation reported SPL-PAT-001 at interpreter_run_abi.spl:185: Some expects Option but deprecated bytes_to_text returns text (artifact15446670356 stage2-native-build.log; compiled1707/reused0/failed1 before link). The documented checked external_text API returns Result<Text, CodecError>. Release commit4a68535eee8e3a6442192db9d30d399d58898a47 independently corrected the import/call and Ok/Err patterns while preserving compact grammar and Nil on decode error.

The once-fetched release12c4576dea8a47c3d1675e5d2bc4f9764d57f4ad already includes that production fix and a malformed UTF8 regression. This successor preserves its production bytes exactly and adds only three distinct cases in the existing backend spec: empty byte array, truncated UTF8 scalar, and noninteger array element. Existing valid multibyte, malformed and range controls remain. All executable regression cases and current-source bootstrap verification are UNRUN in this repair lane. Broader deprecated API migration remains open.

Own tracking ID: interpreter_bytes_to_text_result_owner_mismatch_2026_12_01; session root-bootstrap-review/interpreter-bytes-abi-20261201. Use supported waiting-verification state, never mark verified fixed from source supersession. Original reviewed patch c1cac71379460ce43f2fa080ef6db8c6b0b530a1 is preserved; redundant compiler hunk is not republished. No seed ordinary tests, forced cache keys, or native dispatch is authorized by this note. External evidence and proposed bootstrap route reside at C:/dev/phase4-checker-evidence/interpreter-bytes-abi-20261201/.

## Wave 7 Lane 1 Verification Receipt (2026-12-14, rc-74)

- Status: `closed` (`P1`).
- Fix ancestor check: `4a68535eee` ("Use checked UTF-8 decoding in interpreter ABI") and `12c4576dea` are both ancestors of `da3618d33f3e1bd44482cfab9abe8398bf0c1505` (`rc-74` digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`).
- Post-`rc-74` check: `c517bdb793` only added Vulkan interpreter ABI (`_vk_interp_read_cstr`) to `src/compiler/70.backend/backend/interpreter_run_abi.spl`; no required fix for this bug landed post-`rc-74`.
- Source `@workaround` check: zero `@workaround` / `# WORKAROUND` markers for this bug remain in `src/`.
- Interpreter specs (`SIMPLE_BIN=$RC74_SIMPLE`, `--mode=interpreter`):
  - `reproducer=test/01_unit/compiler/backend/interpreter_binop_bitwise_spec.spl`: PASS (`11/11`, covering all 6 `rt_bytes_to_text` cases).
  - `prevention=test/01_unit/lib/common/encoding/bytes_to_text_checked_spec.spl`: PASS (`5/5`).
- Native `rc-74` LLVM `--entry-closure` probe (`probe_b2t_lib.spl` exercising `bytes_to_text_checked` valid UTF-8, malformed UTF-8 `InvalidUtf8`, empty, and truncated input): PASS (`build 51.81s` / peak RSS `635056 KiB` / `exit=0`, `run exit=0`). Note: full compiler-closure native probe importing `compiler.backend.interpreter_run_abi` hit an unrelated `HEAD` regression in `src/compiler/10.frontend/core/ast.spl:91` (`[hir-reexport-chase-unresolved]` for `_decl_pool_promote_i64`/`_decl_pool_promote_text` deleted by `e3f0d9df087`).
