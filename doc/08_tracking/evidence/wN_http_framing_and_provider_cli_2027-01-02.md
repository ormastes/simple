# Wave N HTTP Response Framing & Provider CLI Bug Closures (2027-01-02)

- **Lane:** `rel100-wN-http-framing-and-provider-cli`
- **Host / Environment:** `linux_x86_64`
- **Base:** `origin/release/1.0.0` (`d8b637543d`)
- **Admitted Stage-2 LLVM binary (`S2_WM2`):**
  - `source_sha=f93d6ac92b2434a926ab648890eca4039f73b76e`
  - `candidate_sha256=e4579aced2c94bd78b0129a45d5aa2fc8297fd2c553fde1c38a66a456f6d5a07`
  - `admission_identity=540d7ab885e13091d8323502b3de17858ed1917cef90c866c8f03c7e9fdaa90f`
- **Rust seed (unit interpreter):** `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`

## 1. `[P2]` `http_response_framing_async_spec_imports_missing_function_2027-01-02` — `open -> closed` (`allowed_common_global`)

- **Root Cause:** `src/lib/nogc_async_mut/http_server/response.spl` already implemented `response_for_method` and `serialize_response` (hardcoding `"GET"`), but never exposed `serialize_response_for_method(raw_resp, method)` and kept `add_keepalive_headers` private. In addition, `serialize_response` passed through unimplemented `Transfer-Encoding: chunked`, `Trailer`, and stale caller `Content-Length` headers on body-transferring responses and emitted `Content-Length: 0` on `CONNECT 200` responses despite `framing.emit_content_length == false`.
- **Fix:**
  - Added `pub fn serialize_response_for_method(raw_resp: HttpResponseData, method: text) -> text` in `src/lib/nogc_async_mut/http_server/response.spl`, delegating `serialize_response` to `serialize_response_for_method(raw_resp, "GET")` and exporting `pub fn add_keepalive_headers`.
  - Enforced RFC 9112 framing: bodyless methods/statuses (`HEAD`, `1xx`, `204`, `205`, `304`, `CONNECT 2xx`) follow `response_for_method` + `framing.emit_content_length`; body-transferring identity responses strip `Transfer-Encoding`, `Trailer`, and stale caller `Content-Length` (case-insensitively) and emit authoritative `Content-Length: <byte_len>`.
  - Bumped `simple_nogc_async_mut` `1.201.0 -> 1.202.0` (`abi_minor` `201 -> 202`) in `config/build/carbon_lib_packs.sdn`.
  - Removed `# @tag:in-development` from `test/02_integration/web/http_response_body_framing_async_spec.spl` (keeping all 5 assertions intact).
  - Added distinct prevention spec `test/01_unit/lib/nogc_async_mut/http_server/response_framing_method_prevention_spec.spl` (caught and prevented `CONNECT 200` `Content-Length` regression).
- **Verification:**
  - `test/02_integration/web/http_response_body_framing_async_spec.spl`: **5/5 PASS** (was 0/5 FAIL).
  - `test/01_unit/lib/nogc_async_mut/http_server/response_framing_method_prevention_spec.spl`: **4/4 PASS** (3/4 FAIL before `framing.emit_content_length` fix -> 4/4 PASS after).
  - Existing regression specs: `phase_result_headers_spec.spl` **16/16 PASS**, `final_status_spec.spl` **5/5 PASS**.
  - Live `S2_WM2` native LLVM build & execution (`11` modules / `11` objects, bin sha256 `347b924abcbc2dd07a0a164f8570af373897711ba1b8ebe98d1da177b870e4ca`): `S2_HTTP_FRAMING_V2 ok=true` (`RC=0`) covering `HEAD`, `204`, `205`, `304` with/without body, `200` chunked-stripping, `CONNECT 200`, and `add_keepalive_headers`.

## 2. `[P2]` `help_surface_parity_spec_calls_undefined_function_2027-01-02` — `open -> closed` (`allowed_common_global`)

- **Root Cause:** `test/01_unit/app/cli/help_surface_production_parity_spec.spl` imported `cli_run_provider_entry_v1` from `app.io._CliCommands.run_commands` to verify that the provider entry preserves exit statuses `0` (`metadata`), `2` (`bad-subcommand`), and `3` (`query native`), but `cli_run_provider_entry_v1` was missing from `src/app/io/_CliCommands/run_commands.spl`.
- **Fix:**
  - Added `pub fn cli_run_provider_entry_v1(args: [text]) -> i64` in `src/app/io/_CliCommands/run_commands.spl`, stripping an optional leading `"provider"` token and executing the registry-owned `src/app/provider_cli/main.spl` via `cli_current_exe_path()` (with fallback to `cli_run_file`), keeping zero upward imports outside `app-io`.
  - Added distinct prevention spec `test/01_unit/app/cli/provider_entry_exit_status_prevention_spec.spl`.
- **Verification:**
  - Pre-fix: `help_surface_production_parity_spec.spl` **7/8 PASS, 1 FAIL** (`cli_run_provider_entry_v1` undefined).
  - Post-fix: `help_surface_production_parity_spec.spl` **8/8 PASS**, `provider_entry_exit_status_prevention_spec.spl` **1/1 PASS**.
  - Live `S2_WM2` CLI execution of the provider route (`src/app/provider_cli/main.spl`): `provider metadata` (`rc=0`), `provider bad-subcommand` (`rc=2`), `provider query native` (`rc=3`).
