# Windows core runtime native HTTP client provider is unavailable

- Canonical ID: `windows_core_http_client_unavailable_2026_10_27`
- Status: fix-implemented-verification-pending (2026-11-03, WinHTTP provider).
- Owner: DevHub completion / compiler-runtime owners.
- Created: 2026-10-27.
- Producer: existing P2 `13d73267e690b2cdd46438315e2bfe6d4d6c0c37bcfc15591a921fc9728b270b`; no compiler rebuild.
- Source: `src/runtime/runtime_native.c`.
- Regression: `test/fixtures/devhub/native_http_curl/main.spl`.

The Windows core native HTTP branch explicitly returns unavailable. A shared real curl compatibility transport uses bounded execution, private mode384 header/body/response files, no redirects and no TLS bypass; request secrets are absent from argv. Applications retain configured public std interfaces.

## Evidence

Source-confirmed Windows provider gap. Actual curl8.21.0 exists on the qualification host. HTTP text and signed binary loopback acceptance remains separately bound to the parent qualification artifacts; source review alone is not runtime PASS.

## Removal condition

Retire only after the selected Windows native provider supports text and exact binary bodies, status and errors, size and time bounds, redirects/TLS policy, secret handling and independent HTTP/SigV4 acceptance with the deployed compiler. An installed curl workaround does not close the missing provider bug.

The standard SSpec suite, all runtime-family combinations and any claim not explicitly tied to an actual artifact remain unqualified. Record the workaround commit in the canonical BugDatabase investigation log after integration; never retire it from a source-only review.

**Revalidated 2026-11-02: still plausible because open; an active source workaround is not a compiler/provider fix; no merged fix commit with a passing regression is cited in this doc.**

## Fix 2026-11-03: WinHTTP provider

- `src/runtime/runtime_native.c`: the Windows `rt_http_perform` (`#else` branch after the POSIX socket provider) is now a WinHTTP implementation; the four `native HTTP is unavailable on Windows core runtime` returns in `rt_http_get`, `rt_http_request_with_timeout`, `rt_http_request_v2` and `rt_http_download` are removed so all four share the provider.
- Contract matches POSIX: exact binary request/response bodies, status, reason, response header block, CR/LF-bearing request headers dropped, 64 MiB response cap, 2 MiB header cap, `WINHTTP_OPTION_REDIRECT_POLICY_NEVER`, cookies/auto-auth disabled, direct connection (no implicit proxy). `https://` uses WinHTTP default certificate validation; no security flags are relaxed.
- Deadline: WinHTTP per-phase timeouts are not an overall bound (measured: 500 ms receive timeout still blocked 3 s), so a timer-queue watchdog closes the request handle at the deadline.
- Link: `winhttp` added to the seed `src/compiler_rust/common/src/platform/link_config.rs` Windows lists and to `shared_linking.spl` / `native_all_support.spl`.
- Regression: `src/runtime/test/rt_http_winhttp_loopback_selfcheck.c` (loopback Winsock server: binary GET, 302 not followed, binary POST echo, 404 text, 500 ms timeout, refused connect, bad scheme). PASS 3/3:

```
B=~/.simple/toolchains/llvm-mingw-*-ucrt-x86_64/bin
cd src/runtime && $B/x86_64-w64-mingw32-clang -O1 -I. -ffunction-sections -fdata-sections \
  test/rt_http_winhttp_loopback_selfcheck.c -o whttp.exe -Wl,--gc-sections -Wl,-Xlink=-force:unresolved \
  -lwinhttp -lws2_32 -lbcrypt -ladvapi32 -lpsapi -lole32 -lshell32 -luser32 -lsynchronization -luserenv -lntdll -ldbghelp
./whttp.exe   # rt_http_winhttp_loopback_selfcheck: PASS
```

Verification pending: DevHub HTTP text/binary/SigV4 acceptance with a redeployed Windows compiler (runtime archive rebuilt). The subprocess workaround fixture and its tags stay until that run passes.

## Verification 2026-11-13 (lane http-20261113, host: Windows, worktree 6a5f8e708f2)

Re-ran the C regression on this host against the current tree
(`src/runtime/test/rt_http_winhttp_loopback_selfcheck.c`, includes
`../runtime_native.c`, so it drives the real `rt_http_perform` WinHTTP
branch; llvm-mingw-20260922 toolchain, `-lwinhttp`):

```
rt_http_winhttp_loopback_selfcheck: PASS   (exit 0)
```

Covers: binary GET (NUL/0xFF bytes) status 200 + exact body + reason +
header block, 302 not followed, binary POST echo 201, text 404 body,
500 ms overall timeout bound (watchdog), refused-connect error,
non-http scheme rejected. The 2026-11-03 source fix is still present and
functional at 6a5f8e708f2.

Interpreter-path caveat (new evidence): on the refreshed bootstrap seed,
spec-level `rt_http_get` does NOT reach this C provider — the seed
interpreter resolves it to a Rust `ureq` shim
(`src/compiler_rust/compiler/src/interpreter_extern/network/mod.rs:47`),
which also gives 4xx/5xx as `(-1, "", "…status code N…")` instead of the
provider's `(404, body, "")`. A loopback spec run on the seed
(`/tmp/http_winhttp_native_loopback_spec.spl`, in-process
SimpleHttpServer + `http_get_raw`) passed a real 200 text GET but through
ureq, so interpreter spec runs are NOT WinHTTP acceptance evidence.

Verdict: fix-implemented-verification-pending stands. C-provider
regression: PASS on this host. Still open: DevHub text/binary/SigV4
acceptance on a redeployed Windows native runtime archive (SigV4 needs
live AWS credentials — not runnable in this lane). Subprocess curl
workaround fixture and tags stay.

## Configured core-C Windows loopback, 2026-11-30

The native Winsock loopback fixture passed on protected source
6082a5d4e8d87c407a2852a1a171baab82411df4 with the pinned
llvm-mingw-20260922-ucrt-x86_64 compiler. The fixture included the
production WinHTTP provider and linked the other 43 configured core-C
objects without an unresolved-symbol override. It exited 0 and emitted
the WinHTTP loopback PASS marker. Executable SHA-256
54bad50bef2f5febad879fc7388dede19519805006b72b2b67de5fbf8d934ff2.

DevHub text, binary, and SigV4 acceptance with a redeployed native
runtime remains pending.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- 24-file core-C `llvm-mingw` (`x86_64-w64-mingw32-clang`) build + `src/runtime/test/rt_http_winhttp_loopback_selfcheck.c`: `rt_http_winhttp_loopback_selfcheck: PASS` (`exit 0`).
- `test/01_unit/runtime/http/windows_core_http_client_provider_spec.spl`: `3 total, 3 passed, 0 failed` via `simple_test_runner.exe --mode=interpreter` on tip Rust seed (`f42cbb8e6bfcac00`).
- Kept `verification_pending` per `blk_w2_devhub_sigv4_accept` (`todo:919`).

## 2026-12-18 Step 4 Spec-Pair Prep (`b8fc4f00fcc4`, Lane B)

- Added distinct prevention spec `test/01_unit/runtime/http/windows_core_http_client_prevention_spec.spl` (`3 total, 3 passed, 0 failed`, `exit 0` on Phase 1 MinGW seed `c843a8b703e7`, interpreter mode), completing the Step 4 `close_evidence` pair with `windows_core_http_client_provider_spec.spl`.
- Remains `verification_pending` per `blk_w2_devhub_sigv4_accept` (`todo:919`).

## 2026-12-18 Stage 2 Pure-Simple Native Runtime Probe (`eb23c84220bd`, `89ca5073...`)

- Executed a 1-file Stage 2 `native-build` probe with `stage2-admitted\simple.exe` (`89ca5073a1412f25160a0f601556dece19af9759d07a6759168deb3491410525`) calling `rt_http_request_v2("GET", "http://127.0.0.1:1/", [], [], 2000)` unpacked via `rt_tuple_len`/`rt_tuple_get`: `arity=5 status=-8 (tagged -1) err="HTTP request timed out"` (WinHTTP provider and deadline watchdog active, never `"unavailable"`).
- Remains `verification_pending` per `blk_w2_devhub_sigv4_accept` (`todo:919`).


## 2026-12-19 Windows x86_64 Verification (lane-w1, `e144ee68c263`)

- Executed `src/runtime/test/rt_http_winhttp_loopback_selfcheck.c` with `llvm-mingw` `x86_64-w64-mingw32-clang`: `PASS` (`rc=0`).
- Executed `test/01_unit/runtime/http/windows_core_http_client_provider_spec.spl` (`3/3 PASS`), `test/01_unit/runtime/http/windows_core_http_client_prevention_spec.spl` (`3/3 PASS`), and `test/01_unit/lib/aws_sigv4_configured_presign_spec.spl` (`2/2 PASS`) on fresh W0 seed (`ffa048e1...`).
- Native LLVM probe `rt_http_request_v2` against live Python HTTP loopback (`200 OK`) and `127.0.0.1:1` refused/timeout (`status=-1`, non-unavailable error): `PASS`.
- Native seed-compiled `test/fixtures/devhub/native_sigv4_configured/main.spl`: `PASS configured SigV4 GET and PUT golden signatures` (`rc=0`).
- Native seed-compiled `test/fixtures/devhub/native_minio_binary_put/main.spl` against `verify_loopback.py`: failed HTTP `400` because `WinHttpOpenRequest` canonicalizes `/bucket/dir/../direct.bin` to `/bucket/direct.bin` against the SigV4/test expectation.
- Remains `verification_pending` per `blk_w2_devhub_sigv4_accept` (`todo:919`).

## 2026-12-23 — Wave 5A Lane 5A-2 Dot-Segment Fix & Verification (`dff7a290964297e951e5981a53177bb9a0c3ef4c`)

- Added `rt_http_win_path_has_dot_segment` + `rt_http_win_perform_raw_v1` (Winsock2 TCP with bounded `deadline_ms`, reusing the shared HTTP/1.1 framing parser) in `src/runtime/runtime_native.c` for plain `http://` URLs with dot-segments while keeping normal `http://` and all `https://` requests on `WinHTTP`.
- Added `/bucket/dir/../direct.bin` verbatim assertion to `src/runtime/test/rt_http_winhttp_loopback_selfcheck.c`.
- Verified: direct `rt_http_winhttp_loopback_selfcheck.c` PASS (`rc=0`), `check-runtime-link-completeness.shs --jobs 2 --windows-http-fixture` PASS (`384/4669/0`, async lifetime 2 cases), `P3A` `http_client_core_native_probe.spl` `15/15 PASS` (`rc=0`), and `P3A` `native_minio_binary_put` `verify_loopback.py` verified `/bucket/dir/../direct.bin` (`200 OK`, byte-exact binary, SigV4 OK, `failures=[]`); subsequent `minio_put_object` failed locally in `file_read_regular_no_follow_bounded_bytes` before sending HTTP.
- Superseded `w3b_20261219_native_winhttp_fail` (`fail` -> `stale`). Kept `verification_pending` for Wave `5C-3b` deployed-`P4` check. Evidence: `doc/08_tracking/evidence/wave5a_lane2_2026-12-23.md`.
