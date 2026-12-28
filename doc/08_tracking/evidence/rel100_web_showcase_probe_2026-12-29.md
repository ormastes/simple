# Web Showcase Native-Build Probe (`web_render_file_gui.spl`) — 2026-12-29

- **Bug:** `web_showcase_vector_font_evidence_style_budget_truncation_2026-08-01`
- **Verdict:** **HELD `verification_pending`** (not closed; no `pass` receipt added for `web_render_file_gui_end_to_end`)
- **Blocker resolved:** `blk_web_render_file_gui_e2e_20261217` (Stage-2 modular build now compiles all `998` modules / `892` objects cleanly past `lib.gc_async_mut.web.browser_session`)
- **Source SHA:** `b043c786d7988ac6bc4175951095fe182f06eaf6`
- **Stage-2 Binary:** `/home/yoon/.cache/carbon-lp1-bin/stage2/simple` (`sha256=7c03b4d0a508bd4f0eea9727c6c4ddb661ff94f64b31d97d785cb2003c3ec2f6`, LLVM backend, `linux_aarch64`)
- **Duration:** `4h14m10s` (`2026-12-28T18:41:27Z` → `2026-12-28T22:55:37Z`)

## Command

```sh
SIMPLE_LIB=src SIMPLE_BINARY="$STAGE2" "$STAGE2" native-build \
  --entry examples/06_io/ui/web_render_file_gui.spl \
  --backend llvm \
  --cache-dir /tmp/rel100-close-w1b/web_cache \
  -o /tmp/rel100-close-w1b/web_render_file_gui
```

(Followed conditionally by `SIMPLE_WEB_PHASE_TRACE=1 SIMPLE_2D_BACKEND=cpu timeout 120 /tmp/rel100-close-w1b/web_render_file_gui` — not run because the link failed.)

## Verbatim Result

- `WEB_BUILD_EXIT=1`
- Compilation succeeded across all `2047` loaded source files and `998` modules (`892` objects, `106` objectless), clearing the 17 Dec `lib.gc_async_mut.web.browser_session` split-`impl` failure.
- Final `ld.lld` link failed on two undefined rust-only browser HTTP job provider symbols referenced by `os.hosted.hosted_web_content_session.HostedWebContentSession.cancel_network`:

```text
[build] phase=load_sources state=running unit_kind=files done=2047 total=2047 remaining=0 succeeded=2047 cached=0 failed=0 task_done=1 task_total=6 elapsed_ms=13344 dt_ms=13344 current=complete
[mir-shard] link modules=998 objects=892 objectless=106
[build] phase=native_cache state=running unit_kind=modules done=0 total=0 remaining=0 succeeded=0 cached=0 failed=0 task_done=5 task_total=6 elapsed_ms=14048 dt_ms=0 current=complete
[build] phase=native_compile state=running unit_kind=modules done=0 total=0 remaining=0 succeeded=0 cached=0 failed=0 task_done=5 task_total=6 elapsed_ms=14439 dt_ms=384 current=complete
[build] phase=link state=running unit_kind=objects done=892 total=892 remaining=0 succeeded=892 cached=0 failed=0 task_done=5 task_total=6 elapsed_ms=14439 dt_ms=0 current=/tmp/rel100-close-w1b/web_render_file_gui.simple-native-build-1227471-1798498516394835.tmp
[LLVM-LINK] failed link inputs retained for replay (2 runtime objects)
Linking failed: cc linking failed: ld.lld: error: undefined symbol: rt_browser_http_job_cancel
>>> referenced by os.hosted.hosted_web_content_session.spl
>>>               /tmp/rel100-close-w1b/web_cache/s0c3ea320850c2361ae1523a3eb99e6bf/aot-02ac921df6093b8423568182163ae9cab9130c61e33cf1aa483e335c3c7d5553.o:(os.hosted.hosted_web_content_session.HostedWebContentSession.cancel_network)

ld.lld: error: undefined symbol: rt_browser_http_job_free
>>> referenced by os.hosted.hosted_web_content_session.spl
>>>               /tmp/rel100-close-w1b/web_cache/s0c3ea320850c2361ae1523a3eb99e6bf/aot-02ac921df6093b8423568182163ae9cab9130c61e33cf1aa483e335c3c7d5553.o:(os.hosted.hosted_web_content_session.HostedWebContentSession.cancel_network)
clang: error: linker command failed with exit code 1 (use -v to see invocation)
  interpreter: /home/yoon/.cache/carbon-lp1-bin/stage2/simple (exit code 1)
```

## Symbol Classification

`rt_browser_http_job_cancel` and `rt_browser_http_job_free` are listed as `rust-only` in `scripts/check/rt_dual_implementation_baseline.txt` (`:324`, `:2356`), implemented only in `src/compiler_rust/runtime/src/value/net_http_job.rs` (`:524`, `:536`), and absent from `src/runtime/`.

## Remaining Requirements to Close

1. Link/provide `rt_browser_http_job_cancel` and `rt_browser_http_job_free` (or gate `HostedWebContentSession.cancel_network` out of the offline `web_render_file_gui.spl` link closure) so `web_render_file_gui.spl` links and runs cleanly with `SIMPLE_WEB_PHASE_TRACE=1`.
2. Owner policy decision settling whether the dropped `vector-font-evidence` marker check was removed intentionally or must be restored/replaced before closure.
