# hosted_wm_http_job_provider_missing_in_c_runtime_2026-12-22

**Status:** OPEN (P2)

The window manager cannot link natively: rt_browser_http_job_* exist only in the Rust runtime.

Local windows and browser windows load page resources through six functions: rt_browser_http_job_start_public_limited, _poll, _take_response, _take_error, _cancel and _free. The only implementation is src/compiler_rust/runtime/src/value/net_http_job.rs. The C runtime that pure Simple native builds link on every platform has none, so the window manager does not link. src/runtime/test/rt_browser_http_job_provider_selfcheck.c already describes the expected behaviour.

Code: `src/os/hosted/hosted_web_content_session.spl:56`.

## Evidence

Measured on x86_64-pc-windows-gnu with rc.71: a program that references the functions fails with `ld.lld: error: undefined symbol: rt_browser_http_job_start_public_limited` and the other five.

## Fix

A real provider in the C runtime. A value that means "no network" would hide the gap. Local test builds use an uncommitted trap that stops the process when one of the functions is called; pages without network resources never call them.

Shard: `db/hosted_wm_http_job_provider_missing_in_c_runtime_2026-12-22.sdn`.
