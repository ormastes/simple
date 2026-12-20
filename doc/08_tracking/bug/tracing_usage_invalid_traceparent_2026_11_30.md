# Tracing Usage treats an invalid optional context as a trace

- **Status:** FIXED — reconciled with `bug_db.sdn` (`fixed`) on 2026-12-11; header previously read: OPEN (P3) — fixing

The frozen Windows whole source-doctest campaign reports zero passes and one failure for `src/lib/nogc_sync_mut/web_framework/tracing.spl`. Its Usage passes an ellipsis placeholder header to `TraceContext.from_traceparent`, receives `None`, and then calls `child_span` on that optional value.

The parser's rejection is correct for the documented complete-field contract. The example should use a complete known-valid 32-character trace ID and 16-character parent ID, then explicitly unwrap the known-valid optional result. Do not weaken parsing or tag the working tracing API as in-development.

The focused regression should execute the actual source-extracted Usage in canonical owner context, verify its parsed trace ID and parent/child link, and check the span/OTLP exporter results. It must also confirm the original ellipsis placeholder remains rejected. No network export or full protocol-compliance qualification is claimed by this local example.

Fixed Usage verified once in the two-case source-extracted regression: 2 passed, 0 failed (20301ms). Implementation bodies unchanged. Evidence: build/verify/windows-whole-tests-20261130/tui-tracing-usage/fixed-1.log. Native devices, network collection, and MC/DC remain unqualified.
