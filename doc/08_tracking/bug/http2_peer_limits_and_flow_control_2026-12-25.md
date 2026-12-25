# HTTP/2 servers: no limit for frames that cost the client nothing, and the client's windows were not respected

**Status:** VERIFICATION_PENDING (P2, repaired in source)

Follows `http_streams_limits_and_whole_requests_2026-12-25`. All results were measured on the seed.

| Case | Before | Now (RFC 9113) |
|---|---|---|
| PING, SETTINGS, WINDOW_UPDATE, PRIORITY, RST_STREAM, unknown and empty DATA frames, and frames for a refused or ended stream | handled and answered without limit | more than 1000 without an answered request between them: GOAWAY ENHANCE_YOUR_CALM |
| the bodies of all open requests together | 100 times the limit of one | synchronous 32 MiB, asynchronous 20 MiB; the stream that goes above gets RST_STREAM ENHANCE_YOUR_CALM |
| asynchronous: a request body above 65535 bytes | refused, as the stream never got its window back | taken up to the limit of HTTP/1.1 (10 MiB) |
| asynchronous: a complete request whose stream is refused before it is handled | handled, the answer is dropped | not handled |
| a response body above the window of the client | sent whole | waits for WINDOW_UPDATE; the stream keeps its place meanwhile |
| INITIAL_WINDOW_SIZE of the client | ignored | applies to new and open streams |
| a window above 2147483647 | ignored | FLOW_CONTROL_ERROR: RST_STREAM for a stream, GOAWAY for the connection |
| SETTINGS, PING, RST_STREAM, WINDOW_UPDATE or GOAWAY of a wrong length | GOAWAY PROTOCOL_ERROR | GOAWAY FRAME_SIZE_ERROR |

A part of an answer of 1024 bytes or more that a WINDOW_UPDATE lets through starts the count of 1000 again, so a
long download is not cut off. A client that sends only PING must open a new connection after 1000 of them.

Received bytes are appended in one step. One by one, a piece of 8192 bytes took 4 to 7 seconds in the interpreter
once the buffer held a frame; now it takes about 1 ms.

`src/lib/nogc_async_mut/http/h2/h2_server.spl`, a third server that nothing imported, is deleted.
