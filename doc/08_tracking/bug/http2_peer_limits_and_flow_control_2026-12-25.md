# HTTP/2 servers: no limit for frames that cost the client nothing, and the client's windows were not respected

**Status:** VERIFICATION_PENDING (P2, repaired in source)

Follows `http_streams_limits_and_whole_requests_2026-12-25`. All results were measured on the seed.

| Case | Before | Now (RFC 9113) |
|---|---|---|
| PING, SETTINGS, WINDOW_UPDATE, PRIORITY, RST_STREAM, unknown and empty DATA frames, and frames for a refused or ended stream | handled and answered without limit | more than 1000 in 10 seconds without an answered request between them: GOAWAY ENHANCE_YOUR_CALM |
| the bodies of all open requests together | 100 times the limit of one | synchronous 32 MiB, asynchronous 20 MiB; the stream that goes above gets RST_STREAM ENHANCE_YOUR_CALM |
| asynchronous: a request body above 65535 bytes | refused, as the stream never got its window back | taken up to the limit of HTTP/1.1: `client_max_body_size` in the worker (1 MiB unless it is set); a larger one is refused as it arrives |
| asynchronous: a complete request whose stream is refused before it is handled | handled, the answer is dropped | not handled |
| a response body above the window of the client | sent whole | waits for WINDOW_UPDATE; the stream keeps its place meanwhile |
| INITIAL_WINDOW_SIZE of the client | ignored | applies to new and open streams |
| a window above 2147483647 | ignored | FLOW_CONTROL_ERROR: RST_STREAM for a stream, GOAWAY for the connection |
| SETTINGS, PING, PRIORITY, RST_STREAM, WINDOW_UPDATE or GOAWAY of a wrong length | GOAWAY PROTOCOL_ERROR | GOAWAY FRAME_SIZE_ERROR |
| GOAWAY of a client while an answer waits for its window | the connection is closed at once | closed when each request has its answer |
| asynchronous worker: answers and GOAWAY queued in one batch, then the end | the connection is closed first, nothing arrives | sent, then closed; a client that takes nothing is closed after the write timeout |
| asynchronous worker: a request in the same segment as the preface | waits until the client sends more | handled at once |

A WINDOW_UPDATE that gives back answer bytes sent is not counted, and a part of an answer of 1024 bytes or more
starts the count again. So neither keepalive PING nor a long download that is given back in small steps ends a
connection. Both servers use one counter, `src/lib/common/net/h2_idle_frames.spl`.

Received bytes are appended in one step. One by one, a piece of 8192 bytes took 4 to 7 seconds in the interpreter
once the buffer held a frame; now it takes about 1 ms.

`src/lib/nogc_async_mut/http/h2/h2_server.spl`, a third server that nothing imported, is deleted.
