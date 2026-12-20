# HTTP Server Keep-Alive Loop & 1 KiB Vector Crossover Qualification

> Qualifies Wave 5 Lane `W5-C` HTTP server keep-alive and 1 KiB vector parser crossover behavior: 1. Persistent HTTP/1.1 keep-alive state machine (`Connection: keep-alive` / `close`, comma-separated tokens, HTTP/1.0 negotiation, `Content-Length: 0` on empty bodies, pipelined `RequestReady`, `max_requests` bound, and keep-alive/read/idle timeout bounds). 2. Live loopback persistent connection serving through `EmbeddedHttpServer` across GET, `Content-Length` POST, and `Connection: close` EOF teardown. 3. `vector_parser.spl` 1 KiB (`HttpVectorRequestParserV1.crossover_bytes() == 1024`) auto-tiered crossover routing (`< 1 KiB` Tier 1 scalar inline, `>= 4 KiB` Tier 2 single-shot NEON) and single-shot per-chunk scan eliminating the 12-call FFI regression while preserving duplicate-`Host` 400 rejection.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# HTTP Server Keep-Alive Loop & 1 KiB Vector Crossover Qualification

Qualifies Wave 5 Lane `W5-C` HTTP server keep-alive and 1 KiB vector parser crossover behavior: 1. Persistent HTTP/1.1 keep-alive state machine (`Connection: keep-alive` / `close`, comma-separated tokens, HTTP/1.0 negotiation, `Content-Length: 0` on empty bodies, pipelined `RequestReady`, `max_requests` bound, and keep-alive/read/idle timeout bounds). 2. Live loopback persistent connection serving through `EmbeddedHttpServer` across GET, `Content-Length` POST, and `Connection: close` EOF teardown. 3. `vector_parser.spl` 1 KiB (`HttpVectorRequestParserV1.crossover_bytes() == 1024`) auto-tiered crossover routing (`< 1 KiB` Tier 1 scalar inline, `>= 4 KiB` Tier 2 single-shot NEON) and single-shot per-chunk scan eliminating the 12-call FFI regression while preserving duplicate-`Host` 400 rejection.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | REQ-PERF-W5C-001, REQ-PERF-W5C-002, REQ-PERF-W5C-003 |
| Design | [simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../../doc/05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md) |
| Source | `test/05_perf/qualification/http_keepalive_vector_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Qualifies Wave 5 Lane `W5-C` HTTP server keep-alive and 1 KiB vector parser crossover behavior:
1. Persistent HTTP/1.1 keep-alive state machine (`Connection: keep-alive` / `close`, comma-separated tokens, HTTP/1.0 negotiation, `Content-Length: 0` on empty bodies, pipelined `RequestReady`, `max_requests` bound, and keep-alive/read/idle timeout bounds).
2. Live loopback persistent connection serving through `EmbeddedHttpServer` across GET, `Content-Length` POST, and `Connection: close` EOF teardown.
3. `vector_parser.spl` 1 KiB (`HttpVectorRequestParserV1.crossover_bytes() == 1024`) auto-tiered crossover routing (`< 1 KiB` Tier 1 scalar inline, `>= 4 KiB` Tier 2 single-shot NEON) and single-shot per-chunk scan eliminating the 12-call FFI regression while preserving duplicate-`Host` 400 rejection.

## Syntax

```simple
val tiered = HttpVectorRequestParserV1.auto_tiered(session)
expect(HttpVectorRequestParserV1.crossover_bytes()).to_equal(1024)
```

## Scenarios

### HTTP Keep-Alive Loop & 1 KiB Vector Crossover Qualification

#### enforces HTTP/1.1 keep-alive, Content-Length: 0, pipelining, max_requests, and timeout bounds

- Verify empty response emits Content-Length: 0 and replaces stale Connection headers
   - Expected: replaced_wire does not contain `Connection: close`
   - Expected: replaced_wire does not contain `Proxy-Connection:`
- Verify pipelined requests advance through ConnectionAction.RequestReady without blocking
   - Expected: act1 equals `ConnectionAction.RequestReady`
   - Expected: conn.request.unwrap().path equals `/one`
   - Expected: act2 equals `ConnectionAction.RequestReady`
   - Expected: conn.request.unwrap().path equals `/two`
   - Expected: conn.on_write_complete(1003) equals `ConnectionAction.ContinueReading`
- Verify max_requests=3 closes on the third response and comma-separated Connection: close closes
   - Expected: act3 equals `ConnectionAction.RequestReady`
   - Expected: conn.on_write_complete(1005) equals `ConnectionAction.Close`
   - Expected: conn.requests_count equals `3`
   - Expected: close_conn.on_data_received("GET /c HTTP/1.1\r\nHost: localhost\r\nConnection: TE, close\r\n\r\n", 2001) equals `ConnectionAction.RequestReady`
   - Expected: close_conn.on_write_complete(2002) equals `ConnectionAction.Close`
- Verify keep-alive, read, and idle timeout bounds
   - Expected: ka_conn.is_read_timeout(5600, 500) is true
   - Expected: ka_conn.on_data_received("GET /t HTTP/1.1\r\nHost: localhost\r\n\r\n", 6000) equals `ConnectionAction.RequestReady`
   - Expected: ka_conn.on_write_complete(6001) equals `ConnectionAction.ContinueReading`
   - Expected: ka_conn.is_keepalive_expired(16000, 10000) is false
   - Expected: ka_conn.is_keepalive_expired(16002, 10000) is true
   - Expected: DEFAULT_MAX_KEEPALIVE_REQUESTS equals `1000`


<details>
<summary>Executable SSpec</summary>

Runnable source: 56 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-W5C-001
step("Verify empty response emits Content-Length: 0 and replaces stale Connection headers")
val empty_resp = default_response_data(200, "OK", "")
val empty_wire = serialize_response(add_keepalive_headers(empty_resp, true, 65))
expect(empty_wire).to_contain("Content-Length: 0\r\n")
expect(empty_wire).to_contain("Connection: keep-alive\r\n")
expect(empty_wire).to_contain("Keep-Alive: timeout=65\r\n")

var stale_resp = default_response_data(200, "OK", "hi")
stale_resp.headers = [("Connection", "close"), ("Proxy-Connection", "keep-alive"), ("Keep-Alive", "timeout=999")]
val replaced_wire = serialize_response(add_keepalive_headers(stale_resp, true, 30))
expect(replaced_wire).to_contain("Connection: keep-alive\r\n")
expect(replaced_wire).to_contain("Keep-Alive: timeout=30\r\n")
expect(replaced_wire.contains("Connection: close")).to_equal(false)
expect(replaced_wire.contains("Proxy-Connection:")).to_equal(false)

step("Verify pipelined requests advance through ConnectionAction.RequestReady without blocking")
var conn = Connection.new(10, "127.0.0.1:1000", 1000)
conn.set_max_requests(3)
val pipelined = "GET /one HTTP/1.1\r\nHost: localhost\r\n\r\nGET /two HTTP/1.1\r\nHost: localhost\r\n\r\n"
val act1 = conn.on_data_received(pipelined, 1001)
expect(act1).to_equal(ConnectionAction.RequestReady)
expect(conn.request.unwrap().path).to_equal("/one")
conn.set_response(default_response_data(200, "OK", "1"), 65)
expect(conn.get_response_bytes()).to_contain("Connection: keep-alive\r\n")

val act2 = conn.on_write_complete(1002)
expect(act2).to_equal(ConnectionAction.RequestReady)
expect(conn.request.unwrap().path).to_equal("/two")
conn.set_response(default_response_data(200, "OK", "2"), 65)
expect(conn.get_response_bytes()).to_contain("Connection: keep-alive\r\n")
expect(conn.on_write_complete(1003)).to_equal(ConnectionAction.ContinueReading)

step("Verify max_requests=3 closes on the third response and comma-separated Connection: close closes")
val act3 = conn.on_data_received("GET /three HTTP/1.1\r\nHost: localhost\r\n\r\n", 1004)
expect(act3).to_equal(ConnectionAction.RequestReady)
conn.set_response(default_response_data(200, "OK", "3"), 65)
expect(conn.get_response_bytes()).to_contain("Connection: close\r\n")
expect(conn.on_write_complete(1005)).to_equal(ConnectionAction.Close)
expect(conn.requests_count).to_equal(3)

var close_conn = Connection.new(11, "127.0.0.1:1001", 2000)
expect(close_conn.on_data_received("GET /c HTTP/1.1\r\nHost: localhost\r\nConnection: TE, close\r\n\r\n", 2001)).to_equal(ConnectionAction.RequestReady)
close_conn.set_response(default_response_data(200, "OK", "bye"), 65)
expect(close_conn.get_response_bytes()).to_contain("Connection: close\r\n")
expect(close_conn.on_write_complete(2002)).to_equal(ConnectionAction.Close)

step("Verify keep-alive, read, and idle timeout bounds")
var ka_conn = Connection.new(12, "127.0.0.1:1002", 5000)
expect(ka_conn.is_read_timeout(5600, 500)).to_equal(true)
expect(ka_conn.on_data_received("GET /t HTTP/1.1\r\nHost: localhost\r\n\r\n", 6000)).to_equal(ConnectionAction.RequestReady)
ka_conn.set_response(default_response_data(200, "OK", "t"), 10)
expect(ka_conn.on_write_complete(6001)).to_equal(ConnectionAction.ContinueReading)
expect(ka_conn.is_keepalive_expired(16000, 10000)).to_equal(false)
expect(ka_conn.is_keepalive_expired(16002, 10000)).to_equal(true)
expect(DEFAULT_MAX_KEEPALIVE_REQUESTS).to_equal(1000)
```

</details>

<details>
<summary>Advanced: serves multiple persistent HTTP/1.1 keep-alive requests over a live loopback socket</summary>

#### serves multiple persistent HTTP/1.1 keep-alive requests over a live loopback socket

- Start EmbeddedHttpServer on loopback 127.0.0.1:47857
   - Expected: h.handle >= 0 is true
- Verify all 3 requests completed over the same persistent socket with clean EOF on close
   - Expected: connected is true
   - Expected: eof_wire equals ``
- Connect a second client reusing the pooled Connection slot and verify clean isolation


<details>
<summary>Executable SSpec</summary>

Runnable source: 72 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-W5C-002
step("Start EmbeddedHttpServer on loopback 127.0.0.1:47857")
val addr = "127.0.0.1:47857"
var srv = EmbeddedHttpServer.new(addr)
srv.get("/health", _ka_health)
srv.post("/echo", _ka_echo)
val h = thread_spawn_with_args(addr, srv, \bind_addr, srv_arg:
    var s: EmbeddedHttpServer = srv_arg
    s.start()
    0
)
expect(h.handle >= 0).to_equal(true)

var connected = false
var attempts = 0
var r1 = ""
var r2 = ""
var r3 = ""
var eof_wire = "nonempty"
while attempts < 100 and not connected:
    attempts = attempts + 1
    match TcpStream.connect(addr):
        Err(_): thread_sleep(25)
        Ok(client):
            connected = true
            if client.write_text_status("GET /health HTTP/1.1\r\nHost: loopback\r\nConnection: keep-alive\r\n\r\n"):
                match client.read(4096):
                    Ok(b1):
                        if b1.len() > 0:
                            r1 = bytes_to_text(b1)
                    Err(_): pass
            if client.write_text_status("POST /echo HTTP/1.1\r\nHost: loopback\r\nContent-Length: 7\r\nConnection: keep-alive\r\n\r\npayload"):
                match client.read(4096):
                    Ok(b2):
                        if b2.len() > 0:
                            r2 = bytes_to_text(b2)
                    Err(_): pass
            if client.write_text_status("GET /health HTTP/1.1\r\nHost: loopback\r\nConnection: close\r\n\r\n"):
                match client.read_text():
                    Ok(b3): r3 = b3
                    Err(_): pass
            match client.read(64):
                Ok(rest): eof_wire = if rest.len() == 0: "" else: "extra"
                Err(_): eof_wire = ""
            val _ = client.close()

step("Verify all 3 requests completed over the same persistent socket with clean EOF on close")
expect(connected).to_equal(true)
expect(r1).to_contain("HTTP/1.1 200 OK")
expect(r1).to_contain("Connection: keep-alive")
expect(r1).to_contain("\r\n\r\nok")
expect(r2).to_contain("HTTP/1.1 200 OK")
expect(r2).to_contain("Connection: keep-alive")
expect(r2).to_contain("\r\n\r\npayload")
expect(r3).to_contain("HTTP/1.1 200 OK")
expect(r3).to_contain("Connection: close")
expect(r3).to_contain("\r\n\r\nok")
expect(eof_wire).to_equal("")

step("Connect a second client reusing the pooled Connection slot and verify clean isolation")
var r4 = ""
match TcpStream.connect(addr):
    Ok(client2):
        if client2.write_text_status("GET /health HTTP/1.1\r\nHost: loopback\r\nConnection: close\r\n\r\n"):
            match client2.read_text():
                Ok(b4): r4 = b4
                Err(_): pass
        val _ = client2.close()
    Err(_): pass
expect(r4).to_contain("HTTP/1.1 200 OK")
expect(r4).to_contain("Connection: close")
expect(r4).to_contain("\r\n\r\nok")
```

</details>


</details>

#### reuses per-connection response scratch and isolates pooled resets across sockets

- Exercise Connection scratch reuse, cached Keep-Alive header, and case-insensitive Content-Length
   - Expected: conn.on_data_received("GET /a HTTP/1.1\r\nHost: localhost\r\nCoNnEcTiOn: TE, Keep-Alive\r\n\r\n", 1001) equals `ConnectionAction.RequestReady`
   - Expected: wire1 does not contain `Connection: close`
   - Expected: conn.parts_scratch.len() equals `0`
   - Expected: conn.cached_ka_header_line equals `Keep-Alive: timeout=65\r\n`
- Feed partial/pipelined bytes then reset_for_reuse and verify zero cross-socket leakage
   - Expected: conn.on_write_complete(1002) equals `ConnectionAction.ContinueReading`
   - Expected: conn.on_data_received("POST /stale HTTP/1.1\r\nHost: stale\r\nContent-Length: 10\r\n\r\nabc", 1003) equals `ConnectionAction.ContinueReading`
   - Expected: conn.fd equals `88`
   - Expected: conn.requests_count equals `0`
   - Expected: conn.on_data_received("GET /fresh HTTP/1.1\r\nHost: fresh\r\n\r\n", 2001) equals `ConnectionAction.RequestReady`
   - Expected: conn.request.unwrap().path equals `/fresh`
   - Expected: conn.request.unwrap().body equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-W5C-001
step("Exercise Connection scratch reuse, cached Keep-Alive header, and case-insensitive Content-Length")
var conn = Connection.new(77, "127.0.0.1:777", 1000)
expect(conn.on_data_received("GET /a HTTP/1.1\r\nHost: localhost\r\nCoNnEcTiOn: TE, Keep-Alive\r\n\r\n", 1001)).to_equal(ConnectionAction.RequestReady)
var resp1 = default_response_data(200, "OK", "ab")
resp1.headers = [("Content-Type", "text/plain"), ("cOnTeNt-LeNgTh", "2"), ("Connection", "close")]
conn.set_response(resp1, 65)
val wire1 = conn.get_response_bytes()
expect(wire1).to_contain("HTTP/1.1 200 OK\r\n")
expect(wire1).to_contain("cOnTeNt-LeNgTh: 2\r\n")
expect(wire1).to_contain("Connection: keep-alive\r\n")
expect(wire1).to_contain("Keep-Alive: timeout=65\r\n")
expect(wire1.contains("Connection: close")).to_equal(false)
expect(conn.parts_scratch.len()).to_equal(0)
expect(conn.cached_ka_header_line).to_equal("Keep-Alive: timeout=65\r\n")

step("Feed partial/pipelined bytes then reset_for_reuse and verify zero cross-socket leakage")
expect(conn.on_write_complete(1002)).to_equal(ConnectionAction.ContinueReading)
expect(conn.on_data_received("POST /stale HTTP/1.1\r\nHost: stale\r\nContent-Length: 10\r\n\r\nabc", 1003)).to_equal(ConnectionAction.ContinueReading)
conn.reset_for_reuse(88, "127.0.0.1:888", 2000)
expect(conn.fd).to_equal(88)
expect(conn.requests_count).to_equal(0)
expect(conn.on_data_received("GET /fresh HTTP/1.1\r\nHost: fresh\r\n\r\n", 2001)).to_equal(ConnectionAction.RequestReady)
expect(conn.request.unwrap().path).to_equal("/fresh")
expect(conn.request.unwrap().body).to_equal("")
```

</details>

#### applies the 1 KiB crossover threshold and single-shot NEON scan on live sockets

- Verify 1 KiB crossover constant and construct small (<1 KiB) + large (>=4 KiB) payloads
   - Expected: HttpVectorRequestParserV1.crossover_bytes() equals `1024`
   - Expected: small_req.len() < 1024 is true
   - Expected: large_req.len() >= 4096 is true
- Admit host ARM64 NEON provider and verify auto_tiered <1 KiB scalar vs >=4 KiB NEON routing
   - Expected: opened.status equals `PROVIDER_SESSION_OK`
   - Expected: tiered.min_vector_bytes equals `1024`
   - Expected: small_res.1.handled is true
   - Expected: small_res.1.provider_used is false
   - Expected: small_res.1.provider_attempts equals `0`
   - Expected: large_res.1.handled is true
   - Expected: large_res.1.provider_used is true
   - Expected: large_res.1.provider_attempts > 0 is true
   - Expected: large_res.1.provider_successes equals `large_res.1.provider_attempts`
   - Expected: dup_res.1.handled is false
   - Expected: dup_res.1.provider_used is true
   - Expected: closed.status equals `PROVIDER_SESSION_OK`
- Verify default from_session parser uses single-shot per-chunk scan (<=2 attempts) on <1 KiB
   - Expected: optin_res.1.handled is true
   - Expected: optin_res.1.provider_used is true
   - Expected: optin_res.1.provider_attempts equals `1`
   - Expected: optin_res.1.provider_successes equals `1`
   - Expected: closed2.status equals `PROVIDER_SESSION_OK`
- Run closed-session scalar fallback path on <1 KiB and >=4 KiB live socket requests
   - Expected: tiered.min_vector_bytes equals `1024`
   - Expected: small_res.1.provider_attempts equals `0`
   - Expected: large_res.1.provider_attempts equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 86 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-W5C-003
step("Verify 1 KiB crossover constant and construct small (<1 KiB) + large (>=4 KiB) payloads")
expect(HttpVectorRequestParserV1.crossover_bytes()).to_equal(1024)
val small_req = "POST /v HTTP/1.1\r\nHost: loopback\r\nX-Small: " + _repeat_char("a", 128) + "\r\nContent-Length: 4\r\nConnection: close\r\n\r\nWiki"
val pad1k = _repeat_char("b", 1024)
val large_req = "POST /v HTTP/1.1\r\nHost: loopback\r\nX-L1: {pad1k}\r\nX-L2: {pad1k}\r\nX-L3: {pad1k}\r\nX-L4: {pad1k}\r\nContent-Length: 4\r\nConnection: close\r\n\r\nWiki"
val dup_host_req = "POST /v HTTP/1.1\r\nHost: first\r\nHost: second\r\nX-Large: " + _repeat_char("c", 1200) + "\r\nConnection: close\r\n\r\n"
expect(small_req.len() < 1024).to_equal(true)
expect(large_req.len() >= 4096).to_equal(true)

val dso_path = "build/providers/simple_vector_provider_levelled.so"
val sha_path = "build/providers/simple_vector_provider_levelled.so.sha256"
val has_dso = file_exists(dso_path) and file_exists(sha_path)

if has_dso:
    step("Admit host ARM64 NEON provider and verify auto_tiered <1 KiB scalar vs >=4 KiB NEON routing")
    val digest = file_read_text(sha_path).trim()
    val caps = SIMPLE_VECTOR_CAP_HTTP_FIND_BYTE | SIMPLE_VECTOR_CAP_HTTP_FIND_CRLF
    val opened = http_vector_parser_session_open_owned_v1(ProviderAdmissionRequestV1(
        artifact_path: dso_path, artifact_kind: "native",
        expected_artifact_digest: digest,
        granted_capability_bits: caps, required_capability_bits: caps,
        host_abi: 1, minimum_host_abi: 1, maximum_host_abi: 1,
        requested_interface_major: 1, requested_interface_minor: 0,
        provided_interface_major: 1, provided_interface_minor: 0))
    expect(opened.status).to_equal(PROVIDER_SESSION_OK)

    val tiered = HttpVectorRequestParserV1.auto_tiered(opened.session)
    expect(tiered.min_vector_bytes).to_equal(1024)
    val small_res = _drive_vector_socket(tiered, small_req)
    expect(small_res.0).to_contain("HTTP/1.1 200")
    expect(small_res.0).to_contain("ok:/v:Wiki")
    expect(small_res.1.handled).to_equal(true)
    expect(small_res.1.provider_used).to_equal(false)
    expect(small_res.1.provider_attempts).to_equal(0)

    val large_res = _drive_vector_socket(small_res.1.parser!, large_req)
    expect(large_res.0).to_contain("HTTP/1.1 200")
    expect(large_res.0).to_contain("ok:/v:Wiki")
    expect(large_res.1.handled).to_equal(true)
    expect(large_res.1.provider_used).to_equal(true)
    expect(large_res.1.provider_attempts > 0).to_equal(true)
    expect(large_res.1.provider_successes).to_equal(large_res.1.provider_attempts)

    val dup_res = _drive_vector_socket(large_res.1.parser!, dup_host_req)
    expect(dup_res.0).to_contain("HTTP/1.1 400")
    expect(dup_res.1.handled).to_equal(false)
    expect(dup_res.1.provider_used).to_equal(true)

    val closed = http_request_parser_close_owned_v1(dup_res.1.parser!)
    expect(closed.status).to_equal(PROVIDER_SESSION_OK)

    step("Verify default from_session parser uses single-shot per-chunk scan (<=2 attempts) on <1 KiB")
    val opened2 = http_vector_parser_session_open_owned_v1(ProviderAdmissionRequestV1(
        artifact_path: dso_path, artifact_kind: "native",
        expected_artifact_digest: digest,
        granted_capability_bits: caps, required_capability_bits: caps,
        host_abi: 1, minimum_host_abi: 1, maximum_host_abi: 1,
        requested_interface_major: 1, requested_interface_minor: 0,
        provided_interface_major: 1, provided_interface_minor: 0))
    val optin_res = _drive_vector_socket(http_vector_request_parser_new_v1(opened2.session), small_req)
    expect(optin_res.1.handled).to_equal(true)
    expect(optin_res.1.provider_used).to_equal(true)
    expect(optin_res.1.provider_attempts).to_equal(1)
    expect(optin_res.1.provider_successes).to_equal(1)
    val closed2 = http_request_parser_close_owned_v1(optin_res.1.parser!)
    expect(closed2.status).to_equal(PROVIDER_SESSION_OK)
else:
    step("Run closed-session scalar fallback path on <1 KiB and >=4 KiB live socket requests")
    val closed_open = http_vector_parser_session_open_owned_v1(ProviderAdmissionRequestV1(
        artifact_path: "missing-provider.so", artifact_kind: "native",
        expected_artifact_digest: "", granted_capability_bits: 0,
        required_capability_bits: 0, host_abi: 1, minimum_host_abi: 1,
        maximum_host_abi: 1, requested_interface_major: 1,
        requested_interface_minor: 0, provided_interface_major: 1,
        provided_interface_minor: 0))
    val tiered = HttpVectorRequestParserV1.auto_tiered(closed_open.session)
    expect(tiered.min_vector_bytes).to_equal(1024)
    val small_res = _drive_vector_socket(tiered, small_req)
    expect(small_res.0).to_contain("HTTP/1.1 200")
    expect(small_res.1.provider_attempts).to_equal(0)
    val large_res = _drive_vector_socket(tiered, large_req)
    expect(large_res.0).to_contain("HTTP/1.1 200")
    expect(large_res.1.provider_attempts).to_equal(0)
    val dup_res = _drive_vector_socket(tiered, dup_host_req)
    expect(dup_res.0).to_contain("HTTP/1.1 400")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `REQ-PERF-W5C-001, REQ-PERF-W5C-002, REQ-PERF-W5C-003`
- **Design:** `[simple_performance_and_resource_qualification_carbon_architecture_v1.md](../../../doc/05_design/compiler/perf/simple_performance_and_resource_qualification_carbon_architecture_v1.md)`


</details>
