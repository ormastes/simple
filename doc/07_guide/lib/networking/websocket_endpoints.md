# WebSocket endpoints of the async HTTP server

A location of `std.http_server` can serve WebSocket clients (RFC 6455, version 13)
over HTTP/1.1. Register an endpoint under the location's `handler_type`:

```simple
use std.http_server.ws_endpoint.{WsMessage, WsPeer, ws_endpoint}

fn on_message(peer: WsPeer, message: WsMessage) -> Result<(), text>:
    var client = peer
    match message:
        WsMessage.Text(value): client.send_text("you said {value}")
        WsMessage.Binary(value): client.send_bytes(value)
    Ok(())

registry.register_websocket("chat", ws_endpoint(on_message)).unwrap()
```

`ws_endpoint` gives an endpoint with defaults. Its other fields:

| Field | Meaning |
|-------|---------|
| `admit` | Asked before the 101, for example for a login: `Accept(protocol)` or `Refuse(response)`. The protocol must be one that the client offered, or `""` |
| `opened`, `closed` | A client has come, or is gone. `closed` comes once, however the connection ended |
| `tick` | About once a second, also without clients. A late tick is not made up for |
| `allowed_origins` | Origins such as `https://app.example.org` whose pages may connect. Empty: only pages whose Origin names the Host of the request |
| `max_message_bytes` | 1 MiB unless set, 8 MiB at most. A longer message closes the client with 1009 |

A request without an `Origin` is no browser page and is let through, so `Origin`
is no login: use `admit`. Behind a proxy that changes `Host`, set `allowed_origins`.

With an empty list the server compares the Origin with the Host header that the
same client sent; the scheme is not compared. That stops a foreign page, but not a
page whose own name resolves to this server, because both headers then carry that
name. A server without a login must therefore list its origins, also a local one.

The phases of the server run before the handshake as for any request.

## Callbacks

All callbacks of a worker run on its thread, one after another. While one runs, the
worker serves nobody else, so a callback must not wait. A callback must not stop
with a runtime error either; return `Err` instead. An `Err` of `opened` or `message`
closes that client with 1011, an `Err` of `tick` closes nobody, and both print a
line. The client never sees the text.

With more than one worker each has its own clients and its own ticks. A `WsPeer`
reaches only the clients of its worker, and may be used only on its thread.

## Sending

`send_text` and `send_bytes` put the message into the queue of the client and return
false when it is not sent: the client is closed, or more than 8 MiB would wait for
it. It is then closed with 1013. What waits counts with the HTTP answers for the 256 MiB
of the worker. `close(code)` lets out what was sent before.

## Limits

| | |
|-|-|
| Silence | A ping after 30 seconds, the end 10 seconds after it |
| A message that has begun | `read_timeout_ms`, and 1 ms more for each byte |
| A client that does not take what waits | `write_timeout_ms` |
| After the server's close | 5 seconds, or half of `drain_timeout_ms` if that is less, and 1 MiB |
| Connections | A client counts for `max_connections` until it is gone |

A server that drains or stops closes its clients with 1001. Extensions such as
compression are not negotiated. Over HTTP/2 the answer is 501.

Do not run a server for open networks in the interpreter: a frame that comes in many
small pieces costs far more there than in a compiled program.

Specs: `test/01_unit/lib/nogc_async_mut/http_server/websocket_endpoint_spec.spl`,
`test/01_unit/lib/http/ws/ws_messages_spec.spl`.
