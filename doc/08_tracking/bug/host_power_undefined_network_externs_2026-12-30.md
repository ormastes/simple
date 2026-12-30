# `terminal/power/host_power.spl` declared two network functions that no runtime defines

- **Date:** 2026-12-30
- **Status:** CLOSED (2026-12-30) — verified on `linux_aarch64` Rust bootstrap seed (`execution_mode=interpreter, backend=interpreter, stage=seed`); closes globally under Tracking v2 §9 (`allowed_common_global`). Prior unlogged native-build probe claim was retracted; no self-hosted native build receipt is recorded. See `doc/08_tracking/evidence/rel100_close_p2_host_power_externs_2026-12-30.md`.

`host_power.spl` declared `rt_udp_send` and `rt_tcp_connect_timeout`. Neither C nor Rust defines them. A native program
whose closure reaches the terminal module stops at the link; the interpreter fails at the call. The first name was found by
the native specs of `ormastes/simple-caret-suite` (PR #93); the second one would have been the next error.

## Fix

Network access belongs to `std.nogc_async_mut.net_service` (`check-private-import-baseline.shs --net-access`), so the new
file `net_service/host_reach.spl` has the two parts and `host_power.spl` calls them:

- `broadcast_datagram(packet, "ipv4:port")` sends one datagram with `UdpSocket`. The new `send_wol_packet_to(mac, address)`
  uses it, and `send_wol_packet` calls that with `255.255.255.255:9`.
- `host_port_state(host, port, timeout)` tries every IPv4 address of the name within the one timeout. It connects with `TcpStream` and closes the connection. The old code kept the
  handle. The sockets take a numeric IPv4 address, so a host name is looked up first; a name without an IPv4 address gives
  `POWER_STATE_UNKNOWN`, not "off".

`net_service/client.spl` can connect too, but it brings the TLS engine into the program, and a default native build has no
TLS functions (`native_default_link_has_no_tls_functions_2026-12-30`).

The functions behind these classes are in `runtime_native.c`, which every native link takes.

## Test

`test/01_unit/lib/nogc_sync_mut/terminal/host_power_network_spec.spl`. Before: `unknown extern function:
rt_tcp_connect_timeout`. After: 5 of 5 (Windows, interpreter of the Rust seed).

`config/api/api_registry.sdn` and `scripts/check/rt_api_group_baseline.txt` still name both functions. They are generated
together from a Linux build and were not edited by hand.

## Same change: `file_size` in the test runner

`test_runner/test_runner_files.spl` called `file_size` without importing it. The interpreter, `simple check` and
`simple compile` of the Rust seed accept that, so there is no failing test on this host; the import was added.
