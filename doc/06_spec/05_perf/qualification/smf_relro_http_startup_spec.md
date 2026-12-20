# `.data.rel.ro*` SMF Relocation Promotion & HTTP Keep-Alive Startup Qualification

> Qualifies Wave 6 Lane `W6-A` (`.data.rel.ro*` SMF relocation promotion): 1. Pure-Simple SMF ELF parser (`smf_elf_parser.spl`) promotes `.data.rel.ro` and `.data.rel.ro.*` (`SHT_PROGBITS`) sections carrying relocations into the flattened Code buffer with `sh_addralign` padding and rebased relocation offsets, while keeping genuinely writable `.data*`, `.rodata.*`, and `.init_array` relocations fail-closed via `elf_relocated_unpromotable_non_code_section`. 2. End-to-end `--mode=smf` compilation and execution of a Simple module containing a trait-vtable dispatch table (which Cranelift/object-0.36.7 places in `.data.rel.ro.subsection` with `SHF_ALLOC | SHF_WRITE`), verifying relocation patching and live execution without `"relocation source section .data.rel.ro.subsection is not executable code"`. 3. Live loopback HTTP/1.1 keep-alive `.smf` cold startup (`< 500 ms`) and persistent connection serving (`Connection: keep-alive` followed by `Connection: close`) through a `.data.rel.ro.subsection`-dispatched server.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# `.data.rel.ro*` SMF Relocation Promotion & HTTP Keep-Alive Startup Qualification

Qualifies Wave 6 Lane `W6-A` (`.data.rel.ro*` SMF relocation promotion): 1. Pure-Simple SMF ELF parser (`smf_elf_parser.spl`) promotes `.data.rel.ro` and `.data.rel.ro.*` (`SHT_PROGBITS`) sections carrying relocations into the flattened Code buffer with `sh_addralign` padding and rebased relocation offsets, while keeping genuinely writable `.data*`, `.rodata.*`, and `.init_array` relocations fail-closed via `elf_relocated_unpromotable_non_code_section`. 2. End-to-end `--mode=smf` compilation and execution of a Simple module containing a trait-vtable dispatch table (which Cranelift/object-0.36.7 places in `.data.rel.ro.subsection` with `SHF_ALLOC | SHF_WRITE`), verifying relocation patching and live execution without `"relocation source section .data.rel.ro.subsection is not executable code"`. 3. Live loopback HTTP/1.1 keep-alive `.smf` cold startup (`< 500 ms`) and persistent connection serving (`Connection: keep-alive` followed by `Connection: close`) through a `.data.rel.ro.subsection`-dispatched server.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Requirements | REQ-PERF-W6A-001, REQ-PERF-W6A-002, REQ-PERF-W6A-003 |
| Source | `test/05_perf/qualification/smf_relro_http_startup_spec.spl` |
| Updated | 2026-12-07 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Qualifies Wave 6 Lane `W6-A` (`.data.rel.ro*` SMF relocation promotion):
1. Pure-Simple SMF ELF parser (`smf_elf_parser.spl`) promotes `.data.rel.ro` and `.data.rel.ro.*` (`SHT_PROGBITS`) sections carrying relocations into the flattened Code buffer with `sh_addralign` padding and rebased relocation offsets, while keeping genuinely writable `.data*`, `.rodata.*`, and `.init_array` relocations fail-closed via `elf_relocated_unpromotable_non_code_section`.
2. End-to-end `--mode=smf` compilation and execution of a Simple module containing a trait-vtable dispatch table (which Cranelift/object-0.36.7 places in `.data.rel.ro.subsection` with `SHF_ALLOC | SHF_WRITE`), verifying relocation patching and live execution without `"relocation source section .data.rel.ro.subsection is not executable code"`.
3. Live loopback HTTP/1.1 keep-alive `.smf` cold startup (`< 500 ms`) and persistent connection serving (`Connection: keep-alive` followed by `Connection: close`) through a `.data.rel.ro.subsection`-dispatched server.

## Syntax

```simple
val unpromotable = elf_relocated_unpromotable_non_code_section(obj_bytes)
expect(unpromotable).to_equal("")
```

## Scenarios

### W6-A .data.rel.ro* SMF Relocation Promotion & HTTP Startup Qualification

#### promotes relocated .data.rel.ro* with alignment while keeping writable .data* fail-closed

- Verify .data.rel.ro.subsection is promoted into aligned merged Code and rebased relocations
   - Expected: elf_relocated_non_code_section(relro_obj) equals `.data.rel.ro.subsection`
   - Expected: elf_relocated_unpromotable_non_code_section(relro_obj) equals ``
   - Expected: code.len() equals `17`
   - Expected: code[8] as i64 equals `0x11`
   - Expected: code[15] as i64 equals `0x88`
   - Expected: code[16] as i64 equals `0xC3`
   - Expected: relocs.len() equals `2`
   - Expected: relocs[0].offset equals `8`
   - Expected: relocs[0].addend equals `13`
   - Expected: relocs[1].offset equals `16`
- Verify plain .data.rel.ro is also promotable while .data.mutable, .rodata.str, and .init_array remain fail-closed


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-W6A-001
step("Verify .data.rel.ro.subsection is promoted into aligned merged Code and rebased relocations")
val relro_obj = _build_aligned_relro_elf()
expect(elf_relocated_non_code_section(relro_obj)).to_equal(".data.rel.ro.subsection")
expect(elf_relocated_unpromotable_non_code_section(relro_obj)).to_equal("")

val code = extract_code_from_object(relro_obj)
# 3 bytes (.text) + 5 alignment pad bytes + 8 bytes (.data.rel.ro.subsection) + 1 byte (.text.tail)
expect(code.len()).to_equal(17)
expect(code[8] as i64).to_equal(0x11)
expect(code[15] as i64).to_equal(0x88)
expect(code[16] as i64).to_equal(0xC3)

val relocs = extract_elf_relocations(relro_obj)
expect(relocs.len()).to_equal(2)
expect(relocs[0].offset).to_equal(8)
expect(relocs[0].addend).to_equal(13)
expect(relocs[1].offset).to_equal(16)

step("Verify plain .data.rel.ro is also promotable while .data.mutable, .rodata.str, and .init_array remain fail-closed")
expect(elf_relocated_unpromotable_non_code_section(
    _relocated_object(".data.rel.ro", 1, 3))).to_equal("")
expect(elf_relocated_unpromotable_non_code_section(
    _relocated_object(".data.mutable", 1, 3))).to_equal(".data.mutable")
expect(elf_relocated_unpromotable_non_code_section(
    _relocated_object(".rodata.str", 1, 2))).to_equal(".rodata.str")
expect(elf_relocated_unpromotable_non_code_section(
    _relocated_object(".init_array", 14, 3))).to_equal(".init_array")
```

</details>

#### compiles and executes a trait-vtable .data.rel.ro.subsection module in --mode=smf

- Compile trait-vtable program to .smf via --mode=smf
   - Expected: comp_code equals `0`
   - Expected: file_exists(smf_path) is true
   - Expected: comp_err does not contain `is not executable code`
- Execute compiled .smf and verify vtable-dispatched output
   - Expected: run_code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 41 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-W6A-002
val pid = getpid()
val src_path = "/tmp/w6a_qual_vtable_{pid}.spl"
val smf_path = "/tmp/w6a_qual_vtable_{pid}.smf"
val simple_bin = _resolve_simple_bin()

val src = "trait RouteHandler:\n" +
    "    fn handle(req: text) -> text\n" +
    "class OkRoute:\n" +
    "    tag: text\n" +
    "impl RouteHandler for OkRoute:\n" +
    "    fn handle(req: text) -> text:\n" +
    "        \"OK:\" + self.tag + \":\" + req\n" +
    "class ErrRoute:\n" +
    "    code: text\n" +
    "impl RouteHandler for ErrRoute:\n" +
    "    fn handle(req: text) -> text:\n" +
    "        \"ERR:\" + self.code + \":\" + req\n" +
    "fn run_dispatch(h: RouteHandler, req: text) -> text:\n" +
    "    h.handle(req)\n" +
    "fn main():\n" +
    "    val ok_h: RouteHandler = OkRoute(tag: \"health\")\n" +
    "    val err_h: RouteHandler = ErrRoute(code: \"404\")\n" +
    "    print run_dispatch(ok_h, \"ping\")\n" +
    "    print run_dispatch(err_h, \"miss\")\n"
expect(file_write(src_path, src)).to_equal(true)

step("Compile trait-vtable program to .smf via --mode=smf")
val (comp_out, comp_err, comp_code) = process_run_timeout(
    simple_bin, ["compile", src_path, "--mode=smf", "-o", smf_path], 60000)
expect(comp_code).to_equal(0)
expect(file_exists(smf_path)).to_equal(true)
expect(comp_err.contains("is not executable code")).to_equal(false)

step("Execute compiled .smf and verify vtable-dispatched output")
val (run_out, run_err, run_code) = process_run_timeout(simple_bin, [smf_path], 30000)
val _d1 = file_delete(src_path)
val _d2 = file_delete(smf_path)
expect(run_code).to_equal(0)
expect(run_out).to_contain("OK:health:ping")
expect(run_out).to_contain("ERR:404:miss")
```

</details>

#### serves persistent HTTP/1.1 keep-alive from a compiled .smf binary with fast cold startup

- Compile .data.rel.ro.subsection HTTP server to .smf
   - Expected: comp_code equals `0`
   - Expected: file_exists(smf_path) is true
- Launch .smf server and measure cold startup to first HTTP 200 + keep-alive reuse
   - Expected: spawn_code equals `0`
   - Expected: startup_ms < 500 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 117 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PERF-W6A-003
val pid = getpid()
val port = 47960 + (pid % 100)
val addr = "127.0.0.1:{port}"
val src_path = "/tmp/w6a_qual_http_{pid}.spl"
val smf_path = "/tmp/w6a_qual_http_{pid}.smf"
val log_path = "/tmp/w6a_qual_http_{pid}.log"
val simple_bin = _resolve_simple_bin()

val srv_src = "extern fn rt_io_tcp_bind(addr: text) -> i64\n" +
    "extern fn rt_io_tcp_accept_timeout(fd: i64, ms: i64) -> i64\n" +
    "extern fn rt_io_tcp_set_nodelay(fd: i64, nodelay: bool) -> bool\n" +
    "extern fn rt_io_tcp_read(fd: i64, size: i64) -> [u8]?\n" +
    "extern fn rt_io_tcp_write_text(fd: i64, data: text) -> i64\n" +
    "extern fn rt_io_tcp_close(fd: i64) -> bool\n" +
    "extern fn rt_thread_sleep(ms: i64)\n" +
    "trait HttpResponder:\n" +
    "    fn render() -> text\n" +
    "class KeepAliveResponder:\n" +
    "    body: text\n" +
    "impl HttpResponder for KeepAliveResponder:\n" +
    "    fn render() -> text:\n" +
    "        \"HTTP/1.1 200 OK\\r\\nContent-Length: 2\\r\\nConnection: keep-alive\\r\\n\\r\\n\" + self.body\n" +
    "class CloseResponder:\n" +
    "    body: text\n" +
    "impl HttpResponder for CloseResponder:\n" +
    "    fn render() -> text:\n" +
    "        \"HTTP/1.1 200 OK\\r\\nContent-Length: 2\\r\\nConnection: close\\r\\n\\r\\n\" + self.body\n" +
    "fn _dispatch(r: HttpResponder) -> text:\n" +
    "    r.render()\n" +
    "fn _has_close(bytes: [u8]) -> bool:\n" +
    "    val n = bytes.len()\n" +
    "    var i: i64 = 0\n" +
    "    while i + 4 < n:\n" +
    "        if bytes[i] == 99 and bytes[i + 1] == 108 and bytes[i + 2] == 111 and bytes[i + 3] == 115 and bytes[i + 4] == 101:\n" +
    "            return true\n" +
    "        i = i + 1\n" +
    "    false\n" +
    "fn main():\n" +
    "    val ka: HttpResponder = KeepAliveResponder(body: \"ok\")\n" +
    "    val cl: HttpResponder = CloseResponder(body: \"ok\")\n" +
    "    val lfd = rt_io_tcp_bind(\"{addr}\")\n" +
    "    if lfd < 0:\n" +
    "        return\n" +
    "    var cfd: i64 = -1\n" +
    "    var tries: i64 = 0\n" +
    "    while cfd < 0 and tries < 200:\n" +
    "        cfd = rt_io_tcp_accept_timeout(lfd, 25)\n" +
    "        tries = tries + 1\n" +
    "    if cfd >= 0:\n" +
    "        rt_io_tcp_set_nodelay(cfd, true)\n" +
    "        var reqs: i64 = 0\n" +
    "        var idle: i64 = 0\n" +
    "        while reqs < 8 and idle < 500:\n" +
    "            match rt_io_tcp_read(cfd, 4096):\n" +
    "                case Some(bytes):\n" +
    "                    if bytes.len() == 0:\n" +
    "                        break\n" +
    "                    idle = 0\n" +
    "                    reqs = reqs + 1\n" +
    "                    val is_close = _has_close(bytes)\n" +
    "                    val wire = if is_close: _dispatch(cl) else: _dispatch(ka)\n" +
    "                    rt_io_tcp_write_text(cfd, wire)\n" +
    "                    if is_close:\n" +
    "                        break\n" +
    "                case nil:\n" +
    "                    idle = idle + 1\n" +
    "                    rt_thread_sleep(2)\n" +
    "        rt_io_tcp_close(cfd)\n" +
    "    rt_io_tcp_close(lfd)\n"
expect(file_write(src_path, srv_src)).to_equal(true)

step("Compile .data.rel.ro.subsection HTTP server to .smf")
val (_co, _ce, comp_code) = process_run_timeout(
    simple_bin, ["compile", src_path, "--mode=smf", "-o", smf_path], 60000)
expect(comp_code).to_equal(0)
expect(file_exists(smf_path)).to_equal(true)

step("Launch .smf server and measure cold startup to first HTTP 200 + keep-alive reuse")
val t0 = current_time_ms()
val (_so, _se, spawn_code) = process_run_timeout(
    "sh", ["-c", "SIMPLE_LIB=src \"{simple_bin}\" \"{smf_path}\" >\"{log_path}\" 2>&1 &"], 5000)
expect(spawn_code).to_equal(0)

var r1 = ""
var r2 = ""
var startup_ms: i64 = 9999
var attempts: i64 = 0
while attempts < 200:
    attempts = attempts + 1
    match TcpStream.connect(addr):
        Err(_): thread_sleep(5)
        Ok(client):
            if client.write_text_status("GET /health HTTP/1.1\r\nHost: loopback\r\nConnection: keep-alive\r\n\r\n"):
                match client.read(4096):
                    Ok(b1):
                        if b1.len() > 0:
                            r1 = bytes_to_text(b1)
                            startup_ms = current_time_ms() - t0
                    Err(_): pass
            if client.write_text_status("GET /health HTTP/1.1\r\nHost: loopback\r\nConnection: close\r\n\r\n"):
                match client.read_text():
                    Ok(resp2): r2 = resp2
                    Err(_): pass
            val _cl = client.close()
            break

val _d1 = file_delete(src_path)
val _d2 = file_delete(smf_path)
val _d3 = file_delete(log_path)

expect(r1).to_contain("HTTP/1.1 200 OK")
expect(r1).to_contain("Connection: keep-alive")
expect(r1).to_contain("\r\n\r\nok")
expect(r2).to_contain("HTTP/1.1 200 OK")
expect(r2).to_contain("Connection: close")
expect(startup_ms < 500).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `REQ-PERF-W6A-001, REQ-PERF-W6A-002, REQ-PERF-W6A-003`


</details>
