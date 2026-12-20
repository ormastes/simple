# WebGPU Queue Upload Focused Evidence

> Focused split of the WebGPU `device.queue.writeBuffer` and exported `WebAssembly.Memory` upload scenarios from `webgpu_js_wasm_simple_spec.spl`, proving single-script nested Promise settlement (`requestAdapter().then(...).then(...)`) and destination buffer write clamping with exact byte-length and checksum invariants.

<!-- sdn-diagram:id=webgpu_queue_upload_spec.arch -->
<details class="sdn-source">
<summary>SDN source</summary>

```sdn id=webgpu_queue_upload_spec.arch hash=sha256:auto render=ascii
@layout dag
@direction LR

webgpu_queue_upload_spec -> std.gc_async_mut.web.browser_session
webgpu_queue_upload_spec -> std.js.types.js_types
```

</details>

<details class="sdn-ascii" open>
<summary>Diagram</summary>

```ascii generated-from=webgpu_queue_upload_spec.arch hash=sha256:auto
# run: simple md-diagram-update
```

</details>
<!-- sdn-diagram:end -->

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# WebGPU Queue Upload Focused Evidence

Focused system evidence for `BrowserSession` WebGPU queue uploads from exported `WebAssembly.Memory` buffers, covering both a nested single-script `requestAdapter().then(a => a.requestDevice()).then(d => ...)` microtask drain and an explicit 3-byte slice upload.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | `REQ-SSPEC-SYSTEM` |
| Plan | `doc/03_plan/platform/webgpu_js_wasm_simple.md` |
| Design | `doc/05_design/browser_wasm_webgpu_infra.md` |
| Research | `doc/01_research/local/browser_wasm_webgpu_infra.md` |
| Source | `test/03_system/app/browser/feature/webgpu_queue_upload_spec.spl` |
| Updated | 2026-12-19 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`webgpu_queue_upload_spec.spl` provides a fast, self-contained verification target (< 15 s) for the WebGPU queue upload lane without executing the full 127-case `webgpu_js_wasm_simple_spec.spl` suite:

1. **Nested Promise chain settlement + full WASM memory clamping:** Within one `BrowserSession.eval_script` evaluation, `navigator.gpu.requestAdapter().then(a => a.requestDevice()).then(d => ...)` instantiates a WASM module that writes bytes `[12, 13, 14]` to linear memory (`65536` bytes), creates an 8-byte `GPUBuffer`, and uploads `source` at offset `4`. Because only `8 - 4 = 4` destination bytes remain (`[12, 13, 14, 0]`), `d.queue.lastWriteByteLength` clamps to `4` and `d.queue.lastWriteChecksum` equals `12 + 13 + 14 + 0 = 39`.
2. **Explicit 3-byte WASM memory slice upload:** Separate `requestAdapter` and `requestDevice` steps followed by `device.queue.writeBuffer(target, 4, source, 0, 3)` record `target.writeCount == 1`, `target.lastWriteOffset == 4`, `target.lastWriteByteLength == 3`, `target.lastWriteChecksum == 39`, and destination bytes `12,13,14` at indices `4..6`.

## Scenarios

### WebGPU queue upload focused evidence

#### settles a nested requestAdapter -> requestDevice Promise chain in one script

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("settles a nested requestAdapter -> requestDevice Promise chain in one script")
var session = BrowserSession.new()
session.open_html("https://example.com/webgpu-nested.html", "<html><body>nested</body></html>")
val nested_script = "var device = null; var upload = ''; navigator.gpu.requestAdapter().then(function(a) {{ return a.requestDevice(); }}).then(function(d) {{ device = d; var i = new WebAssembly.Instance(new WebAssembly.Module('" + WASM_STORE_12_13_14 + "'), {{ webgpu: {{ writeBuffer: function(p, l) {{ return l; }} }} }}); i.exports.run(); var source = new Uint8Array(i.exports.memory.buffer); var target = d.createBuffer({{size: 8, usage: 8}}); d.queue.writeBuffer(target, 4, source); upload = d.queue.writeCount + ':' + d.queue.lastWriteBufferOffset + ':' + d.queue.lastWriteByteLength + ':' + d.queue.lastWriteChecksum + ':' + source.length + ':' + target[4] + ',' + target[5] + ',' + target[6]; }}); 'queued'"
val queued = _eval_text(session, nested_script)
expect(queued).to_equal("queued")
expect(_eval_text(session, "(device !== null) + '|' + upload")).to_equal("true|1:4:4:39:65536:12,13,14")
expect(_eval_text(session, "device.queue.lastWriteByteLength")).to_equal("4")
expect(_eval_text(session, "device.queue.lastWriteChecksum")).to_equal("39")
```

</details>

#### uploads a 3-byte WASM memory slice with offset and checksum evidence

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("uploads a 3-byte WASM memory slice with offset and checksum evidence")
var session = BrowserSession.new()
session.open_html("https://example.com/webgpu-slice.html", "<html><body>slice</body></html>")
expect(_eval_text(session, "var adapter = null; var device = null; navigator.gpu.requestAdapter().then(function(a) {{ adapter = a; }}); 'a'")).to_equal("a")
expect(_eval_text(session, "adapter.requestDevice().then(function(d) {{ device = d; }}); 'd'")).to_equal("d")
val script = "var i = new WebAssembly.Instance(new WebAssembly.Module('" + WASM_STORE_12_13_14 + "'), {{ webgpu: {{ writeBuffer: function(p, l) {{ return l; }} }} }}); var source = new Uint8Array(i.exports.memory.buffer); var target = device.createBuffer({{size: 8, usage: 8}}); i.exports.run(); device.queue.writeBuffer(target, 4, source, 0, 3); target.writeCount + ':' + target.lastWriteOffset + ':' + target.lastWriteByteLength + ':' + target.lastWriteChecksum + ':' + target[4] + ',' + target[5] + ',' + target[6]"
expect(_eval_text(session, script)).to_equal("1:4:3:39:12,13,14")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |

## Related Documentation

- **Broad System Spec:** `test/03_system/app/browser/feature/webgpu_js_wasm_simple_spec.spl`
- **Unit Clamp Spec:** `test/01_unit/lib/common/web/webgpu_queue_write_clamp_spec.spl`
- **Plan:** `doc/03_plan/platform/webgpu_js_wasm_simple.md`
- **Design:** `doc/05_design/browser_wasm_webgpu_infra.md`
- **Research:** `doc/01_research/local/browser_wasm_webgpu_infra.md`

</details>
