#!/usr/bin/env node
"use strict";
// Render the same pages in Electron and in the Simple web renderer (CPU and
// Vulkan) at fixed timestamps, compare pixels, and write a table.
//
//   node tools/pixel_compare/engine_equality_run.js [options]
//     --pages <dir>       directory with pages.json (default: the fixture ladder)
//     --html <dir>        instead: every *.html in dir, at t=0 (e.g. theme pages)
//     --size WxH          frame size for --html (default 1440x900)
//     --only a,b          page ids
//     --out <dir>         default build/engine_equality
//     --exe <file>        native build of render_jobs.spl (reads a job list)
//     --skip-electron     keep the captures already in <out>
//     --skip-simple       capture references only
//     --selftest
// Env: ELECTRON_BIN (required to capture); SIMPLE_VULKAN_PROVIDER_PATH and
// VK_DRIVER_FILES (backslashes) for Vulkan; SIMPLE_CAPPED_PS1 = memory-cap
// wrapper (-W -Label -CapGB -File), used for every Simple run when set.
//
// Exact equality is the only pass. RGB is compared, not alpha.
// A frame the CPU produced for a Vulkan request is reported as NOT-VULKAN.

const { spawnSync } = require("child_process");
const fs = require("fs");
const path = require("path");
const zlib = require("zlib");

const repo = path.resolve(__dirname, "../..");

// Output of render_jobs.spl: "ARGB8888 <w> <h>\n", then A,R,G,B bytes.
function readArgb(file) {
  const b = fs.readFileSync(file);
  const m = /^ARGB8888 (\d+) (\d+)\n/.exec(b.subarray(0, 40).toString("latin1"));
  if (!m) throw new Error("not an ARGB8888 file: " + file);
  const w = +m[1], h = +m[2], px = b.subarray(m[0].length);
  if (px.length !== w * h * 4) throw new Error("truncated ARGB file: " + file);
  const rgb = Buffer.alloc(w * h * 3);
  for (let i = 0; i < w * h; i++) px.copy(rgb, i * 3, i * 4 + 1, i * 4 + 4);
  return { w, h, rgb };
}

function readElectron(file) {
  const j = JSON.parse(fs.readFileSync(file, "utf8"));
  const rgb = Buffer.alloc(j.width * j.height * 3);
  if (j.pixels.length * 3 !== rgb.length) throw new Error("bad capture size: " + file);
  j.pixels.forEach((p, i) => { rgb[i * 3] = p >>> 16; rgb[i * 3 + 1] = p >>> 8; rgb[i * 3 + 2] = p; });
  return { w: j.width, h: j.height, rgb };
}

function colours(img) {
  const seen = new Set();
  for (let i = 0; i < img.rgb.length; i += 3) seen.add(img.rgb.readUIntBE(i, 3));
  return seen.size;
}

function compare(a, b) {
  if (a.w !== b.w || a.h !== b.h) throw new Error(`size ${a.w}x${a.h} vs ${b.w}x${b.h}`);
  let mismatches = 0, sum = 0, max = 0;
  let x0 = a.w, y0 = a.h, x1 = -1, y1 = -1;
  for (let i = 0; i < a.rgb.length; i += 3) {
    let worst = 0;
    for (let c = 0; c < 3; c++) {
      const d = Math.abs(a.rgb[i + c] - b.rgb[i + c]);
      sum += d;
      if (d > worst) worst = d;
    }
    if (!worst) continue;
    mismatches++;
    if (worst > max) max = worst;
    const x = (i / 3) % a.w, y = Math.floor(i / 3 / a.w);
    x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y);
  }
  return { mismatches, mean: sum / a.rgb.length, max, bbox: mismatches ? [x0, y0, x1, y1] : null };
}

function pngChunk(type, data) {
  const body = Buffer.concat([Buffer.from(type, "latin1"), data]);
  const out = Buffer.alloc(body.length + 8);
  out.writeUInt32BE(data.length, 0);
  body.copy(out, 4);
  out.writeUInt32BE(zlib.crc32(body), body.length + 4);
  return out;
}

// Panels side by side; the last one is |a-b| times 8 on black.
function writeSheet(file, panels, a, b) {
  const { w, h } = a;
  const diff = Buffer.alloc(a.rgb.length);
  for (let i = 0; i < diff.length; i++) diff[i] = Math.min(255, Math.abs(a.rgb[i] - b.rgb[i]) * 8);
  const all = [...panels, { w, h, rgb: diff }];
  const gap = 4;
  const W = all.length * (w + gap) - gap;
  const raw = Buffer.alloc((W * 3 + 1) * h, 0x80);
  for (let y = 0; y < h; y++) {
    raw[y * (W * 3 + 1)] = 0;
    all.forEach((p, k) => p.rgb.copy(raw, y * (W * 3 + 1) + 1 + k * (w + gap) * 3, y * w * 3, (y + 1) * w * 3));
  }
  const ihdr = Buffer.from([0, 0, 0, 0, 0, 0, 0, 0, 8, 2, 0, 0, 0]);
  ihdr.writeUInt32BE(W, 0);
  ihdr.writeUInt32BE(h, 4);
  fs.writeFileSync(file, Buffer.concat([Buffer.from("\x89PNG\r\n\x1a\n", "latin1"),
    pngChunk("IHDR", ihdr), pngChunk("IDAT", zlib.deflateSync(raw)), pngChunk("IEND", Buffer.alloc(0))]));
}

// One "ok ..." or "error ..." line per job; both carry the raw provenance.
function parseFrameLines(log) {
  const frames = {};
  for (const line of log.split(/\r?\n/)) {
    if (!/^(ok|error) page=/.test(line)) continue;
    const [head, device] = line.split(" device=");
    const f = { ok: line.startsWith("ok "), device: device || "" };
    const reason = / reason=(.*?)(?: size=|$)/.exec(head);
    if (reason) f.reason = reason[1];
    for (const m of head.replace(/ reason=.*?(?= size=|$)/, "").matchAll(/(\w+)=(\S*)/g)) f[m[1]] = m[2];
    frames[f.t] = f;
  }
  return frames;
}

// Why a frame is not a Vulkan frame, or "" when it is one.
function notVulkan(f) {
  if (!f) return "no frame";
  if (!f.ok) return f.reason || "job failed";
  if (f.resolved !== "vulkan") return "resolved=" + f.resolved;
  if (f.source !== "device_readback") return "source=" + f.source;
  if (!(Number(f.handle) > 0) || !(Number(f.identity) > 0)) return "no device handle";
  if (!(Number(f.submits) > 0)) return "no compute submit";
  if (f.material !== "none") return "material=" + f.material;
  if (f.degraded !== "false") return "degraded";
  return "";
}

function selftest() {
  const assert = require("assert");
  const img = (...px) => ({ w: px.length, h: 1, rgb: Buffer.from(px.flat()) });
  const a = img([255, 255, 255], [10, 20, 30]);
  assert.deepStrictEqual(compare(a, a), { mismatches: 0, mean: 0, max: 0, bbox: null });
  const r = compare(a, img([255, 255, 255], [13, 20, 24]));
  assert.strictEqual(r.mismatches, 1);
  assert.strictEqual(r.max, 6); // the largest single channel, not the channel sum
  assert.strictEqual(r.mean, 1.5);
  assert.deepStrictEqual(r.bbox, [1, 0, 1, 0]);
  assert.throws(() => compare(a, img([0, 0, 0])));
  assert.strictEqual(colours(img([1, 1, 1], [1, 1, 1])), 1);
  assert.strictEqual(colours(a), 2);
  const line = "ok page=p t=50 lane=vulkan scale=1 out=x uniform=false size=2x1 px=2 us=5 resolved=vulkan source=device_readback handle=3 identity=9 degraded=false material=none submits=4 device_type=cpu device=llvmpipe (LLVM 23, 256 bits)|vendor=1";
  const f = parseFrameLines(line)["50"];
  assert.strictEqual(f.device, "llvmpipe (LLVM 23, 256 bits)|vendor=1");
  assert.strictEqual(notVulkan(f), "");
  const bad = parseFrameLines("error page=p t=0 lane=vulkan scale=1 out=x reason=FALLBACK source=cpu_fallback kept=true size=2x1 px=2 us=5 resolved=software device=d")["0"];
  assert.strictEqual(notVulkan(bad), "FALLBACK source=cpu_fallback kept=true");
  assert.strictEqual(bad.resolved, "software");
  for (const [k, v] of [["resolved", "software"], ["source", "cpu_mirror"], ["handle", "0"], ["submits", "0"], ["material", "cpu-composited-material"], ["degraded", "true"], ["ok", false]]) {
    assert.notStrictEqual(notVulkan({ ...f, [k]: v }), "", k);
  }
  assert.notStrictEqual(notVulkan(undefined), "");
  console.log("engine_equality selftest: PASS");
}

function options(argv) {
  const o = { pages: path.join(repo, "test/fixtures/browser_engine/engine_equality"), out: path.join(repo, "build/engine_equality"), size: "1440x900" };
  for (let i = 0; i < argv.length; i++) {
    const k = argv[i].replace(/^--/, "");
    if (["skip-electron", "skip-simple", "selftest"].includes(k)) o[k] = true;
    else if (["pages", "html", "size", "only", "out", "exe"].includes(k) && i + 1 < argv.length) o[k] = argv[++i];
    else throw new Error("unknown or incomplete option: " + argv[i]);
  }
  return o;
}

function loadPages(o) {
  let list;
  if (o.html) {
    const [w, h] = o.size.split("x").map(Number);
    list = fs.readdirSync(o.html).filter(f => f.endsWith(".html")).sort()
      .map(f => ({ id: f.slice(0, -5), src: path.join(o.html, f), w, h, times: [0], mode: "static" }));
  } else {
    const m = JSON.parse(fs.readFileSync(path.join(o.pages, "pages.json"), "utf8"));
    list = m.pages.map(p => ({ mode: "static", w: m.width, h: m.height, ...p, src: path.join(o.pages, p.id + ".html") }));
  }
  const only = o.only && o.only.split(",");
  return only ? list.filter(p => only.includes(p.id)) : list;
}

function captureElectron(p, page, out) {
  const env = { ...process.env, ELECTRON_CAPTURE_HTML: page, ELECTRON_CAPTURE_WIDTH: String(p.w), ELECTRON_CAPTURE_HEIGHT: String(p.h),
    ELECTRON_CAPTURE_OUTPUT: path.join(out, "electron", p.id + ".json"), ELECTRON_CAPTURE_SEEK_MS: p.times.join(","), ELECTRON_CAPTURE_SETTLE_MS: "300" };
  delete env.ELECTRON_RUN_AS_NODE;
  const r = spawnSync(process.env.ELECTRON_BIN, [path.join(repo, "tools/electron-live-bitmap/capture_html_argb.js")], { env, encoding: "utf8", timeout: 120000 });
  if (r.status !== 0) throw new Error(`electron ${p.id}: ${r.error || r.status}\n${r.stdout}\n${r.stderr}`);
  const main = JSON.parse(fs.readFileSync(env.ELECTRON_CAPTURE_OUTPUT, "utf8"));
  if (main.nativeWidth !== p.w || main.nativeHeight !== p.h) throw new Error(`electron ${p.id}: native frame ${main.nativeWidth}x${main.nativeHeight}, want ${p.w}x${p.h}`);
}

function runSimple(p, page, backend, o) {
  const exe = o.exe;
  if (p.mode === "script") return { frames: {}, note: "page scripts are not run by render_jobs" };
  if (!exe || !fs.existsSync(exe)) return { frames: {}, note: "no renderer executable" };
  const label = `eq_${p.id}_${backend}`;
  const dir = path.join(o.out, "simple");
  const prefix = path.join(dir, `${p.id}_${backend}`).replace(/\\/g, "/");
  const job = path.join(dir, label + ".jobs").replace(/\\/g, "/");
  for (const t of p.times) fs.rmSync(`${prefix}_t${t}.argb`, { force: true });
  fs.writeFileSync(job, p.times.map(t => [page.replace(/\\/g, "/"), p.w, p.h, 1, t, backend, `${prefix}_t${t}.argb`].join("|") + "\n").join(""));
  const env = { ...process.env, SIMPLE_RENDER_JOBS: job };
  const wrap = process.env.SIMPLE_CAPPED_PS1;
  const r = wrap
    ? spawnSync("pwsh", ["-NoProfile", "-File", wrap, "-W", repo.replace(/\\/g, "/"), "-Label", label, "-CapGB", "8", "-File", path.resolve(exe), "-ArgLine", job, "-MaxSec", "600"], { env, encoding: "utf8" })
    : spawnSync(path.resolve(exe), [job], { cwd: repo, env, encoding: "utf8", timeout: 600000 });
  let log = r.stdout || "";
  const peak = /peakMB=(\d+)/.exec(log);
  const stop = /stop=(\S+)/.exec(log);
  if (wrap) log = fs.readFileSync(path.join(repo, "build/runs", label, "out.log"), "utf8") + "\n" + fs.readFileSync(path.join(repo, "build/runs", label, "err.log"), "utf8");
  fs.writeFileSync(path.join(dir, label + ".log"), log);
  const errors = log.split(/\r?\n/).filter(l => /^error|panic|fatal/i.test(l));
  return { frames: parseFrameLines(log), peakMB: peak ? Number(peak[1]) : 0, note: [stop && "stopped:" + stop[1], r.status ? "exit=" + r.status : "", errors[0]].filter(Boolean).join(" ") };
}

function main() {
  const o = options(process.argv.slice(2));
  if (o.selftest) return selftest();
  o.out = path.resolve(o.out);
  for (const d of ["pages", "electron", "simple", "sheets"]) fs.mkdirSync(path.join(o.out, d), { recursive: true });
  const runtime = fs.readFileSync(path.join(repo, "src/app/ui.electron/motion_runtime.js"), "utf8");
  const rows = [];
  for (const p of loadPages(o)) {
    // Both renderers get this one composed file.
    const page = path.join(o.out, "pages", p.id + ".html");
    fs.writeFileSync(page, fs.readFileSync(p.src, "utf8").replace("/*MOTION_RUNTIME*/", () => runtime));
    if (!o["skip-electron"]) captureElectron(p, page, o.out);
    const cpu = o["skip-simple"] ? null : runSimple(p, page, "cpu", o);
    const vk = o["skip-simple"] ? null : runSimple(p, page, "vulkan", o);
    for (const t of p.times) {
      const row = { page: p.id, t, notes: [] };
      rows.push(row);
      const ref = readElectron(path.join(o.out, "electron", `${p.id}_t${t}.json`));
      row.electronColours = colours(ref);
      const load = (lane, name) => {
        const file = path.join(o.out, "simple", `${p.id}_${name}_t${t}.argb`);
        if (!lane || !fs.existsSync(file)) return null;
        const img = readArgb(file);
        if (colours(img) < 2) { row.notes.push(`${name} EMPTY`); return null; }
        return img;
      };
      const c = load(cpu, "cpu");
      const v = load(vk, "vulkan");
      if (cpu) {
        row.cpuMs = cpu.frames[t] ? Number(cpu.frames[t].us) / 1000 : null;
        row.cpuPeakMB = cpu.peakMB;
        if (!c) row.notes.push("cpu: " + ((cpu.frames[t] && cpu.frames[t].reason) || cpu.note || "no frame"));
        else row.electronVsCpu = compare(ref, c);
      }
      if (vk) {
        const why = notVulkan(vk.frames[t]);
        row.vulkan = vk.frames[t] || null;
        row.vulkanPeakMB = vk.peakMB;
        if (why) row.notes.push(`NOT-VULKAN ${why} ${vk.note}`.trim());
        else if (v) {
          row.electronVsVulkan = compare(ref, v);
          if (c) row.cpuVsVulkan = compare(c, v);
        }
      }
      const shown = v || c;
      if (shown) writeSheet(path.join(o.out, "sheets", `${p.id}_t${t}.png`), [ref, c, v].filter(Boolean), ref, shown);
      else writeSheet(path.join(o.out, "sheets", `${p.id}_t${t}.png`), [ref], ref, ref);
    }
  }
  const n = d => d ? `${d.mismatches} / ${d.mean.toFixed(3)} / ${d.max}` : "-";
  const lines = ["| page | t ms | Electron colours | CPU vs Vulkan (px / mean / max) | Electron vs CPU | Electron vs Vulkan | CPU ms | peak MB cpu/vk | device | notes |", "|---|---|---|---|---|---|---|---|---|---|"];
  for (const r of rows) {
    const dev = r.vulkan ? `${r.vulkan.device.split("|")[0]} (${r.vulkan.device_type})` : "-";
    lines.push(`| ${r.page} | ${r.t} | ${r.electronColours} | ${n(r.cpuVsVulkan)} | ${n(r.electronVsCpu)} | ${n(r.electronVsVulkan)} | ${r.cpuMs == null ? "-" : r.cpuMs.toFixed(1)} | ${r.cpuPeakMB || "-"}/${r.vulkanPeakMB || "-"} | ${dev} | ${r.notes.join("; ")} |`);
  }
  fs.writeFileSync(path.join(o.out, "table.md"), lines.join("\n") + "\n");
  fs.writeFileSync(path.join(o.out, "results.json"), JSON.stringify(rows, null, 1));
  console.log(lines.join("\n"));
  const equal = rows.filter(r => r.electronVsVulkan && r.electronVsVulkan.mismatches === 0 && r.cpuVsVulkan && r.cpuVsVulkan.mismatches === 0).length;
  console.log(`equal_rows=${equal}/${rows.length}`);
  process.exitCode = equal === rows.length ? 0 : 1;
}

main();
