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
//      SCRIPT_SNAPSHOT_EXE = native build of script_snapshot_jobs.spl, for script pages.
//      RENDER_JOBS_BUILD_NOTE labels the table and every sheet (e.g. a local link aid).
//
// Exact equality is the only pass. RGB is compared with Chromium; our own frames
// must also be fully opaque and the same each time they are drawn in one process.
// Text: our glyphs are drawn like Chromium's on Linux; Chromium on Windows uses
// DirectWrite. LINUX_REFERENCE_DIR = the folder set up by linux_reference_fetch.shs:
// whole pages are then compared with Electron on Linux (WSL), and the Windows
// picture is only shown beside it. Without it the reference is Windows, the text
// areas are reported apart ("different rasteriser") and a page with text is never
// equal as a whole. LINUX_REFERENCE_CAPTURE = linux_reference_capture.shs,
// LINUX_REFERENCE_DISTRO = the WSL distribution (default ubuntu-p2).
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
  let clear = 0; // px that are not fully opaque; a page picture has none
  for (let i = 0; i < w * h; i++) { px.copy(rgb, i * 3, i * 4 + 1, i * 4 + 4); if (px[i * 4] !== 255) clear++; }
  return { w, h, rgb, clear };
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
  let mismatches = 0, over2 = 0, sum = 0, max = 0;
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
    if (worst > 2) over2++;
    if (worst > max) max = worst;
    const x = (i / 3) % a.w, y = Math.floor(i / 3 / a.w);
    x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y);
  }
  return { mismatches, over2, mean: sum / a.rgb.length, max, bbox: mismatches ? [x0, y0, x1, y1] : null };
}

const TEXT_PAD = 2; // px around a text box: hinting and LCD filtering reach outside it

// Compares the pixels outside and inside the text boxes separately. Both exact.
function compareApart(a, b, rects) {
  const text = new Uint8Array(a.w * a.h);
  for (const [x0, y0, x1, y1] of rects) {
    for (let y = Math.max(0, Math.floor(y0) - TEXT_PAD); y < Math.min(a.h, Math.ceil(y1) + TEXT_PAD); y++) {
      text.fill(1, y * a.w + Math.min(a.w, Math.max(0, Math.floor(x0) - TEXT_PAD)), y * a.w + Math.max(0, Math.min(a.w, Math.ceil(x1) + TEXT_PAD)));
    }
  }
  const keep = want => {
    const rgb = Buffer.from(b.rgb);
    for (let i = 0; i < text.length; i++) if (text[i] !== want) a.rgb.copy(rgb, i * 3, i * 3, i * 3 + 3);
    return compare(a, { w: b.w, h: b.h, rgb });
  };
  let area = 0;
  for (const v of text) area += v;
  return { outside: keep(0), inside: keep(1), textShare: area / text.length };
}

// "equal" needs the whole frame equal and no text drawn by another rasteriser.
function verdict(whole, apart, hasText, otherRasteriser) {
  if (!whole) return "no frame";
  if (hasText && otherRasteriser) return apart.outside.mismatches ? "different" : "equal outside text; text: different rasteriser";
  return whole.mismatches ? "different" : "equal";
}

function pngChunk(type, data) {
  const body = Buffer.concat([Buffer.from(type, "latin1"), data]);
  const out = Buffer.alloc(body.length + 8);
  out.writeUInt32BE(data.length, 0);
  body.copy(out, 4);
  out.writeUInt32BE(zlib.crc32(body), body.length + 4);
  return out;
}

// The build note goes into the file name (short) and into the PNG (whole).
const buildNote = process.env.RENDER_JOBS_BUILD_NOTE || "";
const noteTag = buildNote ? "__" + buildNote.replace(/[^A-Za-z0-9]+/g, "-").slice(0, 100).replace(/-$/, "") : "";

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
    pngChunk("IHDR", ihdr), ...(buildNote ? [pngChunk("tEXt", Buffer.from("Comment\0" + buildNote, "latin1"))] : []), pngChunk("IDAT", zlib.deflateSync(raw)), pngChunk("IEND", Buffer.alloc(0))]));
}

// One "ok ..." or "error ..." line per job; both carry the raw provenance.
function parseFrameLines(log) {
  const frames = {};
  let submitsBefore = 0; // the program prints a running total; a frame needs its own submit
  for (const line of log.split(/\r?\n/)) {
    if (!/^(ok|error) page=/.test(line)) continue;
    const [head, device] = line.split(" device=");
    const f = { ok: line.startsWith("ok "), device: device || "" };
    const reason = / reason=(.*?)(?: size=|$)/.exec(head);
    if (reason) f.reason = reason[1];
    for (const m of head.replace(/ reason=.*?(?= size=|$)/, "").matchAll(/(\w+)=(\S*)/g)) f[m[1]] = m[2];
    if (f.lane === "vulkan" && f.submits !== undefined) {
      f.newSubmits = Number(f.submits) - submitsBefore;
      submitsBefore = Number(f.submits);
    }
    // Further drawings of the same page in the same process (see runSimple).
    if (/_again\d+\.argb$/.test(f.out || "")) { if (frames[f.t]) frames[f.t].again.push(f); } else frames[f.t] = Object.assign(f, { again: [] });
  }
  return frames;
}

const errorLines = log => log.split(/\r?\n/).filter(l => /^error|panic|fatal|LINK TRAP/i.test(l));

// Why a frame is not a Vulkan frame, or "" when it is one.
function notVulkan(f) {
  if (!f) return "no frame";
  if (!f.ok) return f.reason || "job failed";
  if (f.resolved !== "vulkan") return "resolved=" + f.resolved;
  if (f.source !== "device_readback") return "source=" + f.source;
  if (!(Number(f.handle) > 0) || !(Number(f.identity) > 0)) return "no device handle";
  if (!(f.newSubmits > 0)) return "no compute submit";
  if (!["none", "vulkan-device-composited-material"].includes(f.material)) return "material=" + f.material;
  if (f.degraded !== "false") return "degraded";
  return "";
}

// A feature the engine says it left out of the frame (not_applied=round-clip), or "".
// Such a frame is never a pass, whatever its pixels are.
function notSupported(f) {
  const v = (f && f.not_applied) || "";
  return v ? "not supported: " + v.replace(/-/g, " ") : "";
}

// Every drawing of a page in one process must give the same bytes, alpha
// included. "" when it does, else what differs. Both files are ARGB8888.
function notRepeatable(first, again) {
  if (!first || !again) return "NOT-REPEATABLE a repeated frame is missing";
  if (first.length !== again.length) return "NOT-REPEATABLE another size";
  let px = 0;
  for (let i = first.indexOf(10) + 1; i < first.length; i += 4) if (first.readUInt32BE(i) !== again.readUInt32BE(i)) px++;
  return px ? `NOT-REPEATABLE ${px} px differ between two drawings` : "";
}

// File name endings of one page's drawings: 2, or "draws" from pages.json. Pages
// with overlapping glyphs take 10, because a race does not show every time.
const suffixes = p => Array.from({ length: p.draws || 2 }, (_, i) => i ? "_again" + i : "");
// A snapshot program that only copies the page would show every time as time 0.
// "" when at least one snapshot differs from the page that went in.
const scriptNotRun = (page, snapshots) => {
  const flat = s => s.replace(/\r\n/g, "\n");
  return snapshots.every(s => flat(s) === flat(page)) ? "page script not run: every snapshot equals the input page" : "";
};
const notOpaque = img => img.clear ? `NOT-OPAQUE ${img.clear} px` : "";

function selftest() {
  const same0 = () => ({ mismatches: 0, over2: 0, mean: 0, max: 0, bbox: null });
  const assert = require("assert");
  const img = (...px) => ({ w: px.length, h: 1, rgb: Buffer.from(px.flat()) });
  const a = img([255, 255, 255], [10, 20, 30]);
  assert.deepStrictEqual(compare(a, a), { mismatches: 0, over2: 0, mean: 0, max: 0, bbox: null });
  const r = compare(a, img([255, 255, 255], [13, 20, 24]));
  assert.strictEqual(r.mismatches, 1);
  assert.strictEqual(r.over2, 1);
  assert.strictEqual(compare(a, img([253, 255, 255], [10, 20, 30])).over2, 0);
  assert.strictEqual(r.max, 6); // the largest single channel, not the channel sum
  assert.strictEqual(r.mean, 1.5);
  assert.deepStrictEqual(r.bbox, [1, 0, 1, 0]);
  assert.throws(() => compare(a, img([0, 0, 0])));
  assert.strictEqual(colours(img([1, 1, 1], [1, 1, 1])), 1);
  assert.strictEqual(colours(a), 2);
  const line = "ok page=p t=50 lane=vulkan scale=1 out=x uniform=false size=2x1 px=2 us=5 resolved=vulkan source=device_readback handle=3 identity=9 degraded=false material=none submits=4 device_type=cpu device=llvmpipe (LLVM 23, 256 bits)|vendor=1";
  const split = compareApart({ w: 9, h: 1, rgb: Buffer.alloc(27) }, { w: 9, h: 1, rgb: Buffer.alloc(27, 1) }, [[3.5, 0, 4.5, 1]]);
  assert.strictEqual(split.inside.mismatches, 6); // px 1 to 6: the box, rounded out, and 2 px around it
  assert.strictEqual(split.outside.mismatches, 3);
  assert.strictEqual(compareApart(a, a, [[-50, -50, -40, -40], [90, 90, 99, 99]]).textShare, 0);
  const apart = { outside: same0(), inside: r };
  assert.strictEqual(verdict(same0(), apart, false, true), "equal");
  assert.strictEqual(verdict(r, { outside: r }, false, true), "different");
  assert.strictEqual(verdict(r, apart, true, true), "equal outside text; text: different rasteriser");
  assert.notStrictEqual(verdict(same0(), { outside: same0(), inside: same0() }, true, true), "equal"); // never the whole page
  assert.strictEqual(verdict(r, { outside: r }, true, true), "different");
  assert.strictEqual(verdict(same0(), apart, true, false), "equal");
  assert.strictEqual(verdict(null, null, false, true), "no frame");
  assert.strictEqual(wslPath("C:\\a b\\c.html"), "/mnt/c/a b/c.html");
  const f = parseFrameLines(line)["50"];
  assert.strictEqual(f.device, "llvmpipe (LLVM 23, 256 bits)|vendor=1");
  assert.strictEqual(notVulkan(f), "");
  const bad = parseFrameLines("error page=p t=0 lane=vulkan scale=1 out=x reason=FALLBACK source=cpu_fallback kept=true size=2x1 px=2 us=5 resolved=software device=d")["0"];
  assert.strictEqual(notVulkan(bad), "FALLBACK source=cpu_fallback kept=true");
  assert.strictEqual(bad.resolved, "software");
  for (const [k, v] of [["resolved", "software"], ["source", "cpu_mirror"], ["handle", "0"], ["newSubmits", 0], ["material", "cpu-composited-material"], ["degraded", "true"], ["ok", false]]) {
    assert.notStrictEqual(notVulkan({ ...f, [k]: v }), "", k);
  }
  assert.notStrictEqual(notVulkan(undefined), "");
  assert.strictEqual(notVulkan({ ...f, material: "vulkan-device-composited-material" }), "");
  assert.notStrictEqual(notVulkan({ ...f, material: "directx-device-composited-material" }), "");
  assert.strictEqual(notSupported(f), ""); // a build without the key
  assert.strictEqual(notSupported(parseFrameLines(line.replace(" submits=", " not_applied= submits="))["50"]), "");
  const clip = parseFrameLines(line.replace(" submits=", " not_applied=round-clip not applied submits="))["50"];
  assert.strictEqual(notSupported(clip), "not supported: round clip");
  assert.strictEqual(clip.submits, "4");
  const same = compare(a, a);
  assert.strictEqual(chooseReference(false, same, same), "live");
  assert.strictEqual(chooseReference(true, same, same), "static");
  assert.strictEqual(chooseReference(false, r, same), "unproven");
  assert.strictEqual(chooseReference(false, same, r), "unproven");
  const one = compare(a, img([255, 255, 254], [10, 20, 30])), two2 = compare(a, img([255, 255, 253], [10, 20, 30]));
  assert.strictEqual(chooseReference(false, same, one), "live");
  assert.strictEqual(chooseReference(false, same, two2), "unproven");
  assert.strictEqual(chooseReference(false, one, same), "unproven");
  const two = parseFrameLines(line + "\n" + line.replace("t=50", "t=90"));
  assert.strictEqual(notVulkan(two["50"]), "");
  assert.strictEqual(notVulkan(two["90"]), "no compute submit"); // total unchanged since t=50
  assert.strictEqual(modeOf({ rasterization: "disabled_software", gpu_compositing: "disabled_software" }), "software");
  assert.strictEqual(modeOf({ rasterization: "enabled", gpu_compositing: "enabled" }), "gpu");
  assert.match(modeOf({ rasterization: "disabled_software", gpu_compositing: "enabled" }), /^mixed/);
  assert.match(modeOf(undefined), /^mixed/);
  assert.strictEqual(textSetting([0xffffffff, 0xff808080]), "greyscale");
  assert.strictEqual(textSetting([0xffffffff, 0xff80a0c0]), "LCD");
  assert.strictEqual(textSetting([0xffffffff]), "");
  const good = { mode: "software", electron: "v1", scale: 1, text: "LCD", page: "x", untouched: true, platform: "win32", textBoxes: true };
  assert.strictEqual(badReference(good, "software", "x"), "");
  for (const k of Object.keys(good)) assert.match(badReference({ ...good, [k]: "" }, "software", "x"), new RegExp("lacks " + k));
  assert.match(badReference(null, "software", "x"), /no reference/);
  assert.match(badReference({ ...good, mode: "gpu" }, "software", "x"), /is gpu/);
  assert.match(badReference(good, "software", "y"), /another version/);
  const drawn = parseFrameLines(line.replace("out=x", "out=x_t50.argb") + "\n" + line.replace("out=x", "out=x_t50_again1.argb").replace("submits=4", "submits=5"))["50"];
  assert.strictEqual(drawn.out, "x_t50.argb");
  assert.strictEqual(notVulkan(drawn), "");
  assert.strictEqual(notVulkan(drawn.again[0]), "");
  assert.deepStrictEqual(suffixes({}), ["", "_again1"]);
  assert.strictEqual(suffixes({ draws: 10 }).length, 10);
  const raw = (...v) => Buffer.concat([Buffer.from("ARGB8888 2 1\n"), Buffer.from(v)]);
  const one1 = raw(255, 1, 2, 3, 255, 4, 5, 6);
  assert.strictEqual(notRepeatable(one1, raw(255, 1, 2, 3, 255, 4, 5, 6)), "");
  assert.match(notRepeatable(one1, raw(255, 1, 2, 3, 255, 4, 5, 7)), /1 px/);
  assert.match(notRepeatable(one1, raw(38, 1, 2, 3, 255, 4, 5, 6)), /1 px/); // alpha only
  assert.match(notRepeatable(one1, null), /repeated frame is missing/);
  assert.strictEqual(scriptNotRun("<p>", ["<p>", "<p style=x>"]), "");
  assert.match(scriptNotRun("<p>", ["<p>", "<p>"]), /not run/);
  assert.match(scriptNotRun("<p>\n", ["<p>\r\n"]), /not run/);
  const tmp = path.join(require("os").tmpdir(), `engine_equality_selftest_${process.pid}.argb`);
  fs.writeFileSync(tmp, raw(255, 1, 2, 3, 38, 4, 5, 6));
  assert.strictEqual(notOpaque(readArgb(tmp)), "NOT-OPAQUE 1 px");
  fs.writeFileSync(tmp, one1);
  assert.strictEqual(notOpaque(readArgb(tmp)), "");
  fs.rmSync(tmp);
  assert.deepStrictEqual(errorLines("begin\r\nLINK TRAP: rt_x called\r\nok"), ["LINK TRAP: rt_x called"]);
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
      .map(f => ({ id: f.slice(0, -5), src: path.join(o.html, f), w, h, times: [0, REST_MS], rest: REST_MS, mode: "static" }));
  } else {
    const m = JSON.parse(fs.readFileSync(path.join(o.pages, "pages.json"), "utf8"));
    list = m.pages.map(p => ({ mode: "static", w: m.width, h: m.height, ...p, src: path.join(o.pages, p.id + ".html") }));
  }
  const only = o.only && o.only.split(",");
  return only ? list.filter(p => only.includes(p.id)) : list;
}

// Chromium paints differently with software and with GPU raster. The software
// frames are the reference, because they do not depend on the graphics card.
// The mode comes from app.getGPUFeatureStatus(), not from the flags.
const REF_DIR = { software: "electron", gpu: "electron_gpu", linux: "electron_linux" };
const wslPath = f => path.resolve(f).replace(/\\/g, "/").replace(/^([A-Za-z]):/, (_, d) => "/mnt/" + d.toLowerCase());
// Opacity 0.2 of #336699 on white is exactly #d6e0eb; a frame that is a few
// ms late is not.
const SEEK_PROBE = '<!DOCTYPE html><html><head><style>body{margin:0;background:#fff}@keyframes f{from{opacity:0.2}to{opacity:1}}div{width:160px;height:40px;background:#336699;animation:f 1000ms linear forwards}</style></head><body><div></div></body></html>';
const TEXT_PROBE = '<!DOCTYPE html><html><body style="margin:0;background:#fff"><div style="font:16px Arial;color:#000">Illi mm WW</div></body></html>';
const sha256 = file => require("crypto").createHash("sha256").update(fs.readFileSync(file)).digest("hex");

function modeOf(status) {
  const raster = String((status || {}).rasterization), comp = String((status || {}).gpu_compositing);
  if (raster.startsWith("disabled") && comp.startsWith("disabled")) return "software";
  if (raster.startsWith("enabled") && comp.startsWith("enabled")) return "gpu";
  return `mixed(rasterization=${raster}, gpu_compositing=${comp})`;
}

// Black text on white: coloured edge pixels mean LCD text.
function textSetting(pixels) {
  const v = [...pixels].map(p => p & 0xffffff);
  if (v.every(p => p === 0xffffff)) return "";
  return v.some(p => (p >> 16) !== ((p >> 8) & 255) || (p & 255) !== ((p >> 8) & 255)) ? "LCD" : "greyscale";
}

// "" when the reference record names everything needed to repeat the capture.
function badReference(ref, mode, pageSha) {
  if (!ref) return "no reference record";
  const missing = ["mode", "electron", "scale", "text", "page", "untouched", "platform", "textBoxes"].filter(k => !ref[k]);
  if (missing.length) return "reference record lacks " + missing.join(", ");
  if (ref.mode !== mode) return `reference is ${ref.mode}, want ${mode}`;
  if (ref.page !== pageSha) return "reference was captured from another version of the page";
  return "";
}

// Same capture script and output files, run by Electron inside WSL.
function linuxOnce(html, w, h, times, output, withStatic) {
  const script = process.env.LINUX_REFERENCE_CAPTURE || path.join(repo, "tools/electron-live-bitmap/linux_reference_capture.shs");
  if (path.basename(output, ".json") !== path.basename(html, ".html")) throw new Error("the Linux capture names its output after the page: " + output);
  return spawnSync("wsl", ["-d", process.env.LINUX_REFERENCE_DISTRO || "ubuntu-p2", "--", "env", "REF_SEEK_MS=" + (times.join(",") || "0"), "ELECTRON_CAPTURE_STATIC_EQUIVALENT=" + (withStatic ? "1" : ""),
    "sh", wslPath(script), wslPath(process.env.LINUX_REFERENCE_DIR), String(w), String(h), wslPath(path.dirname(output)), wslPath(html)], { encoding: "utf8", timeout: 120000 });
}

function electronOnce(mode, html, w, h, times, output, withStatic) {
  const proof = output.replace(/\.json$/, ".proof.json");
  for (const f of [proof, output, ...times.flatMap(t => ["", "_static"].map(x => output.replace(/\.json$/, `_t${t}${x}.json`)))]) fs.rmSync(f, { force: true });
  const env = { ...process.env, ELECTRON_CAPTURE_HTML: html, ELECTRON_CAPTURE_WIDTH: String(w), ELECTRON_CAPTURE_HEIGHT: String(h),
    ELECTRON_CAPTURE_OUTPUT: output, ELECTRON_CAPTURE_SEEK_MS: times.join(","), ELECTRON_CAPTURE_SETTLE_MS: "300", ELECTRON_CAPTURE_EVENT_PROOF: "0", ELECTRON_CAPTURE_STATIC_EQUIVALENT: withStatic ? "1" : "", ELECTRON_CAPTURE_PROOF_PATH: proof };
  delete env.ELECTRON_RUN_AS_NODE;
  const args = ["--user-data-dir=" + path.resolve(path.dirname(output), "profile")].concat(mode === "software" ? ["--disable-gpu"] : [], path.join(repo, "tools/electron-live-bitmap/capture_html_argb.js"));
  const r = mode === "linux" ? linuxOnce(html, w, h, times, output, withStatic) : spawnSync(process.env.ELECTRON_BIN, args, { env, encoding: "utf8", timeout: 120000 });
  if (r.status !== 0) throw new Error(`electron ${html}: ${r.error || r.status}\n${r.stdout}\n${r.stderr}`);
  const main = JSON.parse(fs.readFileSync(output, "utf8"));
  // The capture script forces device scale 1; a native frame of another size means it did not hold.
  if (main.nativeWidth !== w || main.nativeHeight !== h) throw new Error(`electron ${html}: native frame ${main.nativeWidth}x${main.nativeHeight}, want ${w}x${h}`);
  const facts = JSON.parse(fs.readFileSync(proof, "utf8"));
  if (facts["event proof acted"] !== "no" || !facts.page_state_unchanged) throw new Error(`electron ${html}: the capture script changed the page (event proof acted: ${facts["event proof acted"]}, state unchanged: ${facts.page_state_unchanged})`);
  const gpu = ((facts.gpu_info || {}).auxAttributes || {}).glRenderer || "";
  return { mode: modeOf(facts.gpu_feature_status), gpu, scale: main.nativeWidth / w, pixels: main.pixels };
}

// Which Chromium picture is the reference at one time. While a scale or rotation
// runs, the live frame depends on earlier frames; then it is Chromium's drawing
// of the same state (static). Otherwise the live frame, when it repeats exactly and
// is at most 1 level from the static one. This only selects the reference picture:
// the comparison with it stays exact, and the table shows the difference.
function chooseReference(turning, liveTwice, liveVsStatic) {
  if (turning) return "static";
  return liveTwice.mismatches === 0 && liveVsStatic.max <= 1 ? "live" : "unproven";
}

const REST_MS = 1000; // --html pages: 0 ms is the start of motion, this one the page at rest (checked)
const captureSetup = {};
function captureElectron(p, page, out, mode) {
  const dir = path.join(out, REF_DIR[mode]);
  if (!captureSetup[mode]) {
    const probe = path.join(dir, "text_probe.html");
    fs.writeFileSync(probe, TEXT_PROBE);
    const seen = electronOnce(mode, probe, 160, 40, [], path.join(dir, "text_probe.json"));
    const seekPage = path.join(dir, "seek_probe.html");
    fs.writeFileSync(seekPage, SEEK_PROBE);
    electronOnce(mode, seekPage, 160, 40, [0], path.join(dir, "seek_probe.json"));
    const at0 = readElectron(path.join(dir, "seek_probe_t0.json")).rgb.toString("hex", 0, 3);
    if (at0 !== "d6e0eb") throw new Error(`electron ${mode}: the seek to 0 ms gave ${at0}, want d6e0eb (stale frame)`);
    const version = mode === "linux" ? "v" + fs.readFileSync(path.join(process.env.LINUX_REFERENCE_DIR, "electron/version"), "utf8").trim().replace(/^v/, "")
      : spawnSync(process.env.ELECTRON_BIN, ["--version"], { encoding: "utf8" }).stdout.trim();
    captureSetup[mode] = { electron: version, text: textSetting(seen.pixels) };
  }
  const record = path.join(dir, p.id + ".ref.json");
  fs.rmSync(record, { force: true });
  const shot = electronOnce(mode, page, p.w, p.h, p.times, path.join(dir, p.id + ".json"), mode !== "gpu");
  if (p.rest) {
    const moving = JSON.parse(fs.readFileSync(path.join(dir, `${p.id}_t${p.rest}.json`), "utf8")).unfinishedAnimations;
    if (moving !== 0) throw new Error(`electron ${p.id}: ${moving} finite animations unfinished at ${p.rest} ms, the page is not at rest`);
  }
  let frames;
  if (mode !== "gpu") {
    fs.mkdirSync(path.join(dir, "again"), { recursive: true });
    electronOnce(mode, page, p.w, p.h, p.times, path.join(dir, "again", p.id + ".json"));
    frames = {};
    for (const t of p.times) {
      const file = x => path.join(dir, `${p.id}${x}.json`);
      const live = readElectron(file("_t" + t));
      const liveTwice = compare(live, readElectron(path.join(dir, "again", `${p.id}_t${t}.json`)));
      const liveVsStatic = compare(live, readElectron(file(`_t${t}_static`)));
      const { turning } = JSON.parse(fs.readFileSync(file("_t" + t), "utf8"));
      frames[t] = { reference: chooseReference(turning, liveTwice, liveVsStatic), turning, liveTwice, liveVsStatic };
    }
  }
  fs.writeFileSync(record, JSON.stringify({ mode: shot.mode, gpu: shot.gpu, scale: shot.scale, untouched: true, platform: mode === "linux" ? "linux" : process.platform, textBoxes: true, ...captureSetup[mode], page: sha256(page), frames }, null, 1));
}

function reference(out, mode, p, page) {
  const file = path.join(out, REF_DIR[mode], p.id + ".ref.json");
  const ref = fs.existsSync(file) ? JSON.parse(fs.readFileSync(file, "utf8")) : null;
  return { ref, bad: badReference(ref, mode === "gpu" ? "gpu" : "software", sha256(page)) };
}

// Runs one native program on a job list, under the memory cap when there is one.
function runJobs(exe, label, job, variable, dir) {
  const env = { ...process.env, [variable]: job };
  const wrap = process.env.SIMPLE_CAPPED_PS1;
  const r = wrap
    ? spawnSync("pwsh", ["-NoProfile", "-File", wrap, "-W", repo.replace(/\\/g, "/"), "-Label", label, "-CapGB", "8", "-File", path.resolve(exe), "-ArgLine", job, "-MaxSec", "600"], { env, encoding: "utf8" })
    : spawnSync(path.resolve(exe), [job], { cwd: repo, env, encoding: "utf8", timeout: 600000 });
  let log = r.stdout || "";
  const peak = /peakMB=(\d+)/.exec(log);
  const stop = /stop=(\S+)/.exec(log);
  if (wrap) log = fs.readFileSync(path.join(repo, "build/runs", label, "out.log"), "utf8") + "\n" + fs.readFileSync(path.join(repo, "build/runs", label, "err.log"), "utf8");
  fs.writeFileSync(path.join(dir, label + ".log"), log);
  return { log, peakMB: peak ? Number(peak[1]) : 0, note: [stop && "stopped:" + stop[1], r.status ? "exit=" + r.status : "", errorLines(log)[0]].filter(Boolean).join(" ") };
}

// Script pages: script_snapshot_jobs.spl runs the page script in the Simple
// engine and writes the document at each timestamp; render_jobs renders that.
function snapshotPage(p, page, o) {
  if (!o.snapshots) o.snapshots = {};
  if (o.snapshots[p.id]) return o.snapshots[p.id];
  const exe = process.env.SCRIPT_SNAPSHOT_EXE;
  if (!exe || !fs.existsSync(exe)) return { note: "no script snapshot executable" };
  const dir = path.join(o.out, "simple");
  const pages = {};
  for (const t of p.times) {
    pages[t] = path.join(dir, `${p.id}_t${t}.html`).replace(/\\/g, "/");
    fs.rmSync(pages[t], { force: true });
  }
  const job = path.join(dir, `snap_${p.id}.jobs`).replace(/\\/g, "/");
  fs.writeFileSync(job, p.times.map(t => [page.replace(/\\/g, "/"), t, pages[t]].join("|") + "\n").join(""));
  const r = runJobs(exe, "eq_snap_" + p.id, job, "SIMPLE_SNAPSHOT_JOBS", dir);
  const missing = p.times.filter(t => !fs.existsSync(pages[t]));
  const read = f => fs.readFileSync(f, "utf8");
  const note = missing.length ? `script snapshot failed at t=${missing.join(",")} ${r.note}`.trim() : scriptNotRun(read(page), Object.values(pages).map(read));
  return (o.snapshots[p.id] = { pages, note });
}

function runSimple(p, page, backend, o) {
  if (!o.exe || !fs.existsSync(o.exe)) return { frames: {}, note: "no renderer executable" };
  const label = `eq_${p.id}_${backend}`;
  const dir = path.join(o.out, "simple");
  const prefix = path.join(dir, `${p.id}_${backend}`).replace(/\\/g, "/");
  const job = path.join(dir, label + ".jobs").replace(/\\/g, "/");
  for (const t of p.times) for (const x of suffixes(p)) fs.rmSync(`${prefix}_t${t}${x}.argb`, { force: true });
  let source = () => page.replace(/\\/g, "/");
  if (p.mode === "script") {
    const snap = snapshotPage(p, page, o);
    if (snap.note) return { frames: {}, note: snap.note };
    source = t => snap.pages[t];
  }
  fs.writeFileSync(job, p.times.flatMap(t => suffixes(p).map(x => [source(t), p.w, p.h, 1, t, backend, `${prefix}_t${t}${x}.argb`].join("|") + "\n")).join(""));
  const r = runJobs(o.exe, label, job, "SIMPLE_RENDER_JOBS", dir);
  return { frames: parseFrameLines(r.log), peakMB: r.peakMB, note: r.note };
}

const apartCells = (r, d, v) => d ? `${n(d.outside)} | ${r.hasText ? `${n(d.inside)} (${(d.textShare * 100).toFixed(1)} % of the frame)` : "no text"} | ${v}` : "- | - | -";
const n = d => d ? `${d.mismatches} / ${d.over2} / ${d.mean.toFixed(3)} / ${d.max}` : "-";

function main() {
  const o = options(process.argv.slice(2));
  if (o.selftest) return selftest();
  o.out = path.resolve(o.out);
  for (const d of ["pages", "electron", "electron_gpu", "electron_linux", "simple", "sheets"]) fs.mkdirSync(path.join(o.out, d), { recursive: true });
  const runtime = fs.readFileSync(path.join(repo, "src/app/ui.electron/motion_runtime.js"), "utf8");
  const main = process.env.LINUX_REFERENCE_DIR ? "linux" : "software"; // which Chromium is the reference
  const rows = [];
  const setups = new Set();
  for (const p of loadPages(o)) {
    // Both renderers get this one composed file.
    const page = path.join(o.out, "pages", p.id + ".html");
    fs.writeFileSync(page, fs.readFileSync(p.src, "utf8").replace("/*MOTION_RUNTIME*/", () => runtime));
    if (!o["skip-electron"]) for (const mode of [...new Set([main, "software", "gpu"])]) captureElectron(p, page, o.out, mode);
    const soft = reference(o.out, main, p, page);
    const windows = reference(o.out, "software", p, page);
    for (const r of [soft, windows]) if (r.bad) throw new Error(`refused reference of ${p.id}: ${r.bad}; capture it again without --skip-electron`);
    const gpu = reference(o.out, "gpu", p, page);
    for (const r of new Set([soft.ref, ...(main === "linux" ? [windows.ref] : []), gpu.bad ? null : gpu.ref])) if (r) setups.add(`${r.mode} raster on ${r.platform}${r === soft.ref ? " (reference)" : " (for information)"}, Electron ${r.electron}, scale ${r.scale}, text ${r.text}, renderer ${r.gpu}`);
    const cpu = o["skip-simple"] ? null : runSimple(p, page, "cpu", o);
    const vk = o["skip-simple"] ? null : runSimple(p, page, "vulkan", o);
    for (const t of p.times) {
      const row = { page: p.id, t, notes: [] };
      rows.push(row);
      const live = readElectron(path.join(o.out, REF_DIR[main], `${p.id}_t${t}.json`));
      const winLive = readElectron(path.join(o.out, "electron", `${p.id}_t${t}.json`));
      if (main === "linux") row.windowsVsReference = compare(live, winLive);
      const chosen = (soft.ref.frames || {})[t];
      if (!chosen) throw new Error(`refused reference of ${p.id}: no proof for t=${t}; capture it again without --skip-electron`);
      const ref = chosen.reference === "static" ? readElectron(path.join(o.out, REF_DIR[main], `${p.id}_t${t}_static.json`)) : live;
      Object.assign(row, chosen);
      if (chosen.reference === "unproven") row.notes.push(`REFERENCE-UNPROVEN live twice ${n(chosen.liveTwice)}, live vs static ${n(chosen.liveVsStatic)}`);
      const { textRects } = JSON.parse(fs.readFileSync(path.join(o.out, "electron", `${p.id}_t${t}.json`), "utf8"));
      if (!Array.isArray(textRects)) throw new Error(`refused reference of ${p.id}: no text boxes for t=${t}; capture it again without --skip-electron`);
      const otherRasteriser = soft.ref.platform !== "linux";
      row.hasText = textRects.length > 0;
      row.electronColours = colours(ref);
      if (gpu.bad) row.notes.push("no Chromium GPU frame: " + gpu.bad);
      else row.gpuVsSoftware = compare(winLive, readElectron(path.join(o.out, "electron_gpu", `${p.id}_t${t}.json`)));
      const load = (lane, name) => {
        const file = path.join(o.out, "simple", `${p.id}_${name}_t${t}.argb`);
        if (!lane || !fs.existsSync(file)) return null;
        const img = readArgb(file);
        if (colours(img) < 2) { row.notes.push(`${name} EMPTY`); return null; }
        return img;
      };
      const flawed = (name, img) => notOpaque(img) || repeat(name);
      const repeat = name => {
        const [first, ...rest] = suffixes(p).map(x => path.join(o.out, "simple", `${p.id}_${name}_t${t}${x}.argb`)).map(f => fs.existsSync(f) ? fs.readFileSync(f) : null);
        const lane = name === "vulkan" && vk.frames[t].again.map(notVulkan).find(Boolean);
        const why = lane ? "NOT-VULKAN in a repeated drawing: " + lane : rest.map(b => notRepeatable(first, b)).find(Boolean) || "";
        if (why) row.notes.push(`${name} ${why}`);
        return why;
      };
      const c = load(cpu, "cpu");
      const v = load(vk, "vulkan");
      if (cpu) {
        row.cpuMs = cpu.frames[t] ? Number(cpu.frames[t].us) / 1000 : null;
        row.cpuPeakMB = cpu.peakMB;
        if (!c) row.notes.push("cpu: " + ((cpu.frames[t] && cpu.frames[t].reason) || cpu.note || "no frame"));
        else {
          row.electronVsCpu = compare(ref, c);
          row.cpuApart = compareApart(ref, c, textRects);
          row.cpuVerdict = notSupported(cpu.frames[t]) || flawed("cpu", c) || verdict(row.electronVsCpu, row.cpuApart, row.hasText, otherRasteriser);
        }
      }
      if (vk) {
        const why = notVulkan(vk.frames[t]);
        row.vulkan = vk.frames[t] || null;
        row.vulkanPeakMB = vk.peakMB;
        if (why) row.notes.push(`NOT-VULKAN ${why} ${vk.note}`.trim());
        else if (v) {
          row.electronVsVulkan = compare(ref, v);
          row.vulkanApart = compareApart(ref, v, textRects);
          row.vulkanVerdict = notSupported(vk.frames[t]) || flawed("vulkan", v) || verdict(row.electronVsVulkan, row.vulkanApart, row.hasText, otherRasteriser);
          if (c) row.cpuVsVulkan = compare(c, v);
        }
      }
      const shown = v || c;
      if (shown) writeSheet(path.join(o.out, "sheets", `${p.id}_t${t}${noteTag}.png`), [ref, c, v].filter(Boolean), ref, shown);
      else writeSheet(path.join(o.out, "sheets", `${p.id}_t${t}${noteTag}.png`), [ref], ref, ref);
    }
  }
  const lines = ["| page | t ms | reference | Electron colours | live Electron vs static | live Linux vs live Windows (information) | Chromium GPU vs software (px / px over 2 levels / mean / max) | CPU vs Vulkan | reference vs CPU: whole frame | CPU: outside text | CPU: text areas | CPU verdict | reference vs Vulkan: whole frame | Vulkan: outside text | Vulkan: text areas | Vulkan verdict | CPU ms | peak MB cpu/vk | device | notes |", "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"];
  lines.unshift(...[...setups].map(s => "- Chromium " + s), "");
  lines.unshift("Differences are: px / px over 2 levels / mean / max. Reference `live` = the paused Electron page. Reference `static` = Chromium's drawing of the same state (a scale or rotation is running); a match there is not equality with the running Electron animation.", "");
  if (buildNote) lines.unshift("**" + buildNote + "**", "");
  for (const r of rows) {
    const dev = r.vulkan ? `${r.vulkan.device.split("|")[0]} (${r.vulkan.device_type}), ${r.vulkan.newSubmits == null ? "no" : r.vulkan.newSubmits} submits` : "-";
    lines.push(`| ${r.page} | ${r.t} | ${r.reference} | ${r.electronColours} | ${n(r.liveVsStatic)} | ${n(r.windowsVsReference)} | ${n(r.gpuVsSoftware)} | ${n(r.cpuVsVulkan)} | ${n(r.electronVsCpu)} | ${apartCells(r, r.cpuApart, r.cpuVerdict)} | ${n(r.electronVsVulkan)} | ${apartCells(r, r.vulkanApart, r.vulkanVerdict)} | ${r.cpuMs == null ? "-" : r.cpuMs.toFixed(1)} | ${r.cpuPeakMB || "-"}/${r.vulkanPeakMB || "-"} | ${dev} | ${r.notes.join("; ")} |`);
  }
  fs.writeFileSync(path.join(o.out, "table.md"), lines.join("\n") + "\n");
  fs.writeFileSync(path.join(o.out, "results.json"), JSON.stringify({ build: buildNote, chromium: [...setups], rows }, null, 1));
  console.log(lines.join("\n"));
  const laneSame = r => r.reference !== "unproven" && r.cpuVsVulkan && r.cpuVsVulkan.mismatches === 0;
  const equal = rows.filter(r => laneSame(r) && r.vulkanVerdict === "equal").length;
  const apart = rows.filter(r => laneSame(r) && /^equal outside text/.test(r.vulkanVerdict)).length;
  console.log(`equal_rows=${equal}/${rows.length} equal_outside_text_only=${apart} cpu_equal=${rows.filter(r => r.reference !== "unproven" && r.cpuVerdict === "equal").length} rows_with_text=${rows.filter(r => r.hasText).length}`);
  process.exitCode = equal === rows.length ? 0 : 1;
}

main();
