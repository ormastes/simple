"use strict";
// Electron main: frame intervals in a shown window, at normal speed.
//
//   electron frames.js <out.json> [--runs 3] <page.html>...
//
// Per page: idle (120 frames), drag (the first .wm-window moved by its translate for 300 frames) and, when the page has
// a [data-h=dialog-trigger] button or a dialog can be mounted, dialog open (45 frames from the click). Reported per
// run: median, 95th percentile and longest interval, and the count of missed display intervals. Every wait has a
// deadline: a hidden or starved window draws about one frame per second, and a wait for N frames would look hung.
// The raster mode comes from app.getGPUFeatureStatus(), not from flags. Numbers from a busy host are an upper bound.
const { app, BrowserWindow } = require("electron");
const fs = require("fs");
const path = require("path");
app.commandLine.appendSwitch("force-color-profile", "srgb");
app.commandLine.appendSwitch("disable-renderer-backgrounding");
app.commandLine.appendSwitch("disable-background-timer-throttling");
app.commandLine.appendSwitch("disable-features", "CalculateNativeWinOcclusion");
app.on("window-all-closed", () => {});
const argv = process.argv.slice(2);
const RUNS = Number((i => i >= 0 ? argv[i + 1] : 3)(argv.indexOf("--runs")));
const outFile = (f => f && path.resolve(f))(argv.find(a => /\.json$/.test(a)));
const pages = argv.filter(a => /\.html$/.test(a)).map(a => path.resolve(a));
const sleep = ms => new Promise(r => setTimeout(r, ms));
const withDeadline = (p, ms, what) => Promise.race([p, sleep(ms).then(() => { throw new Error("deadline: " + what); })]);
const stats = s => {
  const d = []; for (let i = 1; i < s.length; i++) d.push(s[i] - s[i - 1]);
  const sorted = d.slice().sort((a, b) => a - b), interval = sorted[Math.floor(sorted.length / 2)] < 12 ? sorted[Math.floor(sorted.length / 2)] : 1000 / 60;
  const at = p => Math.round(sorted[Math.min(sorted.length - 1, Math.floor(p * sorted.length))] * 10) / 10;
  return { p50: at(0.5), p95: at(0.95), max: at(1), frames: d.length, missed: d.reduce((n, x) => n + Math.max(0, Math.round(x / (1000 / 60)) - 1), 0) };
};
const COLLECT = n => `new Promise(resolve => { const s = []; const tick = t => { s.push(t); if (s.length <= ${n}) requestAnimationFrame(tick); else resolve(s); }; requestAnimationFrame(tick); })`;
const DRAG = `new Promise(resolve => { const w = document.querySelector(".wm-window"); const s = []; let i = 0;
  const tick = t => { s.push(t); w.style.translate = Math.round(90 * Math.sin(i / 20)) + "px " + Math.round(40 * Math.sin(i / 31)) + "px"; if (++i <= 300) requestAnimationFrame(tick); else { w.style.translate = ""; resolve(s); } };
  requestAnimationFrame(tick); })`;
const OPEN = `(() => { const t = document.querySelector("[data-h=dialog-trigger]"); if (t) { t.click(); return true; }
  const o = document.createElement("div"); o.className = "widget-dialog-overlay"; o.setAttribute("data-frames", "1"); o.style.cssText = "display:flex;align-items:center;justify-content:center";
  o.innerHTML = '<div class="widget-dialog" style="width:420px"><div class="dialog-title">Delete release notes?</div><div class="dialog-content"><p>This cannot be undone.</p><button type="button" class="widget-button primary">Delete</button></div></div>';
  (document.getElementById("wm-desktop") || document.body).appendChild(o); window.dispatchEvent(new Event("simple-render")); return true; })()`;
const CLOSE = `(() => { for (const o of document.querySelectorAll(".widget-dialog-overlay")) o.remove(); return true; })()`;

async function main() {
  await app.whenReady();
  const win = new BrowserWindow({ x: 0, y: 0, width: 1440, height: 900, useContentSize: true, frame: false, show: true, webPreferences: { backgroundThrottling: false } });
  const js = (code, ms, what) => withDeadline(win.webContents.executeJavaScript(code), ms || 20000, what || "script");
  const gpu = app.getGPUFeatureStatus();
  const report = { raster: gpu.rasterization, compositing: gpu.gpu_compositing, electron: process.versions.electron, runs: RUNS, pages: [] };
  console.log(`raster ${gpu.rasterization}, compositing ${gpu.gpu_compositing}`);
  for (const page of pages) {
    const row = { page: path.basename(page), idle: [], drag: [], dialog: [] };
    try {
      await withDeadline(win.loadFile(page), 30000, "load");
      await js("document.fonts.ready.then(() => true)");
      await sleep(1200);
      for (let r = 0; r < RUNS; r++) {
        row.idle.push(stats(await js(COLLECT(120), 30000, "idle")));
        row.drag.push(stats(await js(DRAG, 60000, "drag")));
        await sleep(200);
        const frames = js(COLLECT(45), 30000, "dialog");
        await js(OPEN);
        row.dialog.push(stats(await frames));
        await sleep(500);
        await js(CLOSE);
        await sleep(300);
      }
    } catch (e) { row.error = String(e.message || e); }
    report.pages.push(row);
    const f = k => row[k].map(s => `${s.p50}/${s.p95}/${s.max} missed ${s.missed}`).join(" | ");
    console.log(`${row.page}${row.error ? " ERROR " + row.error : ""}\n  idle   ${f("idle")}\n  drag   ${f("drag")}\n  dialog ${f("dialog")}`);
  }
  if (outFile) fs.writeFileSync(outFile, JSON.stringify(report, null, 1));
  app.exit(0);
}
main().catch(e => { console.error(e); app.exit(1); });
