"use strict";
// Electron main: contrast of every text run of a page over the worst backdrop.
//
//   electron contrast_sweep.js <out.json> [--mode desktop|canvas|framed] [--backdrop <colour>] <page.html>...
//
// The theme is read from the file name (liquid_dark, liquid_light, glass_dark, glass_light).
//   desktop  the page is a desktop with windows: everything behind the surfaces becomes white for a dark theme and
//            black for a light one. This is the rule of the brief: a shell that lets the desktop through has to carry
//            its text over any desktop.
//   canvas   an application page as it is: the canvas is the theme's own and stays.
//   framed   the same page moved into a window (title strip and body) over the worst backdrop, the way the window
//            manager shows an application.
// Each page is captured at rest without glyph fill. The value of a run is the contrast of its computed text colour
// (times the opacity of its ancestors) against the pixels behind it, at the 5th percentile, so one bright pixel of a
// rim does not decide and a bright band does. "glyph" is the same from the rendered glyph cores, as a cross-check: it
// reads lower on thin text, because antialiased strokes never reach the full colour. A run needs 4.5, from 24 px 3.
// Disabled runs are listed apart. A control that crosses the inner edge of its window is reported as OUTSIDE.
const { app, BrowserWindow } = require("electron");
const fs = require("fs");
const path = require("path");
app.commandLine.appendSwitch("force-color-profile", "srgb");
app.commandLine.appendSwitch("disable-renderer-backgrounding");
app.commandLine.appendSwitch("disable-background-timer-throttling");
app.on("window-all-closed", () => {});
const args = process.argv.filter(a => /\.(json|html)$/.test(a) && !/contrast_sweep\.js$/.test(a));
const MODE = (i => i >= 0 ? process.argv[i + 1] : "desktop")(process.argv.indexOf("--mode"));
// --backdrop <css colour>: use this colour behind the surfaces instead of the worst one (for a check on a given desktop).
const BACKDROP = (i => i >= 0 ? process.argv[i + 1] : "")(process.argv.indexOf("--backdrop"));
const outFile = (f => f && path.resolve(f))(args.find(a => /\.json$/.test(a)));
const pages = args.filter(a => /\.html$/.test(a)).map(a => path.resolve(a));
const sleep = ms => new Promise(r => setTimeout(r, ms));
const lin = v => { const s = v / 255; return s <= 0.04045 ? s / 12.92 : Math.pow((s + 0.055) / 1.055, 2.4); };
const lum = (b, i) => 0.2126 * lin(b[i + 2]) + 0.7152 * lin(b[i + 1]) + 0.0722 * lin(b[i]);
const ratio = (a, b) => (Math.max(a, b) + 0.05) / (Math.min(a, b) + 0.05);

const RUNS = `(() => {
  const out = [];
  const name = el => { const o = el.closest("[id]:not(#app):not(#root):not(#cols):not([id^=col_]):not(#wm-desktop)"); const c = (typeof el.className === "string" ? el.className : "").split(" ").filter(Boolean).slice(0, 2).join("."); return (o ? "#" + o.id + " " : "") + el.tagName.toLowerCase() + (c ? "." + c : ""); };
  const push = (el, r0, sample, kind) => {
    // Only what is drawn: cut the run by every clipping ancestor, then keep the band the glyph bodies occupy
    // (the middle half of the line box), so a highlight along the top edge of a button does not count as "behind".
    let l = r0.left, t = r0.top + r0.height * 0.25, rt = r0.right, bt = r0.bottom - r0.height * 0.25;
    for (let e = el.parentElement; e && e !== document.documentElement; e = e.parentElement) {
      const o = getComputedStyle(e); if (o.overflowX === "visible" && o.overflowY === "visible") continue;
      const c = e.getBoundingClientRect(); l = Math.max(l, c.left); t = Math.max(t, c.top); rt = Math.min(rt, c.right); bt = Math.min(bt, c.bottom);
    }
    if (rt - l < 3 || bt - t < 3) return;
    const r = new DOMRect(l, t, rt - l, bt - t);
    const cx = r.left + Math.min(r.width / 2, 20), cy = r.top + r.height / 2;
    if (cy < 0 || cy >= innerHeight || cx < 0 || cx >= innerWidth) return;
    const hit = document.elementFromPoint(cx, cy);
    if (hit && !el.contains(hit) && !hit.contains(el)) return;
    const cs = getComputedStyle(el);
    if (cs.visibility === "hidden" || Number(cs.opacity) === 0) return;
    let alpha = 1; for (let e = el; e && e.nodeType === 1; e = e.parentElement) alpha *= Number(getComputedStyle(e).opacity);
    const pcs = kind === "placeholder" ? getComputedStyle(el, "::placeholder") : cs;
    const fill = pcs.webkitTextFillColor && pcs.webkitTextFillColor !== "currentcolor" ? pcs.webkitTextFillColor : pcs.color;
    const m = /rgba?\\(([^)]+)\\)/.exec(fill); const c = m ? m[1].split(/[ ,\\/]+/).map(Number) : [0, 0, 0, 1];
    if (kind === "placeholder") alpha *= Number(pcs.opacity || 1);
    out.push({ rgb: [c[0], c[1], c[2]], alpha: alpha * (c.length > 3 ? c[3] : 1), where: name(el), text: sample.trim().slice(0, 32), kind, disabled: !!el.closest("[disabled], .disabled, [aria-disabled=true]"), x: Math.max(0, Math.floor(r.left)), y: Math.max(0, Math.floor(r.top)), w: Math.ceil(r.width), h: Math.ceil(r.height), px: parseFloat(cs.fontSize) });
  };
  const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
  while (walker.nextNode()) {
    const n = walker.currentNode, el = n.parentElement;
    if (!n.textContent.trim() || !el || /^(SCRIPT|STYLE|OPTION|TEXTAREA|TITLE)$/.test(el.tagName)) continue;
    const range = document.createRange(); range.selectNodeContents(n);
    for (const r of range.getClientRects()) push(el, r, n.textContent, "text");
  }
  for (const el of document.querySelectorAll("input:not([type=checkbox]):not([type=radio]):not([type=range]), textarea, select")) {
    const sample = el.value || el.placeholder || (el.selectedOptions && el.selectedOptions[0] && el.selectedOptions[0].textContent) || "";
    if (!sample) continue;
    const r = el.getBoundingClientRect();
    push(el, new DOMRect(r.left + 6, r.top + 4, r.width - 30, r.height - 8), sample, el.value ? "value" : (el.placeholder ? "placeholder" : "value"));
  }
  return out;
})()`;

async function main() {
  await app.whenReady();
  const win = new BrowserWindow({ width: 1440, height: 900, useContentSize: true, enableLargerThanScreen: true, frame: false, show: false, webPreferences: { offscreen: true, backgroundThrottling: false } });
  const js = code => win.webContents.executeJavaScript(code);
  const frames = () => js("new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => r(true))))");
  const shot = async () => { await frames(); await sleep(120); const img = await win.webContents.capturePage(); const s = img.getSize(); return { w: s.width, h: s.height, b: img.toBitmap() }; };
  const report = [];
  let skipped = 0;
  for (const page of pages) {
    const theme = (/(liquid_dark|liquid_light|glass_dark|glass_light)/.exec(path.basename(page)) || [])[1];
    if (!theme) { console.error("no theme in the name: " + page); skipped++; continue; }
    const backdrop = BACKDROP || (/dark/.test(theme) ? "#ffffff" : "#000000");
    win.setContentSize(1440, 900);
    await win.loadFile(page);
    await js("document.fonts.ready.then(() => true)");
    await sleep(1000);
    const still = "*, *::before, *::after { transition: none !important; animation: none !important; caret-color: transparent !important; }";
    const worst = `html, body, #wm-desktop, .wm-desktop { background: ${backdrop} !important; background-image: none !important; } body::before, body::after, #wm-desktop::before, #wm-desktop::after { display: none !important; }`;
    if (MODE === "framed") await js(`(() => { const app = document.getElementById("app"); const d = document.createElement("div"); d.id = "wm-desktop";
      d.innerHTML = '<div class="wm-window focused" style="position: relative !important; inset: auto !important; display: flex; flex-direction: column; margin: 24px; width: auto; height: auto;"><div class="wm-titlebar"><span class="wm-title">Theme Gallery</span><div class="wm-traffic-lights"><button class="wm-btn-minimize"></button><button class="wm-btn-maximize"></button><button class="wm-btn-close"></button></div></div><div class="wm-body" style="display: flex; flex-direction: column; gap: 12px;"></div></div>';
      document.body.appendChild(d); const body = d.querySelector(".wm-body"); while (app.firstChild) body.appendChild(app.firstChild); app.remove(); return true; })()`);
    const css = still + (MODE === "canvas" ? "" : worst);
    await js(`(() => { const s = document.createElement("style"); s.textContent = ${JSON.stringify(css)}; document.head.appendChild(s); return true; })()`);
    const height = Math.min(6000, Math.max(900, await js("Math.ceil(Math.max(document.documentElement.scrollHeight, document.body.scrollHeight))")));
    win.setContentSize(1440, height);
    await sleep(250);
    // No control may cross the inner edge of its window (4 px inside the frame), unless a scroller clips it.
    const outside = await js(`(() => { const out = [];
      for (const w of document.querySelectorAll(".wm-window")) { const f = w.getBoundingClientRect();
        for (const el of w.querySelectorAll("button, input, select, textarea, .widget-switch, .widget-checkbox, .widget-radio, .widget-status-chip, .widget-segmented-control, .widget-progress")) {
          const r = el.getBoundingClientRect(); if (!r.width || !r.height) continue;
          // Inside a clipping box (the window body, a list) the control must not be cut at the sides.
          let clip = null; for (let e = el.parentElement; e && e !== w; e = e.parentElement) { const o = getComputedStyle(e); if (o.overflowX !== "visible" || o.overflowY !== "visible") { clip = e; break; } }
          if (clip) { const c = clip.getBoundingClientRect(); if (r.left < c.left - 0.5 || r.right > c.right + 0.5) out.push((el.id ? "#" + el.id : el.tagName.toLowerCase() + "." + String(el.className).split(" ")[0]) + " in #" + w.id + ": cut at the side of " + (clip.id ? "#" + clip.id : "." + String(clip.className).split(" ")[0])); continue; }
          if (r.left < f.left + 4 - 0.5 || r.right > f.right - 4 + 0.5 || r.top < f.top + 4 - 0.5 || r.bottom > f.bottom - 4 + 0.5) out.push((el.id ? "#" + el.id : el.tagName.toLowerCase() + "." + String(el.className).split(" ")[0]) + " in #" + w.id + ": " + Math.round(r.left - f.left) + ".." + Math.round(f.right - r.right) + " px from the left/right frame"); } }
      return out; })()`);
    const runs = await js(RUNS);
    const a = await shot();
    await js(`(() => { const s = document.createElement("style"); s.id = "notext"; s.textContent = "*, *::before, *::after, ::placeholder { -webkit-text-fill-color: transparent !important; text-shadow: none !important; }"; document.head.appendChild(s); return true; })()`);
    const b = await shot();
    const rows = [], unmeasured = [];
    for (const run of runs) {
      const d = [];
      for (let y = run.y; y < Math.min(run.y + run.h, a.h); y++) for (let x = run.x; x < Math.min(run.x + run.w, a.w); x++) {
        const i = (y * a.w + x) * 4;
        const diff = Math.abs(a.b[i] - b.b[i]) + Math.abs(a.b[i + 1] - b.b[i + 1]) + Math.abs(a.b[i + 2] - b.b[i + 2]);
        if (diff > 12) d.push([diff, ratio(lum(a.b, i), lum(b.b, i))]);
      }
      // The computed colour over each pixel behind the run.
      const behind = [];
      for (let y = run.y; y < Math.min(run.y + run.h, b.h); y++) for (let x = run.x; x < Math.min(run.x + run.w, b.w); x++) {
        const i = (y * b.w + x) * 4, al = Math.min(1, run.alpha);
        const fg = 0.2126 * lin(run.rgb[0] * al + b.b[i + 2] * (1 - al)) + 0.7152 * lin(run.rgb[1] * al + b.b[i + 1] * (1 - al)) + 0.0722 * lin(run.rgb[2] * al + b.b[i] * (1 - al));
        behind.push(ratio(fg, lum(b.b, i)));
      }
      if (!behind.length) { unmeasured.push(`${run.where} [${run.text}]`); continue; }
      behind.sort((p, q) => p - q);
      const value = Math.round(behind[Math.floor(behind.length * 0.05)] * 100) / 100;
      d.sort((p, q) => q[0] - p[0]);
      const core = d.slice(0, Math.max(8, Math.floor(d.length * 0.2))).map(p => p[1]).sort((p, q) => p - q);
      const glyph = d.length < 8 ? null : Math.round(core[Math.floor(core.length / 2)] * 100) / 100;
      rows.push({ value, glyph, need: run.px >= 24 ? 3 : 4.5, where: run.where, text: run.text, kind: run.kind, disabled: run.disabled, px: run.px });
    }
    const live = rows.filter(r => !r.disabled);
    const low = live.filter(r => r.value < r.need).sort((p, q) => p.value - q.value);
    const min = live.reduce((m, r) => Math.min(m, r.value), 99);
    report.push({ page: path.basename(page), mode: MODE, theme, backdrop: MODE === "canvas" ? "own canvas" : backdrop, runs: rows.length, unmeasured, min, low, outside, disabled: rows.filter(r => r.disabled).map(r => ({ value: r.value, where: r.where, text: r.text })) });
    console.log(`${path.basename(page)} [${MODE}]: ${rows.length} runs over ${MODE === "canvas" ? "its own canvas" : backdrop}, lowest ${min}, under the need: ${low.length}, not measured: ${unmeasured.length}`);
    for (const o of outside) console.log(`  OUTSIDE ${o}`);
    for (const r of low) console.log(`  LOW ${r.value} (glyph ${r.glyph}, need ${r.need}) ${r.where} [${r.text}] ${r.kind}`);
  }
  if (outFile) fs.writeFileSync(outFile, JSON.stringify(report, null, 1));
  // A page without a run, a skipped page or no page at all is no measurement, so it is no pass either.
  if (skipped || !report.length || report.some(r => !r.runs)) { console.error("not every page was measured"); return app.exit(3); }
  app.exit(report.some(r => r.low.length || r.outside.length) ? 2 : 0);
}
main().catch(e => { console.error(e); app.exit(1); });
