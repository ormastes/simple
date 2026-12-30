"use strict";
// Electron main process: capture and measure the theme gallery for every theme.
//   electron theme_gallery_harness.js
// Env: THEME_GALLERY_DIR (required, holds pages/), THEME_GALLERY_THEMES (csv),
//      THEME_GALLERY_REFERENCES (reference_themes.json path, optional).

const { app, BrowserWindow, screen } = require("electron");
const fs = require("fs");
const os = require("os");
const path = require("path");
const g = require("./theme_gallery_compose");

const root = path.resolve(process.env.THEME_GALLERY_DIR || "build/theme_gallery");
const W = 1440;
const H = 900;

app.commandLine.appendSwitch("force-device-scale-factor", "1");
app.commandLine.appendSwitch("force-color-profile", "srgb");
app.commandLine.appendSwitch("disable-renderer-backgrounding");
app.commandLine.appendSwitch("disable-background-timer-throttling");
app.commandLine.appendSwitch("disable-features", "CalculateNativeWinOcclusion");

const WIDGET_IDS = {
  controls: ["nav", "main_menubar", "button_row", "submit_btn", "disabled_btn", "name_field", "search_input", "notes_area", "search_bar_main",
    "terms_cb", "notify_switch", "plan_radio", "country_dd", "view_seg", "page_heading", "intro_text", "sub_label", "div_top", "text_card", "tab_bar", "status"],
  data: ["summary_panel", "progress_dl", "fruits_list", "people_table", "tree_files", "logo_img", "nav_tabs", "help_tip", "demo_scroll"],
  shell: ["gtb", "cmd_bar", "ws_tabs", "side_nav", "util_rail", "chip_ok", "sel_pill", "empty", "cmd_palette", "ctx_menu", "inspector_panel",
    "confirm_dialog", "sheet", "toast_msg"],
};

const sleep = ms => new Promise(r => setTimeout(r, ms));
const js = (win, code) => win.webContents.executeJavaScript(code);
const settle = win => js(win, "new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => r(true))))");
const cdp = (win, method, params) => win.webContents.debugger.sendCommand(method, params || {});

async function load(win, file) {
  console.log("load " + path.basename(file));
  await win.loadFile(file);
  await js(win, "document.fonts.ready.then(() => true)");
  await sleep(400);
  await settle(win);
}

// Full-document screenshot (not limited to the window size).
async function shot(win, file, clip) {
  const size = await js(win, "({ w: document.documentElement.scrollWidth, h: document.documentElement.scrollHeight })");
  const area = clip || { x: 0, y: 0, width: Math.max(W, size.w), height: Math.max(H, size.h) };
  const { data } = await cdp(win, "Page.captureScreenshot", { format: "png", captureBeyondViewport: true, clip: { ...area, scale: 1 } });
  const buf = Buffer.from(data, "base64");
  if (file) {
    fs.mkdirSync(path.dirname(file), { recursive: true });
    fs.writeFileSync(file, buf);
  }
  const image = require("electron").nativeImage.createFromBuffer(buf);
  return { ...image.getSize(), bgra: image.toBitmap() };
}

function changedPixels(a, b) {
  if (a.width !== b.width || a.height !== b.height) return -1;
  let n = 0;
  for (let i = 0; i < a.bgra.length; i += 4) {
    if (a.bgra[i] !== b.bgra[i] || a.bgra[i + 1] !== b.bgra[i + 1] || a.bgra[i + 2] !== b.bgra[i + 2]) n++;
  }
  return n;
}

const lin = v => { const s = v / 255; return s <= 0.04045 ? s / 12.92 : Math.pow((s + 0.055) / 1.055, 2.4); };
const lum = (buf, i) => 0.2126 * lin(buf[i + 2]) + 0.7152 * lin(buf[i + 1]) + 0.0722 * lin(buf[i]);
const ratio = (a, b) => (Math.max(a, b) + 0.05) / (Math.min(a, b) + 0.05);
const pct = (sorted, p) => sorted.length ? sorted[Math.min(sorted.length - 1, Math.floor(p * sorted.length))] : null;
const round = v => v === null ? null : Math.round(v * 100) / 100;

// Contrast from pixels: capture with and without glyph fill, take the pixels the
// glyphs changed most (their solid core) against the same pixel without text.
async function measureContrast(win) {
  await js(win, `(() => { const s = document.createElement("style"); s.id = "m-still";
    s.textContent = "*,*::before,*::after{transition:none!important;animation:none!important;caret-color:transparent!important}";
    document.head.appendChild(s); return true; })()`);
  await settle(win);
  const runs = await js(win, `(() => {
    const out = [];
    const owner = el => { const o = el.closest("[id]:not(#app):not(#root):not(#cols):not([id^=col_]):not(#wm-desktop)"); return o ? o.id : (el.className || el.tagName); };
    const push = (el, r, sample) => {
      if (r.width < 3 || r.height < 6) return;
      const x = Math.max(0, r.left + scrollX), y = Math.max(0, r.top + scrollY);
      // Skip runs hidden behind another element or clipped by a scroller.
      const cx = r.left + Math.min(r.width / 2, 20), cy = r.top + r.height / 2;
      if (cy >= 0 && cy < innerHeight && cx >= 0 && cx < innerWidth) {
        const hit = document.elementFromPoint(cx, cy);
        if (hit && !el.contains(hit) && !hit.contains(el)) return;
      }
      const disabled = !!el.closest("[disabled], .disabled");
      out.push({ widget: owner(el), text: sample.trim().slice(0, 40), disabled, x: Math.floor(x), y: Math.floor(y), width: Math.ceil(r.width), height: Math.ceil(r.height), fontSize: getComputedStyle(el).fontSize });
    };
    const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
    while (walker.nextNode()) {
      const n = walker.currentNode, el = n.parentElement;
      if (!n.textContent.trim() || !el || /^(SCRIPT|STYLE|OPTION|TEXTAREA)$/.test(el.tagName)) continue;
      const range = document.createRange(); range.selectNodeContents(n);
      for (const r of range.getClientRects()) push(el, r, n.textContent);
    }
    for (const el of document.querySelectorAll("input, textarea, select")) {
      const sample = el.value || el.placeholder || (el.selectedOptions && el.selectedOptions[0] && el.selectedOptions[0].textContent) || "";
      if (!sample) continue;
      const r = el.getBoundingClientRect();
      push(el, new DOMRect(r.left + 6, r.top + 4, r.width - 30, r.height - 8), sample);
    }
    return out;
  })()`);
  const withText = await shot(win, null);
  await js(win, `(() => { const s = document.createElement("style"); s.id = "m-notext";
    s.textContent = "*,*::before,*::after,::placeholder{-webkit-text-fill-color:transparent!important;text-shadow:none!important}";
    document.head.appendChild(s); return true; })()`);
  await settle(win);
  await sleep(100);
  const without = await shot(win, null);
  await js(win, "document.getElementById('m-notext').remove(); document.getElementById('m-still').remove(); true");
  await settle(win);

  const widgets = {};
  const all = [];
  const unmeasured = [];
  for (const run of runs) {
    const diffs = [];
    for (let y = run.y; y < Math.min(run.y + run.height, withText.height); y++) {
      for (let x = run.x; x < Math.min(run.x + run.width, withText.width); x++) {
        const i = (y * withText.width + x) * 4;
        const d = Math.abs(withText.bgra[i] - without.bgra[i]) + Math.abs(withText.bgra[i + 1] - without.bgra[i + 1]) + Math.abs(withText.bgra[i + 2] - without.bgra[i + 2]);
        if (d > 12) diffs.push([d, ratio(lum(withText.bgra, i), lum(without.bgra, i))]);
      }
    }
    if (diffs.length < 8) { unmeasured.push(`${run.widget}[${run.text}]`); continue; }
    diffs.sort((a, b) => b[0] - a[0]);
    const core = diffs.slice(0, Math.max(8, Math.floor(diffs.length * 0.2))).map(d => d[1]).sort((a, b) => a - b);
    const value = round(core[Math.floor(core.length / 2)]);
    const entry = widgets[run.widget] || (widgets[run.widget] = { minRatio: value, text: run.text, disabled: run.disabled, runs: 0 });
    entry.runs++;
    if (value < entry.minRatio) { entry.minRatio = value; entry.text = run.text; entry.disabled = run.disabled; }
    all.push({ ratio: value, disabled: run.disabled });
  }
  return { widgets, all, unmeasured };
}

function summarizeContrast(all, unmeasured) {
  const active = all.filter(r => !r.disabled).map(r => r.ratio).sort((a, b) => a - b);
  return {
    method: "rendered pixels: screenshot with vs without glyph fill; per run median of the 20% most-changed pixels; disabled runs excluded from the summary",
    textRuns: active.length,
    below4_5: active.filter(v => v < 4.5).length,
    below3: active.filter(v => v < 3).length,
    min: active[0] === undefined ? null : active[0],
    median: pct(active, 0.5),
    unmeasuredRuns: unmeasured.length,
    unmeasured,
  };
}

async function checkWidgets(win, ids) {
  return js(win, `(${JSON.stringify(ids)}).filter(id => { const e = document.getElementById(id); if (!e) return true; const r = e.getBoundingClientRect(); return r.width < 1 || r.height < 1; })`);
}

async function rectOf(win, selector) {
  return js(win, `(() => { const e = document.querySelector(${JSON.stringify(selector)}); if (!e) return null;
    e.scrollIntoView({ block: "center" }); const r = e.getBoundingClientRect();
    return { x: r.left + scrollX, y: r.top + scrollY, width: r.width, height: r.height, cx: r.left + r.width / 2, cy: r.top + r.height / 2 }; })()`);
}

const STATE_TARGETS = [
  { name: "button", page: "controls", selector: "#submit_btn" },
  { name: "input", page: "controls", selector: "#search_input" },
  { name: "switch", page: "controls", selector: "#notify_switch" },
  { name: "tab", page: "data", selector: "#nav_tabs .widget-tab:not(.active), #nav_tabs .tab-item:not(.active), #nav_tabs button:not(.active)" },
  { name: "list_row", page: "data", selector: "#fruits_list .list-item:not(.selected)" },
];

// hover/focus-visible/pressed are forced through DevTools. CDP has no forced
// "disabled" state, so disabled is set as the attribute and class.
const FORCED = { hover: ["hover"], focus_visible: ["focus", "focus-visible"], pressed: ["hover", "active"] };

async function forceStates(win, page, outDir) {
  const results = {};
  await cdp(win, "DOM.enable");
  await cdp(win, "CSS.enable");
  for (const target of STATE_TARGETS.filter(t => t.page === page)) {
    const rect = await rectOf(win, target.selector);
    if (!rect) { results[target.name] = { error: "selector not found: " + target.selector }; continue; }
    await js(win, `(() => { const s = document.createElement("style"); s.id = "m-still"; s.textContent = "*{transition:none!important;caret-color:transparent!important}"; document.head.appendChild(s); })()`);
    await settle(win);
    const clip = { x: Math.max(0, Math.floor(rect.x) - 12), y: Math.max(0, Math.floor(rect.y) - 12), width: Math.ceil(rect.width) + 24, height: Math.ceil(rect.height) + 24 };
    const file = state => path.join(outDir, `state_${target.name}_${state}.png`);
    const rest = await shot(win, file("rest"), clip);
    const { root: doc } = await cdp(win, "DOM.getDocument", { depth: -1 });
    const { nodeId } = await cdp(win, "DOM.querySelector", { nodeId: doc.nodeId, selector: target.selector });
    const row = {};
    const frames = {};
    for (const [state, classes] of Object.entries(FORCED)) {
      await cdp(win, "CSS.forcePseudoState", { nodeId, forcedPseudoClasses: classes });
      await settle(win);
      frames[state] = await shot(win, file(state), clip);
      row[state] = changedPixels(rest, frames[state]);
      await cdp(win, "CSS.forcePseudoState", { nodeId, forcedPseudoClasses: [] });
    }
    await js(win, `(() => { const e = document.querySelector(${JSON.stringify(target.selector)}); e.setAttribute("disabled", ""); e.setAttribute("aria-disabled", "true"); e.classList.add("disabled"); window.__forced = e; })()`);
    await settle(win);
    row.disabled = changedPixels(rest, await shot(win, file("disabled"), clip));
    await js(win, `(() => { const e = window.__forced; e.removeAttribute("disabled"); e.removeAttribute("aria-disabled"); e.classList.remove("disabled"); document.getElementById("m-still").remove(); })()`);
    results[target.name] = { changedPixelsVsRest: row, pressedVsHoverPixels: changedPixels(frames.hover, frames.pressed), noVisibleStyle: Object.keys(row).filter(k => row[k] === 0) };
  }
  return results;
}

// Real input events: wheel scroll on the scroll widget, typing into the input.
async function realInput(win, page, outDir) {
  if (page === "data") {
    const r = await rectOf(win, "#demo_scroll");
    const before = await js(win, "document.getElementById('demo_scroll').scrollTop");
    await cdp(win, "Input.dispatchMouseEvent", { type: "mouseWheel", x: r.cx, y: r.cy, deltaX: 0, deltaY: 120 });
    await sleep(500);
    const after = await js(win, "document.getElementById('demo_scroll').scrollTop");
    await shot(win, path.join(outDir, "input_scroll.png"));
    return { scroll: { before, after, moved: after > before } };
  }
  const r = await rectOf(win, "#search_input");
  for (const type of ["mousePressed", "mouseReleased"]) {
    await cdp(win, "Input.dispatchMouseEvent", { type, x: r.cx, y: r.cy, button: "left", clickCount: 1 });
  }
  for (const ch of "Simple") {
    await cdp(win, "Input.dispatchKeyEvent", { type: "keyDown", key: ch, text: ch });
    await cdp(win, "Input.dispatchKeyEvent", { type: "keyUp", key: ch });
  }
  await sleep(300);
  const value = await js(win, "document.getElementById('search_input').value");
  await shot(win, path.join(outDir, "input_typing.png"));
  return { typing: { value, pass: value === "Simple" } };
}

// Frame time over a fixed script on the windowed scene: a window drag driven by
// frame index plus real pointer moves, wheel and typing.
async function frameTimes(win) {
  const hz = screen.getDisplayMatching(win.getBounds()).displayFrequency;
  const FRAMES = 300;
  win.show();
  win.focus();
  await sleep(500);
  const done = js(win, `new Promise(resolve => {
    const stamps = []; const w = document.getElementById("win_editor"); let i = 0;
    const tick = t => {
      stamps.push(t);
      w.style.left = (430 + Math.round(220 * Math.sin(i / 30))) + "px";
      w.style.top = (250 + Math.round(80 * Math.sin(i / 45))) + "px";
      if (++i <= ${FRAMES}) requestAnimationFrame(tick); else resolve(stamps);
    };
    requestAnimationFrame(tick);
  })`);
  let finished = false;
  done.then(() => { finished = true; });
  for (let i = 0; !finished && i < 2000; i++) {
    const wc = win.webContents;
    wc.sendInputEvent({ type: "mouseMove", x: 160 + (i * 17) % 1100, y: 140 + (i * 11) % 640 });
    if (i % 20 === 0) wc.sendInputEvent({ type: "mouseWheel", x: 300, y: 350, deltaY: i % 40 === 0 ? -60 : 60 });
    if (i % 25 === 0) await js(win, `(() => { const e = document.getElementById("scene_input"); e.focus(); e.value = "query ${i}".slice(0, 12); })()`);
    await sleep(16);
  }
  const stamps = await done;
  const deltas = stamps.slice(1).map((t, i) => t - stamps[i]);
  const sorted = [...deltas].sort((a, b) => a - b);
  const interval = 1000 / (hz || 60);
  return {
    method: "requestAnimationFrame intervals in a shown window during a scripted window drag with pointer, wheel and input activity",
    samples: deltas.length,
    displayHz: hz,
    p50Ms: round(pct(sorted, 0.5)),
    p95Ms: round(pct(sorted, 0.95)),
    maxMs: round(sorted[sorted.length - 1]),
    droppedFrames: deltas.reduce((n, d) => n + Math.max(0, Math.round(d / interval) - 1), 0),
    windowVisible: win.isVisible(),
  };
}

async function reducedMode(win, outDir, name, feature) {
  const normal = await shot(win, null);
  // Control: same wait with nothing emulated. Ambient animations alone change
  // pixels, so only a difference well above this is due to the preference.
  await sleep(300);
  await settle(win);
  const controlDiff = changedPixels(normal, await shot(win, null));
  await cdp(win, "Emulation.setEmulatedMedia", { features: [{ name: feature, value: "reduce" }] });
  await sleep(300);
  await settle(win);
  const matches = await js(win, `matchMedia("(${feature}: reduce)").matches`);
  const transition = await js(win, "(() => { const e = document.querySelector('.widget-button'); return e ? getComputedStyle(e).transitionDuration : null; })()");
  const backdrop = await js(win, "(() => { const e = document.querySelector('.wm-window'); return e ? getComputedStyle(e).backdropFilter : null; })()");
  const after = await shot(win, path.join(outDir, `scene_${name}.png`));
  await cdp(win, "Emulation.setEmulatedMedia", { features: [] });
  await sleep(200);
  return { emulated: feature + "=reduce", matchMediaMatches: matches, changedPixelsVsDefault: changedPixels(normal, after), controlChangedPixels: controlDiff, buttonTransitionDuration: transition, windowBackdropFilter: backdrop };
}

async function runTheme(win, theme, pagePath) {
  const outDir = path.join(root, theme);
  fs.rmSync(outDir, { recursive: true, force: true });
  fs.mkdirSync(outDir, { recursive: true });
  const metrics = {
    theme,
    producer: "tools/electron-live-bitmap/theme_gallery_harness.js",
    electron: process.versions.electron,
    chrome: process.versions.chrome,
    viewport: { width: W, height: H, deviceScaleFactor: 1 },
    pageProducer: JSON.parse(fs.readFileSync(path.join(root, "pages", "producer.json"), "utf8")),
    host: { cpus: os.cpus().length, loadNote: process.env.THEME_GALLERY_LOAD_NOTE || "" },
    missingWidgets: [],
    contrast: { widgets: {} },
    states: {},
    input: {},
  };
  const all = [];
  const unmeasured = [];
  for (const page of g.PAGES) {
    await load(win, pagePath(page));
    await shot(win, path.join(outDir, `gallery_${page}.png`));
    metrics.missingWidgets.push(...await checkWidgets(win, WIDGET_IDS[page]));
    const contrast = await measureContrast(win);
    for (const [k, v] of Object.entries(contrast.widgets)) metrics.contrast.widgets[`${page}/${k}`] = v;
    all.push(...contrast.all);
    unmeasured.push(...contrast.unmeasured.map(u => `${page}/${u}`));
    Object.assign(metrics.states, await forceStates(win, page, outDir));
    if (page !== "shell") {
      await load(win, pagePath(page));
      Object.assign(metrics.input, await realInput(win, page, outDir));
    }
  }
  const scene = path.join(outDir, "scene.html");
  fs.writeFileSync(scene, g.sceneHtml(g.styleOf(fs.readFileSync(pagePath("controls"), "utf8"))));
  await load(win, scene);
  await shot(win, path.join(outDir, "scene.png"));
  metrics.windowBackdropFilter = await js(win, "getComputedStyle(document.querySelector('.wm-window')).backdropFilter");
  metrics.animationCount = await js(win, "document.getAnimations().length");
  const sceneContrast = await measureContrast(win);
  for (const [k, v] of Object.entries(sceneContrast.widgets)) metrics.contrast.widgets[`scene/${k}`] = v;
  metrics.contrast.gallery = summarizeContrast(all, unmeasured);
  metrics.contrast.scene = summarizeContrast(sceneContrast.all, sceneContrast.unmeasured);
  metrics.reducedMotion = await reducedMode(win, outDir, "reduced_motion", "prefers-reduced-motion");
  metrics.reducedTransparency = await reducedMode(win, outDir, "reduced_transparency", "prefers-reduced-transparency");
  await load(win, scene);
  metrics.frames = await frameTimes(win);
  metrics.gpuFeatureStatus = app.getGPUFeatureStatus();
  try {
    const info = await app.getGPUInfo("complete");
    metrics.gpuRenderer = info.auxAttributes ? info.auxAttributes.glRenderer : null;
  } catch (err) {
    metrics.gpuRenderer = "unavailable: " + err.message;
  }
  fs.writeFileSync(path.join(outDir, "metrics.json"), JSON.stringify(metrics, null, 2) + "\n");
  console.log(`theme_done=${theme} missing=${metrics.missingWidgets.join(",") || "none"}`);
}

async function main() {
  await app.whenReady();
  const win = new BrowserWindow({ show: true, x: 0, y: 0, useContentSize: true, width: W, height: H, webPreferences: { backgroundThrottling: false, nodeIntegration: false, contextIsolation: true } });
  win.webContents.debugger.attach("1.3");
  const pages = path.join(root, "pages");
  const themes = (process.env.THEME_GALLERY_THEMES || "").split(",").map(s => s.trim()).filter(Boolean);
  const jobs = themes.map(t => ({ theme: t, source: page => path.join(pages, `${t}__${page}.html`), transform: html => html }));
  const refFile = process.env.THEME_GALLERY_REFERENCES || "";
  if (refFile) {
    const adapter = fs.readFileSync(path.join(pages, "adapter.css"), "utf8");
    const refs = JSON.parse(fs.readFileSync(refFile, "utf8")).themes;
    for (const [name, palette] of Object.entries(refs)) {
      const css = g.referenceCss(adapter, palette);
      jobs.push({ theme: name, source: page => path.join(pages, `${themes[0]}__${page}.html`), transform: html => g.referencePage(html, css) });
    }
  }
  const failed = [];
  for (const job of jobs) {
    try {
      const composed = page => {
        const file = path.join(pages, "composed", `${job.theme}__${page}.html`);
        fs.mkdirSync(path.dirname(file), { recursive: true });
        fs.writeFileSync(file, g.withLayoutCss(job.transform(fs.readFileSync(job.source(page), "utf8"))));
        return file;
      };
      await runTheme(win, job.theme, composed);
    } catch (err) {
      failed.push(job.theme);
      console.error(`theme_failed=${job.theme} ${err.stack || err}`);
    }
  }
  console.log("harness_failed=" + (failed.join(",") || "none"));
  app.exit(failed.length ? 1 : 0);
}

main().catch(err => { console.error(err.stack || err); app.exit(1); });
