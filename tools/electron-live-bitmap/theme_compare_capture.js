// Electron main process of the theme comparison. One pass per process.
"use strict";
const { app, BrowserWindow, session, screen, nativeImage, powerSaveBlocker } = require("electron");
const fs = require("fs");
const path = require("path");
const { pathToFileURL } = require("url");

const cfg = JSON.parse(fs.readFileSync(process.env.THEME_COMPARE_CFG, "utf8"));
const PASS = process.env.THEME_COMPARE_PASS;
const out = cfg.out;
app.commandLine.appendSwitch("force-device-scale-factor", "1");
app.commandLine.appendSwitch("force-color-profile", "srgb");
// With the display asleep or another window in front, Windows marks ours as
// hidden and Chromium stops animation frames, so every capture would hang.
app.commandLine.appendSwitch("disable-features", "CalculateNativeWinOcclusion");
app.commandLine.appendSwitch("disable-backgrounding-occluded-windows");
app.commandLine.appendSwitch("disable-renderer-backgrounding");
// A host without a mouse reports (hover: none), which switches off every rule in
// @media (hover: hover). Declare a fine, hovering pointer for all columns.
app.commandLine.appendSwitch("blink-settings", "primaryHoverType=2,availableHoverTypes=2,primaryPointerType=4,availablePointerTypes=4");

const sleep = ms => new Promise(r => setTimeout(r, ms));
let win;
const js = code => win.webContents.executeJavaScript(code);
const cdp = (m, p) => win.webContents.debugger.sendCommand(m, p || {});
const settle = () => js("new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => r(true))))");
const problems = [];

// Helpers that see through open shadow roots (Fluent and Material).
const HELPERS = `window.__t = (() => {
  const roots = () => { const list = [document]; for (let i = 0; i < list.length; i++) for (const e of list[i].querySelectorAll("*")) if (e.shadowRoot) list.push(e.shadowRoot); return list; };
  const q = h => { for (const r of roots()) { const e = r.querySelector('[data-h="' + h + '"]'); if (e) return e; } return null; };
  const up = n => n.parentNode || n.host || null;
  const inside = (a, b) => { for (; b; b = up(b)) if (a === b) return true; return false; };
  const rect = h => { const e = q(h); if (!e) return null; const r = e.getBoundingClientRect(); return { x: r.left, y: r.top, width: r.width, height: r.height, cx: r.left + r.width / 2, cy: r.top + r.height / 2 }; };
  const active = () => { let a = document.activeElement; while (a && a.shadowRoot && a.shadowRoot.activeElement) a = a.shadowRoot.activeElement; return a; };
  const anims = () => roots().flatMap(r => r.getAnimations ? r.getAnimations() : []).filter((a, i, all) => all.indexOf(a) === i);
  const styleAll = (id, css) => { for (const r of roots()) { const s = document.createElement("style"); s.className = id; s.textContent = css; (r === document ? document.head : r).appendChild(s); } };
  const unstyle = id => { for (const r of roots()) for (const s of r.querySelectorAll("style." + id)) s.remove(); };
  // A radio group's items, their own mark and the row around them.
  const radios = () => Array.from(q("radio").querySelectorAll("fluent-radio, md-radio, [role=radio]"));
  const box = e => { const r = e.getBoundingClientRect(); return { x: r.left, y: r.top, width: r.width, height: r.height, cx: r.left + r.width / 2, cy: r.top + r.height / 2 }; };
  const radioMark = i => box(radios()[i].querySelector(".radio-mark") || radios()[i]);
  const radioRow = i => box(radios()[i].closest("fluent-field, label") || radios()[i]);
  // Everything a control can say about being on, open shadow roots included.
  const state = el => { const out = [], walk = e => { out.push([e.checked, e.selected, e.active, e.getAttribute("aria-checked"), e.getAttribute("aria-selected"), e.getAttribute("aria-pressed")].join()); if (e.shadowRoot) Array.from(e.shadowRoot.children).forEach(walk); Array.from(e.children).forEach(walk); }; walk(el); if (el.parentElement && el.parentElement.activeid !== undefined) out.push(el.parentElement.activeid === el.id); return out.join(";"); };
  return { radios, radioMark, radioRow, state, roots, q, up, inside, rect, active, anims, styleAll, unstyle };
})(); true`;

let preloadId = "";
// Our pages get the app's preload script, as the app's own window does.
async function appPreload(wanted) {
  if (wanted && !preloadId) preloadId = session.defaultSession.registerPreloadScript({ type: "frame", filePath: path.resolve(cfg.preload) });
  if (!wanted && preloadId) { session.defaultSession.unregisterPreloadScript(preloadId); preloadId = ""; }
}
async function load(name, search) {
  await appPreload(!!cfg.preload && name.startsWith("ours"));
  const started = Date.now();
  await win.loadFile(path.join(cfg.pages, name + ".html"), search ? { search } : {});
  for (let i = 0; ; i++) {
    if (await js("!!window.__ready")) break;
    if (i > 100) throw new Error("page never became ready: " + name);
    await sleep(100);
  }
  if (preloadId && (await js("typeof window.simpleElectron")) !== "object") throw new Error("the app preload did not load on " + name);
  await js("document.fonts.ready.then(() => true)");
  await js(HELPERS);
  await cdp("Input.dispatchMouseEvent", { type: "mouseMoved", x: 1, y: 899 });
  // Pages at rest are captured 1000 ms after the load started, for every column.
  await sleep(Math.max(0, 1000 - (Date.now() - started)));
  await settle();
}
async function shot(file, clip) {
  const params = { format: "png" };
  if (clip) params.clip = { ...clip, scale: 1 };
  const { data } = await cdp("Page.captureScreenshot", params);
  const buf = Buffer.from(data, "base64");
  if (file) { fs.mkdirSync(path.dirname(file), { recursive: true }); fs.writeFileSync(file, buf); }
  return buf;
}
const bitmap = buf => { const i = nativeImage.createFromBuffer(buf); return { ...i.getSize(), bgra: i.toBitmap() }; };
function diffBox(a, b) {
  let n = 0, x0 = 1e9, y0 = 1e9, x1 = -1, y1 = -1;
  for (let y = 0; y < a.height; y++) for (let x = 0; x < a.width; x++) {
    const i = (y * a.width + x) * 4;
    if (Math.abs(a.bgra[i] - b.bgra[i]) + Math.abs(a.bgra[i + 1] - b.bgra[i + 1]) + Math.abs(a.bgra[i + 2] - b.bgra[i + 2]) > 6) {
      n++; if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y;
    }
  }
  return { n, box: n ? { x: x0, y: y0, width: x1 - x0 + 1, height: y1 - y0 + 1 } : null };
}
const pad = (b, p) => { const x = Math.max(0, Math.floor(b.x - p)), y = Math.max(0, Math.floor(b.y - p)); return { x, y, width: Math.min(1440 - x, Math.ceil(b.width + 2 * p)), height: Math.min(900 - y, Math.ceil(b.height + 2 * p)) }; };
const mouse = (type, r, extra) => cdp("Input.dispatchMouseEvent", { type, x: r.cx, y: r.cy, ...extra });
const hover = r => mouse("mouseMoved", r);
const down = r => mouse("mousePressed", r, { button: "left", buttons: 1, clickCount: 1 });
const up = r => mouse("mouseReleased", r, { button: "left", clickCount: 1 });
async function target(h) {
  const r = await js(`__t.rect(${JSON.stringify(h)})`);
  if (!r || r.width < 1 || r.height < 1) throw new Error("hook not rendered: " + h);
  return r;
}
async function click(h) { const r = await target(h); await hover(r); await down(r); await up(r); }

const OPEN = { menu: "menu-trigger", dialog: "dialog-trigger", toast: "toast-trigger" };

// Fonts Blink really used (not the requested family) for a button and a table cell.
async function platformFonts() {
  const found = {};
  const { root } = await cdp("DOM.getDocument", { depth: -1, pierce: true });
  for (const [name, expr] of [["button", '__t.q("btn-primary")'], ["tableCell", '__t.q("table").querySelector("td")']]) {
    const { result } = await cdp("Runtime.evaluate", { expression: expr });
    const { nodeId } = await cdp("DOM.requestNode", { objectId: result.objectId });
    const { fonts } = await cdp("CSS.getPlatformFontsForNode", { nodeId });
    found[name] = fonts.map(f => f.familyName).join(", ") || "not reported (text in shadow tree)";
  }
  return root ? found : null;
}

// ---- stills ----
async function stills(col, mode) {
  const dir = path.join(out, col, mode);
  for (const page of ["app", "sheet"]) {
    await load(`${col}_${mode}_${page}`);
    await shot(path.join(dir, `${page}.png`));
    if (page === "app") merge([col, mode, "fonts"], await platformFonts());
    await cdp("Emulation.setDeviceMetricsOverride", { width: 1440, height: 900, deviceScaleFactor: 2, mobile: false });
    await sleep(400); await settle();
    const two = bitmap(await shot(path.join(dir, `${page}@2x.png`)));
    if (two.width !== 2880 || two.height !== 1800) problems.push(`${col} ${mode} ${page} 2x is ${two.width}x${two.height}`);
    await cdp("Emulation.clearDeviceMetricsOverride");
  }
  // One extra picture of ours with the effects the app does not switch on. It is
  // shown apart on the sheet and no measure reads it.
  if (col.startsWith("ours")) {
    await load(`${col}_${mode}_app`);
    await js('document.documentElement.setAttribute("data-wm-fx", "full"); true');
    await sleep(400); await settle();
    await shot(path.join(dir, "extra-fx-full.png"));
  }
  await load(`${col}_${mode}_app`, "stripes");
  await shot(path.join(dir, "stripes.png"));
  for (const [name, h] of Object.entries(OPEN)) {
    await load(`${col}_${mode}_app`);
    const before = bitmap(await shot(null));
    await click(h);
    await cdp("Input.dispatchMouseEvent", { type: "mouseMoved", x: 1, y: 899 });
    await sleep(1200);
    const after = bitmap(await shot(path.join(dir, `open_${name}.png`)));
    if (!diffBox(before, after).n) fs.rmSync(path.join(dir, `open_${name}.png`));
  }
}

// ---- contrast ----
const lin = v => { const s = v / 255; return s <= 0.04045 ? s / 12.92 : Math.pow((s + 0.055) / 1.055, 2.4); };
const lum = (b, i) => 0.2126 * lin(b[i + 2]) + 0.7152 * lin(b[i + 1]) + 0.0722 * lin(b[i]);
const ratio = (a, b) => (Math.max(a, b) + 0.05) / (Math.min(a, b) + 0.05);
async function textRuns() {
  await js(`__t.styleAll("m-still", "*,*::before,*::after{transition:none!important;animation-play-state:paused!important;caret-color:transparent!important}"); true`);
  await settle();
  const runs = await js(`(() => {
    const out = [];
    const owner = el => { for (; el; el = __t.up(el)) if (el.getAttribute && el.getAttribute("data-h")) return el.getAttribute("data-h"); return "page"; };
    const disabled = el => { for (; el; el = __t.up(el)) if (el.matches && el.matches("[disabled],.disabled,[data-disabled],[aria-disabled=true]")) return true; return false; };
    const hit = (x, y) => { let h = document.elementFromPoint(x, y); while (h && h.shadowRoot) { const n = h.shadowRoot.elementFromPoint(x, y); if (!n || n === h) break; h = n; } return h; };
    const push = (el, r, text) => {
      if (r.width < 3 || r.height < 6 || r.bottom < 0 || r.top > 899 || r.right < 0 || r.left > 1439) return;
      const h = hit(r.left + Math.min(r.width / 2, 12), r.top + r.height / 2);
      const host = el.getRootNode().host;
      if (h && !__t.inside(el, h) && !__t.inside(h, el) && !(host && (__t.inside(host, h) || __t.inside(h, host)))) return;
      out.push({ widget: owner(el), text: text.trim().slice(0, 40), disabled: disabled(el), x: Math.max(0, Math.floor(r.left)), y: Math.max(0, Math.floor(r.top)), width: Math.ceil(r.width), height: Math.ceil(r.height) });
    };
    for (const root of __t.roots()) {
      const walker = document.createTreeWalker(root === document ? document.body : root, NodeFilter.SHOW_TEXT);
      while (walker.nextNode()) {
        const n = walker.currentNode, el = n.parentElement;
        if (!n.textContent.trim() || !el || /^(SCRIPT|STYLE|OPTION|TEXTAREA)$/.test(el.tagName)) continue;
        const cs = getComputedStyle(el);
        if (cs.visibility === "hidden" || cs.opacity === "0") continue;
        const range = document.createRange(); range.selectNodeContents(n);
        for (const r of range.getClientRects()) push(el, r, n.textContent);
      }
      for (const el of root.querySelectorAll("input:not([type=checkbox]):not([type=radio]), textarea, select")) {
        const sample = el.value || el.placeholder || (el.selectedOptions && el.selectedOptions[0] && el.selectedOptions[0].textContent) || "";
        const r = el.getBoundingClientRect();
        if (sample && r.width > 40) push(el, new DOMRect(r.left + 2, r.top + 2, r.width - 24, r.height - 4), sample);
      }
    }
    return out;
  })()`);
  const a = bitmap(await shot(null));
  await js(`__t.styleAll("m-notext", "*,*::before,*::after,::placeholder{-webkit-text-fill-color:transparent!important;text-shadow:none!important}"); true`);
  await settle(); await sleep(150);
  const b = bitmap(await shot(null));
  await js(`__t.unstyle("m-notext"); __t.unstyle("m-still"); true`);
  return runs.map(run => {
    const diffs = [];
    for (let y = run.y; y < Math.min(run.y + run.height, a.height); y++) for (let x = run.x; x < Math.min(run.x + run.width, a.width); x++) {
      const i = (y * a.width + x) * 4;
      const d = Math.abs(a.bgra[i] - b.bgra[i]) + Math.abs(a.bgra[i + 1] - b.bgra[i + 1]) + Math.abs(a.bgra[i + 2] - b.bgra[i + 2]);
      if (d > 12) diffs.push([d, ratio(lum(a.bgra, i), lum(b.bgra, i))]);
    }
    if (diffs.length < 8) return { ...run, ratio: null };
    diffs.sort((p, q) => q[0] - p[0]);
    const core = diffs.slice(0, Math.max(8, Math.floor(diffs.length * 0.2))).map(d => d[1]).sort((p, q) => p - q);
    return { ...run, ratio: Math.round(core[Math.floor(core.length / 2)] * 100) / 100 };
  });
}
async function contrast(col, mode) {
  const all = [];
  for (const [page, open] of [["app", null], ["sheet", null], ["app", "menu"], ["app", "dialog"], ["app", "toast"]]) {
    await load(`${col}_${mode}_${page}`);
    if (open) {
      const before = bitmap(await shot(null));
      await click(OPEN[open]); await cdp("Input.dispatchMouseEvent", { type: "mouseMoved", x: 1, y: 899 }); await sleep(1200);
      if (!diffBox(before, bitmap(await shot(null))).n) continue;
    }
    for (const run of await textRuns()) {
      // On overlay views keep only the overlay's own text.
      if (!open || run.widget === open) all.push({ view: open || page, ...run });
    }
  }
  const active = all.filter(r => !r.disabled && r.ratio !== null).sort((a, b) => a.ratio - b.ratio);
  return {
    textRuns: active.length,
    below4_5: active.filter(r => r.ratio < 4.5).length,
    below3: active.filter(r => r.ratio < 3).length,
    min: active.length ? active[0].ratio : null,
    median: active.length ? active[Math.floor(active.length / 2)].ratio : null,
    worst: active.slice(0, 6).map(r => `${r.ratio} ${r.view}/${r.widget} "${r.text}"`),
    disabled: all.filter(r => r.disabled && r.ratio !== null).map(r => r.ratio),
    unmeasured: all.filter(r => r.ratio === null).map(r => `${r.view}/${r.widget} "${r.text}"`),
    viewsWithOverlayText: ["menu", "dialog", "toast"].filter(v => all.some(r => r.view === v)),
  };
}

// ---- states (real pointer and keyboard input) ----
const STATE_TARGETS = ["btn-primary", "btn-secondary", "input", "switch-off", "checkbox-off", "tab1", "radio",
  "btn-disabled", "switch-disabled", "checkbox-disabled", "input-disabled"];
// A clipped Page.captureScreenshot drops :hover for the captured frame, so take
// the whole viewport and crop afterwards.
async function crop(file, clip) {
  const img = nativeImage.createFromBuffer(await shot(null)).crop(clip);
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, img.toPNG());
  return { ...img.getSize(), bgra: img.toBitmap() };
}
async function key(k, code, vk) { for (const type of ["rawKeyDown", "keyUp"]) await cdp("Input.dispatchKeyEvent", { type, key: k, code, windowsVirtualKeyCode: vk }); }
async function tabInto(h) {
  for (let i = 0; i < 60; i++) {
    await key("Tab", "Tab", 9);
    if (await js(`__t.inside(__t.q("${h}"), __t.active())`)) return true;
  }
  return false;
}
// Proof that the method sees hover at all: a box that must turn red.
async function control() {
  const file = path.join(cfg.pages, "control_hover.html");
  fs.writeFileSync(file, '<!doctype html><style>body{margin:0}button{width:200px;height:60px;margin:100px;border:0;background:#008000;transition:background .2s}@media (hover:hover){button:hover{background:#f00}}</style><button data-h="c">control</button><script>window.__ready=true</script>');
  await load("control_hover");
  const r = await target("c"), clip = pad(r, 0);
  const rest = await crop(path.join(out, "control", "rest.png"), clip);
  await hover(r); await sleep(700);
  const over = await crop(path.join(out, "control", "hover.png"), clip);
  const info = await js('({ mq: matchMedia("(hover: hover)").matches, hovered: __t.q("c").matches(":hover") })');
  const i = (10 * over.width + 10) * 4;
  const result = { ...info, restPixelBGR: [rest.bgra[i], rest.bgra[i + 1], rest.bgra[i + 2]], hoverPixelBGR: [over.bgra[i], over.bgra[i + 1], over.bgra[i + 2]] };
  result.pass = result.hoverPixelBGR[2] > 200 && result.hoverPixelBGR[1] < 60 && result.restPixelBGR[2] < 60;
  return result;
}
async function states(col, mode) {
  const result = {};
  const page = `${col}_${mode}_sheet`;
  const dir = path.join(out, col, mode, "states");
  // THEME_COMPARE_TARGETS (from --targets) narrows a re-check to named controls.
  const only = (process.env.THEME_COMPARE_TARGETS || "").split(",").filter(Boolean);
  for (const h of only.length ? STATE_TARGETS.filter(t => only.includes(t)) : STATE_TARGETS) {
    try {
      await load(page);
      // Focus of a tab list is shown on its selected tab (roving tabindex).
      const focusOn = h === "tab1" ? "tab0" : h;
      const r = h === "radio" ? await js("__t.radioMark(1)") : await target(h), clip = pad(r, 8);
      const rest = await crop(path.join(dir, `${h}-rest.png`), clip);
      await hover(r); await sleep(800);
      const entry = { media: await js('matchMedia("(hover: hover)").matches'), matchesHover: await js(`__t.q("${h}").matches(":hover")`) };
      const over = await crop(path.join(dir, `${h}-hover.png`), clip);
      entry.hover = diffBox(rest, over).n;
      await down(r); await sleep(800);
      const held = await crop(path.join(dir, `${h}-pressed.png`), clip);
      entry.pressed = diffBox(rest, held).n;
      entry.pressedVsHover = diffBox(over, held).n;
      await up(r);
      await load(page);
      const fr = h === "radio" ? await js("__t.radioRow(0)") : await target(focusOn), fclip = pad(fr, 8);
      const before = await crop(path.join(dir, `${h}-unfocused.png`), fclip);
      if (await tabInto(focusOn)) {
        await sleep(800);
        entry.focus = diffBox(before, await crop(path.join(dir, `${h}-focus.png`), fclip)).n;
        if (h === "tab1") {
          await key("ArrowRight", "ArrowRight", 39); await sleep(300);
          entry.arrowMovesToNextTab = await js('__t.inside(__t.q("tab1"), __t.active())');
        }
      } else entry.focus = "not reached by Tab";
      result[h] = entry;
    } catch (e) { result[h] = { error: e.message }; }
  }
  return result;
}

// Frames missed while each effect plays at normal speed. This depends on the
// host's load, unlike the motion pass, which seeks to fixed times.
async function motionDrop(col, mode) {
  const result = {};
  for (const [name, h] of Object.entries(MOTIONS)) {
    try {
      await load(`${col}_${mode}_app`);
      result[name] = await js(`!!__t.q("${h}")`) ? await droppedFrames(`${col}_${mode}_app`, name, h) : null;
    } catch (e) { result[name] = { error: e.message }; }
  }
  return result;
}

// ---- keys ----
// Space and Enter on a focused control, and a disabled tab where the library has one.
const PRESS = { Space: { key: " ", code: "Space", windowsVirtualKeyCode: 32, text: " " }, Enter: { key: "Enter", code: "Enter", windowsVirtualKeyCode: 13, text: "\r" } };
async function press(name) { await cdp("Input.dispatchKeyEvent", { type: "keyDown", ...PRESS[name] }); await cdp("Input.dispatchKeyEvent", { type: "keyUp", ...PRESS[name], text: undefined }); }
async function keys(col, mode) {
  const page = `${col}_${mode}_sheet`, result = {};
  const items = { "checkbox-off": '__t.q("checkbox-off")', "switch-off": '__t.q("switch-off")', radio: "__t.radios()[1]", tab1: '__t.q("tab1")' };
  for (const [h, el] of Object.entries(items)) {
    result[h] = {};
    for (const name of Object.keys(PRESS)) {
      try {
        await load(page);
        const before = await js(`__t.state(${el})`);
        // Toggles are reached with Tab. An unselected item of a group has no
        // Tab stop, so focus is put on it directly.
        let focused;
        if (h === "radio" || h === "tab1") focused = await js(`(() => { const e = ${el}; e.focus(); return __t.inside(e, __t.active()); })()`);
        else focused = await tabInto(h);
        await sleep(400);
        if (!focused) result[h][name] = "no focus";
        else if ((h === "radio" || h === "tab1") && await js(`__t.state(${el})`) !== before) result[h][name] = "selected by focus";
        else {
          const held = await js(`__t.state(${el})`);
          await press(name); await sleep(400);
          result[h][name] = await js(`__t.state(${el})`) !== held ? "toggles" : "nothing";
        }
      } catch (e) { result[h][name] = "failed: " + e.message; }
    }
  }
  try {
    await load(page, "disabledtab");
    if (!await js('(() => { const e = __t.q("tab2"); return !!e && (e.disabled === true || e.hasAttribute("disabled") || e.getAttribute("aria-disabled") === "true"); })()')) result.disabledTab = "not offered";
    else {
      const r = await target("tab2"), clip = pad(r, 4), dir = path.join(out, col, mode, "states");
      const rest = await crop(path.join(dir, "tabx-rest.png"), clip);
      await hover(r); await sleep(800);
      const over = diffBox(rest, await crop(path.join(dir, "tabx-hover.png"), clip)).n;
      const before = await js('__t.state(__t.q("tab2"))');
      await down(r); await sleep(500);
      const held = diffBox(rest, await crop(path.join(dir, "tabx-pressed.png"), clip)).n;
      await up(r); await sleep(400);
      const selected = await js('__t.state(__t.q("tab2"))') !== before;
      await load(page, "disabledtab");
      let landed = "tabs not reached by Tab";
      if (await tabInto("tab0")) {
        for (let i = 0; i < 2; i++) { await key("ArrowRight", "ArrowRight", 39); await sleep(300); }
        landed = await js('__t.inside(__t.q("tab2"), __t.active())');
      }
      result.disabledTab = { hover: over, pressed: held, selectedByClick: selected, arrowLandsOnIt: landed };
    }
  } catch (e) { result.disabledTab = "failed: " + e.message; }
  return result;
}

// ---- motion ----
const TIMES = [0, 33, 67, 100, 150, 200, 300, 450, 610];
const MOTIONS = { press: "btn-primary", switch: "switch", tab: "tab1", menu: "menu-trigger", dialog: "dialog-trigger", toast: "toast-trigger" };
async function trigger(name, r) { await down(r); if (name !== "press") await up(r); }
async function animationsNow(t) {
  return js(`(() => { const a = ${t === undefined ? "(window.__held = __t.anims())" : "(window.__held || __t.anims())"}; for (const x of a) { x.pause(); ${t === undefined ? "" : `x.currentTime = ${t};`} }
    return a.map(x => ({ kind: x.constructor.name, end: Math.round(x.effect.getComputedTiming().endTime), prop: x.transitionProperty || x.animationName || "" })); })()`);
}
// Overshoot and settle time from computed geometry, sampled every 8 ms with all
// animations paused: how far a value passes its final value, as % of its travel.
async function springShape(longest) {
  return js(`(() => {
    const list = window.__held, T = Math.max(${longest}, 700) + 100;
    const targets = [];
    const add = (el, pseudo) => { if (el && !targets.some(t => t.el === el && t.pseudo === pseudo)) targets.push({ el, pseudo }); };
    for (const a of list) add(a.effect.target, a.effect.pseudoElement || null);
    for (const el of document.querySelectorAll("[data-simple-owned]")) add(el, null);
    const read = ({ el, pseudo }) => {
      const c = getComputedStyle(el, pseudo), m = new DOMMatrix(c.transform === "none" ? undefined : c.transform);
      const tr = c.translate === "none" ? [] : c.translate.split(" ").map(parseFloat), sc = c.scale === "none" ? [] : c.scale.split(" ").map(Number);
      const v = { x: m.e + (tr[0] || 0), y: m.f + (tr[1] || 0), sx: m.a * (sc[0] || 1), sy: m.d * (sc[1] === undefined ? (sc[0] || 1) : sc[1]), opacity: Number(c.opacity) };
      for (const k of ["left", "top", "width", "height", "marginLeft"]) { const n = parseFloat(c[k]); if (Number.isFinite(n)) v[k] = n; }
      if (!pseudo) { const r = el.getBoundingClientRect(); v.boxX = r.x; v.boxY = r.y; v.boxW = r.width; v.boxH = r.height; }
      return v;
    };
    const samples = [];
    for (let t = 0; t <= T; t += 8) {
      for (const a of list) { a.pause(); a.currentTime = t; }
      if (window.__simpleMotion) window.__simpleMotion.seek(t);
      samples.push(targets.map(read));
    }
    let overshoot = 0, channel = "", settle = 0, moved = 0;
    // Cross-check from the declared curves: does any easing leave the 0..1 range?
    const easingOver = list.some(a => [a.effect.getTiming().easing, ...a.effect.getKeyframes().map(k => k.easing)].some(e => {
      const b = /cubic-bezier\\(([^)]*)\\)/.exec(e || "");
      if (b) { const n = b[1].split(",").map(Number); return n[1] > 1 || n[3] > 1 || n[1] < 0 || n[3] < 0; }
      return /^linear\\(/.test(e || "") && e.slice(7, -1).split(",").some(p => parseFloat(p) > 1.001);
    }));
    targets.forEach((target, i) => {
      for (const k of Object.keys(samples[0][i])) {
        const series = samples.map(s => s[i][k]);
        if (series.some(v => !Number.isFinite(v))) continue;
        const min = k === "sx" || k === "sy" ? 0.01 : k === "opacity" ? 0.05 : 2;
        const first = series[0], last = series[series.length - 1];
        const travel = last - first, excursion = Math.max(...series.map(v => Math.abs(v - last)));
        if (excursion < min) continue;
        moved++;
        series.forEach((v, n) => { if (Math.abs(v - last) > Math.max(excursion * 0.01, min / 4)) settle = Math.max(settle, n * 8); });
        if (Math.abs(travel) >= min && k !== "opacity") {
          const over = Math.max(0, ...series.map(v => (v - last) * Math.sign(travel))) / Math.abs(travel) * 100;
          if (over > overshoot) { overshoot = over; channel = k + " of " + (target.el.getAttribute("class") || target.el.tagName).toString().slice(0, 40); }
        }
      }
    });
    return { overshootPct: moved ? Math.round(overshoot * 10) / 10 : null, overshootChannel: channel, settleMs: moved ? settle : null, easingOvershoots: easingOver, targets: targets.length };
  })()`);
}
// Frames missed while the effect plays at normal speed, three repeats.
async function droppedFrames(page, name, h) {
  const interval = 1000 / (screen.getPrimaryDisplay().displayFrequency || 60);
  const dropped = [], worst = [];
  for (let i = 0; i < 3; i++) {
    await load(page);
    const r = await target(h);
    await hover(r); await sleep(600);
    await js(`window.__f = new Promise(resolve => { const s = []; const tick = t => { s.push(t); if (s.length < 45) requestAnimationFrame(tick); else resolve(s); }; requestAnimationFrame(tick); }); true`);
    await sleep(50);
    await trigger(name, r);
    const s = await js("window.__f");
    const d = s.slice(1).map((t, n) => t - s[n]);
    dropped.push(d.reduce((n, x) => n + Math.max(0, Math.round(x / interval) - 1), 0));
    worst.push(Math.round(Math.max(...d) * 10) / 10);
  }
  return { dropped, worstFrameMs: worst };
}
async function motionOne(col, mode, name, h) {
  const page = `${col}_${mode}_app`;
  await load(page);
  let r = await target(h);
  await hover(r); await sleep(700);
  const before = bitmap(await shot(null));
  await trigger(name, r); await sleep(1500);
  const after = bitmap(await shot(null));
  const d = diffBox(before, after);
  if (!d.n) return { changed: false, note: "no visible change after the trigger" };
  // The tooltip-free crop: the changed region, at least the control plus margin.
  const clip = pad(d.box, 16);
  await load(page);
  r = await target(h);
  await hover(r); await sleep(700);
  await cdp("Animation.enable");
  await cdp("Animation.setPlaybackRate", { playbackRate: 0.001 });
  await trigger(name, r);
  await sleep(150);
  const list = await animationsNow();
  const longestMs = list.reduce((m, a) => Math.max(m, a.end), 0);
  const shape = await springShape(longestMs);
  const hashes = [];
  const dir = path.join(out, col, mode, "motion");
  for (const t of TIMES) {
    // Chromium can keep the previous frame after a seek of a few ms: paint a
    // frame 500 ms further on first, then the wanted time.
    for (const at of [t + 500, t]) {
      await animationsNow(at);
      await js(`window.__simpleMotion && window.__simpleMotion.seek(${at}); true`);
      await settle();
      if (at !== t) await shot(null);
    }
    const buf = await shot(path.join(dir, `${name}-${t}.png`), clip);
    hashes.push(require("crypto").createHash("sha1").update(buf).digest("hex"));
  }
  await cdp("Animation.setPlaybackRate", { playbackRate: 1 });
  await cdp("Animation.disable");
  return { changed: true, ...shape, animations: list.length, longestMs, distinctFrames: new Set(hashes).size, what: [...new Set(list.map(a => `${a.kind}:${a.prop}:${a.end}`))].slice(0, 8), clip };
}
async function motion(col, mode) {
  const result = {};
  for (const [name, h] of Object.entries(MOTIONS)) {
    try { result[name] = await motionOne(col, mode, name, h); } catch (e) { result[name] = { error: e.message }; }
  }
  return result;
}

// ---- reduced motion / transparency ----
const BACKDROPS = `(() => { let n = 0; for (const r of __t.roots()) for (const e of r.querySelectorAll("*")) { const b = e.getBoundingClientRect(); if (b.width < 1 || b.height < 1) continue;
  for (const p of [null, "::before", "::after"]) { const f = getComputedStyle(e, p).backdropFilter; if (f && f !== "none") n++; } } return n; })()`;
async function reduced(col, mode) {
  const result = {};
  for (const [tag, features] of [["normal", []], ["reducedMotion", [{ name: "prefers-reduced-motion", value: "reduce" }]], ["reducedTransparency", [{ name: "prefers-reduced-transparency", value: "reduce" }]]]) {
    await cdp("Emulation.setEmulatedMedia", { features });
    const entry = {};
    for (const name of ["menu", "dialog"]) {
      await load(`${col}_${mode}_app`);
      // Our pages carry the product's root attributes; set the matching one too.
      const r = await target(OPEN[name]);
      await hover(r); await sleep(500);
      await cdp("Animation.enable");
      await cdp("Animation.setPlaybackRate", { playbackRate: 0.001 });
      await trigger(name, r); await sleep(150);
      const list = await animationsNow(5000);
      await cdp("Animation.setPlaybackRate", { playbackRate: 1 });
      await cdp("Animation.disable");
      await sleep(300);
      entry[name] = { longestMs: list.reduce((m, a) => Math.max(m, a.end), 0), backdropFilters: await js(BACKDROPS) };
    }
    result[tag] = entry;
  }
  await cdp("Emulation.setEmulatedMedia", { features: [] });
  return result;
}

// ---- frame time: drag the app window for 300 frames ----
async function frames(col, mode) {
  await load(`${col}_${mode}_app`);
  win.focus();
  const done = js(`new Promise(resolve => { const s = []; const w = __t.q("win"); let i = 0;
    const tick = t => { s.push(t); w.style.translate = Math.round(90 * Math.sin(i / 20)) + "px " + Math.round(40 * Math.sin(i / 31)) + "px"; if (++i <= 300) requestAnimationFrame(tick); else resolve(s); };
    requestAnimationFrame(tick); })`);
  let finished = false;
  done.then(() => { finished = true; });
  for (let i = 0; !finished && i < 3000; i++) { win.webContents.sendInputEvent({ type: "mouseMove", x: 200 + (i * 17) % 1000, y: 140 + (i * 11) % 600 }); await sleep(16); }
  const s = await done;
  const d = s.slice(1).map((t, i) => t - s[i]).slice(5).sort((a, b) => a - b);
  const at = p => Math.round(d[Math.min(d.length - 1, Math.floor(p * d.length))] * 100) / 100;
  const interval = 1000 / (screen.getPrimaryDisplay().displayFrequency || 60);
  return { p50: at(0.5), p95: at(0.95), max: at(1), samples: d.length, dropped: d.reduce((n, x) => n + Math.max(0, Math.round(x / interval) - 1), 0) };
}

// ---- montage: labelled grids of the captures ----
async function montage() {
  const host = path.join(out, "montage.html");
  fs.writeFileSync(host, "<!doctype html><meta charset=utf-8><body></body>");
  await win.loadFile(host);
  const url = f => fs.existsSync(f) ? pathToFileURL(f).href : null;
  const draw = async (file, title, cells, cw, ch, perRow) => {
    const data = await js(`(async () => {
      const cells = ${JSON.stringify(cells)}, cw = ${cw}, ch = ${ch}, n = ${perRow};
      const c = document.createElement("canvas"); c.width = cw * n; c.height = 30 + Math.ceil(cells.length / n) * (ch + 22);
      const g = c.getContext("2d"); g.fillStyle = "#808080"; g.fillRect(0, 0, c.width, c.height); g.fillStyle = "#000"; g.font = "bold 18px sans-serif"; g.fillText(${JSON.stringify(title)}, 8, 21);
      g.font = "14px sans-serif";
      for (let i = 0; i < cells.length; i++) {
        const x = (i % n) * cw, y = 30 + Math.floor(i / n) * (ch + 22);
        g.fillStyle = "#000"; g.fillText(cells[i].label, x + 6, y + 16);
        if (!cells[i].src) { g.fillText("(nothing captured)", x + 6, y + 40); continue; }
        const img = new Image(); img.src = cells[i].src; await img.decode();
        const k = Math.min((cw - 4) / img.width, ch / img.height, 1.5);
        g.drawImage(img, x + 2, y + 20, img.width * k, img.height * k);
      }
      return c.toDataURL("image/png").split(",")[1];
    })()`);
    fs.mkdirSync(path.dirname(file), { recursive: true });
    fs.writeFileSync(file, Buffer.from(data, "base64"));
  };
  const dir = path.join(out, "montage");
  for (const mode of ["light", "dark"]) {
    for (const view of ["app", "sheet", "stripes", "open_menu", "open_dialog", "open_toast"]) {
      const cells = cfg.columns.map(c => ({ label: c.label, src: url(path.join(out, c.id, mode, view + ".png")) }));
      await draw(path.join(dir, `${view}-${mode}.png`), `${view} (${mode})`, cells, 720, 450, 3);
    }
    for (const name of Object.keys(MOTIONS)) {
      const cells = cfg.columns.flatMap(c => TIMES.map(t => ({ label: `${t === 0 ? c.id + " " : ""}${t}ms`, src: url(path.join(out, c.id, mode, "motion", `${name}-${t}.png`)) })));
      await draw(path.join(dir, `motion-${name}-${mode}.png`), `${name} (${mode}): one row per column`, cells, 200, 140, TIMES.length);
    }
  }
}

function merge(key, value) {
  const file = path.join(out, "metrics.json");
  const m = fs.existsSync(file) ? JSON.parse(fs.readFileSync(file, "utf8")) : {};
  const [col, mode, field] = key;
  (((m[col] = m[col] || {})[mode] = m[col][mode] || {}))[field] = value;
  fs.writeFileSync(file, JSON.stringify(m, null, 1));
}

app.whenReady().then(async () => {
  // Keeps the display from going to sleep while a pass runs, for every column.
  // It does not wake a display that is already off; no input is simulated.
  powerSaveBlocker.start("prevent-display-sleep");
  const gpu = await app.getGPUInfo("complete").catch(e => ({ error: e.message }));
  merge(["_control", "gpu", "result"], { features: app.getGPUFeatureStatus(), renderer: gpu.auxAttributes && gpu.auxAttributes.glRenderer, devices: (gpu.gpuDevice || []).map(d => ({ vendorId: d.vendorId, deviceId: d.deviceId, driverVersion: d.driverVersion, active: d.active })) });
  const blocked = [];
  session.defaultSession.webRequest.onBeforeRequest((d, cb) => {
    const ok = /^(file|data|devtools|blob):/.test(d.url);
    if (!ok) blocked.push(d.url);
    cb({ cancel: !ok });
  });
  win = new BrowserWindow({ x: 0, y: 0, width: 1440, height: 900, useContentSize: true, frame: false, show: true, webPreferences: { backgroundThrottling: false } });
  win.webContents.on("console-message", e => { if (e.level === "error" || e.level === 3) problems.push("console: " + String(e.message).slice(0, 200)); });
  await win.loadURL("data:text/html,<p>start");
  win.webContents.debugger.attach("1.3");
  await cdp("Page.enable"); await cdp("DOM.enable"); await cdp("CSS.enable"); await cdp("Runtime.enable");
  if (PASS === "montage") await montage();
  else {
    if (PASS === "states") {
      const c = await control();
      merge(["_control", "hover", "result"], c);
      console.log("hover control", JSON.stringify(c));
      if (!c.pass) { console.error("hover control failed; states not measured"); app.exit(2); return; }
    }
    let cols = cfg.columns.map(c => c.id);
    const rot = Number(process.env.THEME_COMPARE_ROTATE || 0);
    cols = cols.slice(rot).concat(cols.slice(0, rot));
    const fn = { stills, contrast, states, motion, motiondrop: motionDrop, reduced, frames, keys }[PASS];
    for (const mode of ["light", "dark"]) for (const col of cols) {
      console.log(PASS, col, mode);
      try {
        const r = await fn(col, mode);
        if (r) merge([col, mode, PASS === "frames" ? "frames-" + process.env.THEME_COMPARE_RUN : PASS], r);
      } catch (e) { problems.push(`${PASS} ${col} ${mode}: ${e.message}`); console.error(e.message); }
    }
  }
  if (PASS === "frames") {
    merge(["_host", "run", "frames-" + process.env.THEME_COMPARE_RUN], { displayHz: screen.getPrimaryDisplay().displayFrequency, order: cfg.columns.length });
  }
  if (problems.length || blocked.length) fs.appendFileSync(path.join(out, "problems.log"), [`== ${PASS}`, ...new Set(problems), ...new Set(blocked.map(u => "blocked request: " + u)), ""].join("\n"));
  app.quit();
}).catch(e => { console.error(e); app.exit(1); });
