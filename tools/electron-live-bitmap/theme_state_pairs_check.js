#!/usr/bin/env node
"use strict";
// Gates G2 and G4 of the theme score sheet, measured on pixels: every control kind shows a keyboard focus mark, and every
// two states of a control kind differ. Run with Electron from the repository root:
//   electron tools/electron-live-bitmap/theme_state_pairs_check.js [--list]
// Each control stands alone in cells of the same size and ground, one cell per state, so that two cells compare directly.
const { app, BrowserWindow } = require("electron");
const path = require("path");
const repo = path.resolve(__dirname, "../..");
const { fullCss } = require(path.join(repo, "tools/theme-four-config/compose.js"));
const THEMES = ["liquid_dark", "liquid_light", "glass_dark", "glass_light"];
const LIST = process.argv.includes("--list");
const MIN_PIXELS = 12, MIN_STEP = 30; // at least 12 device pixels change by 30 of 765 or more
const W = 128, H = 72, SCALE = 2;
const HOVER = ' data-ui-hover="true"', PRESS = ' data-ui-hover="true" data-ui-pressed="true"', FOCUS = ' data-ui-focus-visible="true"';
// kind: [wrapper with @, markup with class hook {c} and attribute hook {a}, selected class or "", disabled: attributes or class]
// opt.focus: the renderer marks a focused field with this class (html_widgets.spl), not with the focus-visible attribute.
// opt.noPress: a text field has no pressed state of its own; pressing it focuses it. A menu bar item is never drawn selected.
const std = (wrap, html, sel, dis, opt = {}) => ({ wrap, html, sel, dis, opt });
const FIELD = { focus: " focused", noPress: true, error: true };
const KINDS = {
  "button": std("@", '<button class="widget-button{c}"{a}>Label</button>', " active", { a: " disabled" }),
  "primary button": std("@", '<button class="widget-button primary{c}"{a}>Label</button>', "", { a: " disabled" }),
  "danger button": std("@", '<button class="widget-button danger{c}"{a}>Label</button>', "", { a: " disabled" }),
  "outline button": std("@", '<button class="widget-button outline{c}"{a}>Label</button>', "", { a: " disabled" }),
  "text button": std("@", '<button class="widget-button text{c}"{a}>Label</button>', "", { a: " disabled" }),
  "check box": std("@", '<label class="widget-checkbox{c}"{a}><span class="check-box"></span><span>Label</span></label>', " checked", { a: " disabled" }),
  "radio": std("@", '<label class="widget-radio{c}"{a}><span class="radio-mark"></span><span>Label</span></label>', " checked", { a: " disabled" }),
  "switch": std("@", '<div class="widget-switch{c}"{a}><span class="switch-track"><span class="switch-thumb"></span></span></div>', " switch-on", { a: " disabled" }),
  "text field": std("@", '<input class="widget-input{c}"{a} value="Text">', "", { a: " disabled" }, FIELD),
  "dropdown": std("@", '<select class="widget-dropdown{c}"{a}><option>Label</option></select>', "", { a: " disabled" }, { focus: " focused", error: true }),
  "tab": std('<div class="widget-tabs">@</div>', '<span class="tab-item{c}"{a}>Label</span>', " active", { a: ' aria-disabled="true"' }),
  "segment": std('<div class="widget-segmented-control">@</div>', '<div class="segment-item{c}"{a}>Label</div>', " segment-active", { a: ' aria-disabled="true"' }),
  "pill": std('<div class="widget-selection-pill">@</div>', '<div class="pill-item{c}"{a}>Label</div>', " active", { a: ' aria-disabled="true"' }),
  "menu bar item": std('<div class="widget-menubar">@</div>', '<span class="menu-item{c}"{a}>Label</span>', "", { a: ' aria-disabled="true"' }),
  "menu item": std('<div class="widget-context-menu" style="position:static">@</div>', '<div class="context-item{c}"{a}>Label</div>', "", { a: ' aria-disabled="true"' }),
  "list row": std('<ul class="widget-list">@</ul>', '<li class="list-item{c}"{a}>Label</li>', " selected", { a: ' aria-disabled="true"' }),
  "tree row": std('<div class="widget-tree">@</div>', '<div class="tree-label{c}"{a}>Label</div>', "", null),
  "dock item": std('<div id="wm-taskbar" style="position:static;transform:none">@</div>', '<button class="wm-taskbar-item{c}"{a}>Label</button>', " active", null),
  "title button": std('<div class="wm-traffic-lights">@</div>', '<button class="wm-control-button{c}"{a}>-</button>', "", null),
};
function cells() {
  const out = [];
  for (const [kind, k] of Object.entries(KINDS)) {
    const states = [["rest", "", ""], ["hover", "", HOVER]];
    if (!k.opt.noPress) states.push(["pressed", "", PRESS]);
    states.push(["focus", k.opt.focus || "", k.opt.focus ? "" : FOCUS]);
    const f = c => [c + (k.opt.focus || ""), k.opt.focus ? "" : FOCUS];
    if (k.sel) states.push(["selected", k.sel, ""], ["selected + hover", k.sel, HOVER], ["selected + pressed", k.sel, PRESS], ["selected + focus", ...f(k.sel)]);
    if (k.opt.error) states.push(["error", " error", ""], ["error + hover", " error", HOVER], ["error + focus", ...f(" error")]);
    if (k.dis) states.push(["disabled", "", k.dis.a]);
    if (k.dis && k.sel) states.push(["selected + disabled", k.sel, k.dis.a]);
    if (k.dis && k.opt.error) states.push(["error + disabled", " error", k.dis.a]);
    for (const [state, c, a] of states) out.push({ kind, state, html: k.wrap.replace("@", k.html.replace("{c}", c).replace("{a}", a)) });
  }
  return out;
}
async function main() {
  const all = cells(), cols = 5, names = Object.keys(KINDS), KINDS_AT_ONCE = 4; // a window larger than the screen is captured only in part, so the page stays small
  const bands = Math.ceil(Math.max(...names.map(n => all.filter(c => c.kind === n).length)) / cols), ROWS = KINDS_AT_ONCE * bands;
  let kinds = [], list = [];

  const at = c => { const i = list.filter(d => d.kind === c.kind).indexOf(c); return { x: (i % cols) * W, y: (kinds.indexOf(c.kind) * bands + Math.floor(i / cols)) * H }; };
  let bad = 0, total = 0; const weakest = {};
  const check = (ok, name, info) => { total++; if (!ok) { bad++; console.log("FAIL - " + name + " :: " + info); } else if (LIST) console.log("ok   - " + name + " :: " + info); };
  // A misspelt custom property is dropped by the browser without a word.
  for (const theme of THEMES) {
    const css = fullCss(theme, repo, "").replace(/\/\*[\s\S]*?\*\//g, "");
    const defined = new Set([...css.matchAll(/(--[a-z0-9-]+)\s*:/g)].map(m => m[1]));
    const missing = new Set([...css.matchAll(/var\((--[a-z0-9-]+)\s*\)/g)].map(m => m[1]).filter(v => !defined.has(v)));
    check(missing.size === 0, `${theme}: every custom property in use is defined`, [...missing].join(" ") || "none missing");
  }
  const win = new BrowserWindow({ show: false, frame: false, enableLargerThanScreen: true, width: cols * W, height: ROWS * H, useContentSize: true, webPreferences: { offscreen: true, sandbox: true } });
  for (const theme of THEMES) for (let start = 0; start < names.length; start += KINDS_AT_ONCE) {
    kinds = names.slice(start, start + KINDS_AT_ONCE); list = all.filter(c => kinds.includes(c.kind));
    const css = fullCss(theme, repo, "*,*::before,*::after{animation:none!important;transition:none!important}");
    const html = `<!DOCTYPE html><html data-wm-theme="${theme}"><head><meta charset="utf-8"><style>${css}</style></head><body style="margin:0;background:var(--ui-solid-shell);overflow:hidden">` +
      list.map(c => { const p = at(c); return `<div style="position:absolute;left:${p.x}px;top:${p.y}px;width:${W}px;height:${H}px;box-sizing:border-box;padding:14px;overflow:hidden">${c.html}</div>`; }).join("") + "</body></html>";
    const file = path.join(app.getPath("temp"), `theme_state_pairs_${process.pid}.html`);
    require("fs").writeFileSync(file, html);
    await win.loadFile(file);
    require("fs").unlinkSync(file);
    await win.webContents.executeJavaScript("document.fonts.ready.then(()=>new Promise(r=>setTimeout(r,400)))");
    const img = await win.webContents.capturePage({ x: 0, y: 0, width: cols * W, height: ROWS * H });
    const size = img.getSize(), px = img.toBitmap(), s = SCALE;
    if (size.width !== cols * W * s || size.height !== ROWS * H * s) throw new Error("the capture is cut: " + JSON.stringify(size));
    const cell = c => { const p = at(c); return { x: Math.round(p.x * s), y: Math.round(p.y * s) }; };
    const diff = (a, b) => { let n = 0, max = 0; const A = cell(a), B = cell(b);
      for (let y = 0; y < Math.round(H * s); y++) for (let x = 0; x < Math.round(W * s); x++) {
        const i = ((A.y + y) * size.width + A.x + x) * 4, j = ((B.y + y) * size.width + B.x + x) * 4;
        const d = Math.abs(px[i] - px[j]) + Math.abs(px[i + 1] - px[j + 1]) + Math.abs(px[i + 2] - px[j + 2]);
        if (d >= MIN_STEP) n++; if (d > max) max = d; } return { n, max }; };
    const lin = v => { v /= 255; return v <= 0.04045 ? v / 12.92 : Math.pow((v + 0.055) / 1.055, 2.4); };
    const lum = i => 0.2126 * lin(px[i + 2]) + 0.7152 * lin(px[i + 1]) + 0.0722 * lin(px[i]);
    // Focus: enough pixels change by 3:1 or more against the same pixel at rest.
    const mark = (a, b) => { let n = 0; const A = cell(a), B = cell(b);
      for (let y = 0; y < Math.round(H * s); y++) for (let x = 0; x < Math.round(W * s); x++) {
        const p = lum(((A.y + y) * size.width + A.x + x) * 4), q = lum(((B.y + y) * size.width + B.x + x) * 4);
        if ((Math.max(p, q) + 0.05) / (Math.min(p, q) + 0.05) >= 3) n++; } return n; };
    for (const kind of kinds) {
      const own = list.filter(c => c.kind === kind), get = st => own.find(c => c.state === st);
      const f = mark(get("rest"), get("focus")); check(f >= 40 * s, `${theme}: ${kind}: keyboard focus mark`, `${f} pixels at 3:1 or more`);
        if (get("error")) { const e = mark(get("error"), get("error + focus")); check(e >= 40 * s, `${theme}: ${kind}: focus mark on the one with an error`, `${e} pixels at 3:1 or more`); }
      if (get("selected")) { const g = mark(get("selected"), get("selected + focus")); check(g >= 40 * s, `${theme}: ${kind}: focus mark on the selected one`, `${g} pixels at 3:1 or more`); }
      for (let i = 0; i < own.length; i++) for (let j = i + 1; j < own.length; j++) {
        const d = diff(own[i], own[j]); check(d.n >= MIN_PIXELS * s, `${theme}: ${kind}: ${own[i].state} and ${own[j].state} differ`, `${d.n} pixels, largest step ${d.max} of 765`);
        if (!weakest[theme] || d.max < weakest[theme].max) weakest[theme] = { max: d.max, n: d.n, what: `${kind}: ${own[i].state} / ${own[j].state}` };
      }
    }
  }
  for (const [t, w] of Object.entries(weakest)) console.log(`weakest pair, ${t}: ${w.what}, largest step ${w.max} of 765 on ${w.n} pixels`);
  console.log(`${total - bad}/${total} passed (${names.length} control kinds, ${THEMES.length} themes)`);
  app.exit(bad ? 1 : 0);
}
app.commandLine.appendSwitch("force-device-scale-factor", String(SCALE));
app.disableHardwareAcceleration();
app.whenReady().then(main).catch(e => { console.error(e && e.stack || e); app.exit(2); });
