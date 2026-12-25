#!/usr/bin/env node
"use strict";
// Computed-style and pixel checks for the four theme configs (liquid/glass x light/dark).
// Run with Electron from the repository root:
//   electron tools/electron-live-bitmap/theme_four_config_state_check.js [--root <dir holding config/themes>]
// Each check is a regression test for a finding of the 2026-12-22 review: it fails on the CSS before the fix.
// The page is the structural adapter of src/app/ui.web/html_css.spl plus the package files in loader order.

const { app, BrowserWindow } = require("electron");
const fs = require("fs");
const path = require("path");

const repo = path.resolve(__dirname, "../..");
const args = process.argv.slice(2);
const rootArg = args.indexOf("--root");
const themeRoot = rootArg >= 0 ? path.resolve(args[rootArg + 1]) : repo;
const THEMES = ["liquid_dark", "liquid_light", "glass_dark", "glass_light"];

function adapterCss() {
  const spl = fs.readFileSync(path.join(repo, "src/app/ui.web/html_css.spl"), "utf8");
  const parts = [...spl.matchAll(/^ {4}parts\.push\("((?:[^"\\]|\\.)*)"\)\r?$/gm)].map(m => JSON.parse('"' + m[1].replace(/\\'/g, "'") + '"'));
  if (parts.length < 40) throw new Error("html_css.spl adapter shape changed");
  return parts.join("");
}
function packageCss(theme) {
  const read = p => { try { return fs.readFileSync(path.join(themeRoot, p), "utf8"); } catch (e) { return ""; } };
  const family = theme.startsWith("liquid") ? "liquid" : "glass";
  return [read(`config/themes/families/${family}/shape.css`), read(`config/themes/families/${family}/widgets/defaults.css`), read(`config/themes/${theme}/base.css`)].join("\n");
}

const BODY = `
<div id="app">
<div class="widget-command-bar" id="bar"><button class="widget-button" id="b_rest">Rest</button><button class="widget-button" id="b_hover" data-ui-hover="true">Hover</button><button class="widget-button active" id="b_sel">Selected</button></div>
<div class="widget-statusbar" id="sbar"><span class="status-left" id="lbl_status">Ready</span><span class="status-right">x</span></div>
<div class="widget-menubar"><span class="menu-item" id="f_menu">File</span></div>
<div class="widget-tabs"><span class="tab-item" id="f_tab">One</span><span class="tab-item active">Two</span></div>
<div class="widget-tab-bar"><div class="tab-bar-item" id="f_tabbar"><span class="tab-bar-label">Home</span></div></div>
<div class="widget-workspace-tabs"><div class="ws-tab" id="f_ws">Editor</div></div>
<div class="layout-hbox"><button class="widget-button active" id="f_active">Active</button><div class="widget-segmented-control"><div class="segment-item" id="f_seg">Day</div></div>
<div class="widget-selection-pill"><div class="pill-item" id="f_pill">All</div></div><div class="widget-utility-rail"><div class="rail-icon active" id="f_rail">*</div></div>
<button class="wm-top-menu-item primary" id="f_top">Simple</button><div class="wm-taskbar-item" id="f_task">Files</div></div>
<div class="widget-segmented-control" id="pill_strip" data-ui-pill="on"><div class="segment-item active" id="pill_active" data-ui-hover="true">A</div><div class="segment-item">B</div></div>
<select class="widget-dropdown" id="dd"><option>One</option></select>
<div class="widget-card" style="width:420px"><div class="card-content"><input type="text" class="widget-input" id="h_in" value="Text"><textarea class="widget-textarea" id="h_ta">Notes</textarea><select class="widget-dropdown" id="h_sel"><option>One</option></select><div class="widget-tabs"><span class="tab-item" id="h_tab">One</span><span class="tab-item active">Two</span></div><div class="widget-tabs"><span class="tab-item" id="d_tab" aria-disabled="true">Off</span><span class="tab-item" id="d_tab_ref">On</span></div><div class="widget-tab-bar"><div class="tab-bar-item" id="d_tabbar" aria-disabled="true"><span class="tab-bar-label">Off</span></div></div><div class="widget-workspace-tabs"><div class="ws-tab" id="d_ws" aria-disabled="true">Off</div></div><div class="widget-switch" id="k_sw" tabindex="0" role="switch"><span class="switch-label">S</span><div class="switch-track"><div class="switch-thumb"></div></div></div><div class="widget-checkbox" id="k_cb" tabindex="0" role="checkbox"><div class="check-box"></div><span>C</span></div><div class="widget-radio-group" role="radiogroup"><div class="widget-radio-option" id="k_ra" tabindex="0" role="radio"><div class="radio-mark"></div><span>R</span></div></div><div class="widget-tabs" role="tablist"><span class="tab-item" id="k_tab" tabindex="0" role="tab">T</span><span class="tab-item active" tabindex="-1" role="tab">U</span></div><div class="widget-segmented-control"><div class="segment-item" id="d_seg" aria-disabled="true" tabindex="-1">Off</div></div><div class="widget-selection-pill"><div class="pill-item" id="d_pill" aria-disabled="true" tabindex="-1">Off</div></div><div class="widget-utility-rail"><div class="rail-icon" id="d_rail" aria-disabled="true" tabindex="-1">x</div></div><ul class="widget-list"><li class="list-item" id="d_row" aria-disabled="true" tabindex="-1">Off</li></ul><div class="widget-menubar"><span class="menu-item has-submenu" id="d_menu" aria-disabled="true" tabindex="-1" data-ui-hover="true">Off<div class="menu-submenu" id="d_sub"><div class="submenu-item" id="d_subitem" aria-disabled="true" tabindex="-1">x</div></div></span></div><div class="widget-radio-group disabled" role="radiogroup"><div class="widget-radio-option" id="d_ra_in_group" aria-disabled="true"><div class="radio-mark"></div><span>R</span></div></div><div class="widget-radio-group" role="radiogroup"><div class="widget-radio-option" id="d_ra" aria-disabled="true"><div class="radio-mark"></div><span>R</span></div></div><div class="widget-checkbox disabled" id="x_cb" aria-disabled="true"><div class="check-box"></div><span>Off</span></div><div class="widget-switch disabled" id="x_sw" aria-disabled="true"><span class="switch-label">Off</span><div class="switch-track"><div class="switch-thumb"></div></div></div><button class="widget-button" id="x_btn" disabled>Off</button><input type="text" class="widget-input" id="x_in" value="Off" disabled><input type="text" class="widget-input" id="k_in" value="Text"><div class="widget-segmented-control"><div class="segment-item" id="h_seg">Day</div><div class="segment-item segment-active">Week</div></div><div class="widget-selection-pill"><div class="pill-item" id="h_pill">All</div></div><ul class="widget-list"><li class="list-item" id="h_row">Row</li></ul></div></div>
<div class="wm-window focused" style="position:relative;width:420px;height:120px;display:flex;flex-direction:column" id="w_tabs"><div class="wm-titlebar"><span class="wm-title">Tabs</span></div><div class="wm-body"><div class="widget-command-bar"></div><h2 class="widget-heading" id="w_head">Heading</h2><div class="widget-tabs"><span class="tab-item" id="w_tab">One</span><span class="tab-item active" id="w_tab_sel">Two</span></div></div></div>
<div class="wm-window focused" style="position:relative;width:300px;height:80px"><div class="wm-titlebar"><div class="wm-traffic-lights"><button class="wm-btn-close"></button><button class="wm-btn-minimize"></button><button class="wm-btn-maximize" id="max"></button></div></div></div>
</div>`;

const RING = /0px 0px 0px 2px.*0px 0px 0px [45]px/;
const lin = v => { const s = v / 255; return s <= 0.04045 ? s / 12.92 : Math.pow((s + 0.055) / 1.055, 2.4); };
const lum = c => 0.2126 * lin(c[0]) + 0.7152 * lin(c[1]) + 0.0722 * lin(c[2]);
const ratio = (a, b) => { const x = lum(a), y = lum(b); return (Math.max(x, y) + 0.05) / (Math.min(x, y) + 0.05); };

async function main() {
  await app.whenReady();
  const win = new BrowserWindow({ width: 900, height: 700, show: false, webPreferences: { offscreen: true } });
  const js = code => win.webContents.executeJavaScript(code);
  const adapter = adapterCss();
  let failed = 0, total = 0;
  const check = (ok, name, detail) => { total++; if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"} - ${name}${ok ? "" : " :: " + detail}`); };
  const tmp = path.join(app.getPath("temp"), "theme_four_config_state_check");
  fs.mkdirSync(tmp, { recursive: true });
  for (const theme of THEMES) {
    const dark = theme.endsWith("dark");
    // Worst-case backdrop of the contrast proof: white behind dark themes, black behind light ones.
    const html = `<!DOCTYPE html><html><head><meta charset="utf-8"><style>${adapter}\n${packageCss(theme)}</style>
<style id="backdrop">html, body { background: ${dark ? "#ffffff" : "#000000"} !important; } body::before, body::after { display: none !important; }</style><style>
#app { padding: 0 !important; gap: 8px; } #bar { border-radius: 0 !important; }</style><style id="still">* { transition: none !important; animation: none !important; }</style></head><body>${BODY}</body></html>`;
    const file = path.join(tmp, theme + ".html");
    fs.writeFileSync(file, html);
    await win.loadFile(file);
    await js("new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => r(true))))");

    // Finding 1: the focus ring must survive the later box-shadow resets, at rest and while hovered.
    const rings = await js(`(() => { const out = {}; for (const id of ["f_menu", "f_tab", "f_tabbar", "f_ws", "f_active", "f_seg", "f_pill", "f_rail", "f_top", "f_task"]) {
      const el = document.getElementById(id); el.setAttribute("data-ui-focus-visible", "true"); out[id + " at rest"] = getComputedStyle(el).boxShadow;
      el.setAttribute("data-ui-hover", "true"); out[id + " hovered"] = getComputedStyle(el).boxShadow; el.removeAttribute("data-ui-hover"); el.removeAttribute("data-ui-focus-visible"); } return out; })()`);
    for (const [k, v] of Object.entries(rings)) check(RING.test(v), `${theme}: focus ring on ${k}`, v);

    // Finding 9: while the pill exists, a hovered active item paints no fill of its own, only the thin hover layer (17.26).
    const pill = await js(`(() => { const cs = getComputedStyle(document.getElementById("pill_active")); return { bg: cs.backgroundColor, img: cs.backgroundImage, border: cs.borderTopColor }; })()`);
    check(pill.bg === "rgba(0, 0, 0, 0)" && /^linear-gradient\((rgba\([^)]*, 0\.07\)), \1\)$/.test(pill.img) && pill.border === "rgba(0, 0, 0, 0)", `${theme}: hovered active item under the pill has no second fill, only the hover layer`, JSON.stringify(pill));

    // Finding 6: drawn glyphs stay in increased contrast, in both forms.
    const glyphs = `(() => ({ max: getComputedStyle(document.getElementById("max"), "::after").backgroundImage, dd: getComputedStyle(document.getElementById("dd")).backgroundImage }))()`;
    await js(`document.documentElement.setAttribute("data-wm-contrast", "more")`);
    const g1 = await js(glyphs);
    check(g1.max !== "none" && g1.dd !== "none", `${theme}: maximize glyph and select arrow kept under data-wm-contrast="more"`, JSON.stringify(g1).slice(0, 160));
    await js(`document.documentElement.removeAttribute("data-wm-contrast")`);
    try {
      win.webContents.debugger.attach("1.3");
      await win.webContents.debugger.sendCommand("Emulation.setEmulatedMedia", { features: [{ name: "prefers-contrast", value: "more" }] });
      const g2 = await js(glyphs);
      check(g2.max !== "none" && g2.dd !== "none", `${theme}: the same under @media (prefers-contrast: more)`, JSON.stringify(g2).slice(0, 160));
      await win.webContents.debugger.sendCommand("Emulation.setEmulatedMedia", { features: [{ name: "prefers-contrast", value: "no-preference" }, { name: "forced-colors", value: "active" }] });
      const g3 = await js(`(() => { const m = getComputedStyle(document.getElementById("max"), "::after"); const d = getComputedStyle(document.getElementById("dd")); return { border: m.borderTopWidth, img: m.backgroundImage, appearance: d.appearance }; })()`);
      check((g3.border === "1px" || g3.img !== "none") && g3.appearance !== "none", `${theme}: forced colours keep a maximize box and a select arrow`, JSON.stringify(g3));
      await win.webContents.debugger.sendCommand("Emulation.setEmulatedMedia", { features: [{ name: "forced-colors", value: "none" }] });
      win.webContents.debugger.detach();
    } catch (e) {
      check(false, `${theme}: media emulation`, String(e));
      try { win.webContents.debugger.detach(); } catch (_) { /* not attached */ }
    }

    // Finding 5: control labels under the sheen, measured from pixels over the worst-case backdrop.
    await js("new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => r(true))))");
    const rects = await js(`(() => { const out = {}; for (const id of ["b_rest", "b_hover", "b_sel", "lbl_status", "f_menu"]) { const el = document.getElementById(id); const r = el.getBoundingClientRect(); out[id] = { x: r.left, y: r.top, w: r.width, h: r.height, color: getComputedStyle(el).color }; } return out; })()`);
    const image = await win.webContents.capturePage();
    const size = image.getSize(); const bmp = image.toBitmap(); const scale = size.width / 900;
    const px = (x, y) => { const i = (Math.round(y * scale) * size.width + Math.round(x * scale)) * 4; return [bmp[i + 2], bmp[i + 1], bmp[i]]; };
    check(size.width > 0 && bmp.length > 0, `${theme}: capture is not empty`, JSON.stringify(size));
    for (const [id, r] of Object.entries(rects)) {
      const fg = r.color.match(/\d+/g).slice(0, 3).map(Number);
      // Above, beside and below the label: the label itself is never sampled.
      // Labels on the shell (status text, menu item) are measured on their plate (or the bare shell in glass), in the rows above and below the glyphs.
      const samples = id.startsWith("b_") ? [px(r.x + r.w / 2, r.y + 4), px(r.x + 9, r.y + r.h / 2), px(r.x + r.w / 2, r.y + r.h - 4)] : [px(r.x + r.w / 2, r.y + 1), px(r.x + r.w / 2, r.y + r.h - 2)];
      const worst = Math.min(...samples.map(s => ratio(fg, s)));
      check(worst >= 4.5, `${theme}: label of ${id} against its rendered fill or plate over the worst-case backdrop is ${worst.toFixed(2)}:1 (need 4.5)`, JSON.stringify(samples));
    }
    // A hover must be seen: at least 40 pixels of the control change by more than 24 levels in sum (a change of 6
    // levels exists in the style sheet and is invisible on the screen). Fields change their edge, so text contrast stays.
    const grab = async () => { await js("new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => r(1))))"); const im = await win.webContents.capturePage(); return { w: im.getSize().width, b: im.toBitmap() }; };
    // Each control stands where it is used: fields, tabs, rows and trays on a card, bar items on their bar.
    // Both backdrops count: the worst one of the contrast rule, and one like the theme's own wallpaper (bright behind a
    // light theme, dark behind a dark one), where a white hover tint on a white pane changes almost nothing.
    for (const behind of ["worst", "own"]) {
    // "own" is the page as the application shows it: the theme's wallpaper, nothing forced behind it.
    await js(`(() => { document.getElementById("backdrop").disabled = ${behind === "own"}; return true; })()`);
    for (const id of ["h_in", "h_ta", "h_sel", "h_tab", "w_tab", "h_seg", "h_pill", "h_row", "f_menu", "f_ws", "f_tabbar"]) {
      const r = await js(`(() => { const e = document.getElementById("${id}"); e.scrollIntoView({ block: "center" }); const q = e.getBoundingClientRect(); return { x: q.left, y: q.top, w: q.width, h: q.height }; })()`);
      const a = await grab();
      await js(`document.getElementById("${id}").setAttribute("data-ui-hover", "true")`);
      const b = await grab();
      await js(`document.getElementById("${id}").removeAttribute("data-ui-hover")`);
      const k = a.w / 900; let n = 0, max = 0;
      for (let y = Math.max(0, Math.floor((r.y - 6) * k)); y < Math.ceil((r.y + r.h + 6) * k); y++) for (let x = Math.max(0, Math.floor((r.x - 6) * k)); x < Math.ceil((r.x + r.w + 6) * k); x++) {
        const i = (y * a.w + x) * 4; if (i + 2 >= a.b.length) continue;
        const d = Math.abs(a.b[i] - b.b[i]) + Math.abs(a.b[i + 1] - b.b[i + 1]) + Math.abs(a.b[i + 2] - b.b[i + 2]); if (d > max) max = d; if (d > 24) n++;
      }
      check(n >= 40, `${theme}: hover on #${id} is visible over the ${behind} backdrop`, `${n} pixels over 24, largest change ${max}`);
      // An unselected tab, segment or pill: not only just above the threshold on the application's own surface.
      if (behind === "own" && /^(h_tab|w_tab|h_seg|h_pill)$/.test(id)) check(max >= 45, `${theme}: hover on #${id} is clear on the real surface`, `largest change ${max} of 765, ${n} pixels over 24`);
    }
    }
    const tabs = await js(`(() => { const u = document.getElementById("w_tab"), s = document.getElementById("w_tab_sel"); u.setAttribute("data-ui-hover", "true");
      const a = getComputedStyle(u), b = getComputedStyle(s); const out = { hoverFill: a.backgroundColor, selectedFill: b.backgroundColor, hoverWeight: a.fontWeight, selectedWeight: b.fontWeight, hoverMark: a.boxShadow, selectedMark: b.boxShadow }; u.removeAttribute("data-ui-hover"); return out; })()`);
    check(tabs.hoverFill !== "rgba(0, 0, 0, 0)" && (tabs.hoverFill !== tabs.selectedFill || tabs.hoverMark !== tabs.selectedMark) && tabs.hoverWeight !== tabs.selectedWeight, `${theme}: a hovered tab is not mistaken for the selected one`, JSON.stringify(tabs));
    await js(`(() => { document.getElementById("backdrop").disabled = false; return true; })()`);
    // A disabled tab (aria-disabled="true") looks disabled, shows the default cursor and has no hover or pressed state.
    for (const id of ["d_tab", "d_tabbar", "d_ws"]) {
      const r = await js(`(() => { const e = document.getElementById("${id}"); e.scrollIntoView({ block: "center" }); const q = e.getBoundingClientRect(); const c = getComputedStyle(e); return { x: q.left, y: q.top, w: q.width, h: q.height, opacity: c.opacity, cursor: c.cursor }; })()`);
      const a = await grab(); let worst = 0;
      for (const attr of ["data-ui-hover", "data-ui-pressed"]) {
        await js(`document.getElementById("${id}").setAttribute("${attr}", "true")`);
        const b = await grab();
        await js(`document.getElementById("${id}").removeAttribute("${attr}")`);
        const k = a.w / 900;
        for (let y = Math.max(0, Math.floor((r.y - 6) * k)); y < Math.ceil((r.y + r.h + 6) * k); y++) for (let x = Math.max(0, Math.floor((r.x - 6) * k)); x < Math.ceil((r.x + r.w + 6) * k); x++) {
          const i = (y * a.w + x) * 4; if (i + 2 >= a.b.length) continue;
          worst = Math.max(worst, Math.abs(a.b[i] - b.b[i]) + Math.abs(a.b[i + 1] - b.b[i + 1]) + Math.abs(a.b[i + 2] - b.b[i + 2]));
        }
      }
      check(Number(r.opacity) === (theme.endsWith("_dark") ? 0.55 : 0.62) && r.cursor === "default" && worst === 0, `${theme}: disabled #${id} looks disabled and does not react to hover or press`, JSON.stringify({ opacity: r.opacity, cursor: r.cursor, largestChange: worst }));
    }
    // Keyboard focus (the page is focused, a Tab key is sent, each control is focused as the keyboard would): one mark per control. The ring is on the mark of a toggle and on the
    // tab itself; the row of a toggle shows no second outline of the browser.
    // A hidden window has no page focus, and :focus never matches without it: focus is emulated for this block.
    try { win.webContents.debugger.attach("1.3"); } catch (_) { /* attached */ }
    await win.webContents.debugger.sendCommand("Emulation.setFocusEmulationEnabled", { enabled: true });
    win.webContents.focus();
    win.webContents.sendInputEvent({ type: "keyDown", keyCode: "Tab" }); win.webContents.sendInputEvent({ type: "keyUp", keyCode: "Tab" });
    const kb = await js(`(async () => { const out = {}; const raf2 = () => new Promise(f => requestAnimationFrame(() => requestAnimationFrame(f)));
      for (const [id, mark] of [["k_sw", ".switch-track"], ["k_cb", ".check-box"], ["k_ra", ".radio-mark"], ["k_tab", ""]]) { const e = document.getElementById(id); e.focus({ focusVisible: true }); await raf2(); /* The first focus after focus emulation is switched on can come a few frames late: wait for the state, not for a fixed time. */ for (let i = 0; i < 60 && !e.matches(":focus"); i++) { e.focus({ focusVisible: true }); await raf2(); }
        const row = getComputedStyle(e), m = getComputedStyle(mark ? e.querySelector(mark) : e);
        out[id] = { focusVisible: e.matches(":focus-visible"), rowOutline: row.outlineStyle + " " + row.outlineColor, ring: m.boxShadow }; e.blur(); }
      return out; })()`);
    try { await win.webContents.debugger.sendCommand("Emulation.setFocusEmulationEnabled", { enabled: false }); win.webContents.debugger.detach(); } catch (_) { /* not attached */ }
    try { win.webContents.debugger.attach("1.3"); } catch (_) { /* attached */ }
    await win.webContents.debugger.sendCommand("Emulation.setFocusEmulationEnabled", { enabled: true });
    const fld = await js(`(async () => { const e = document.getElementById("k_in"); e.focus({ focusVisible: true }); await new Promise(f => requestAnimationFrame(() => requestAnimationFrame(f))); const s = getComputedStyle(e);
      const out = { focused: e.matches(":focus"), border: s.borderTopColor, borderWidth: s.borderTopWidth, shadow: s.boxShadow, outline: s.outlineStyle + " " + s.outlineColor, fill: s.backgroundColor }; e.blur(); return out; })()`);
    try { await win.webContents.debugger.sendCommand("Emulation.setFocusEmulationEnabled", { enabled: false }); win.webContents.debugger.detach(); } catch (_) { /* not attached */ }
    // One ring: the border in the ring colour and one pixel of the same colour directly outside it, with no gap line
    // before it. A further layer may only be the dark outer edge (another colour), never a second accent line.
    { const layers = fld.shadow === "none" ? [] : fld.shadow.split(/,(?![^(]*\))/).map(s => s.trim()); const accent = layers.filter(l => l.startsWith(fld.border));
      const one = accent.length === 1 && layers[0] === accent[0] && /0px 0px 0px 1px$/.test(accent[0]) && layers.length <= 2;
      check(fld.focused && one && (/^none/.test(fld.outline) || /rgba\(0, 0, 0, 0\)$/.test(fld.outline)), `${theme}: a focused field shows one ring`, JSON.stringify(fld)); }
    for (const [id, v] of Object.entries(kb)) check(v.focusVisible && RING.test(v.ring) && (/^none/.test(v.rowOutline) || /rgba\(0, 0, 0, 0\)$/.test(v.rowOutline)), `${theme}: keyboard focus on #${id} shows the ring and no second outline`, JSON.stringify(v));
    // The other group items the renderer disables by aria-disabled alone: dimmed once, and out of reach of the pointer,
    // so no hover or pressed state can show. A disabled menu item does not open its submenu.
    const dis = await js(`(() => { const out = {}; for (const id of ["d_seg", "d_pill", "d_rail", "d_row", "d_menu", "d_ra", "d_ra_in_group"]) { const e = document.getElementById(id); const s = getComputedStyle(e); let eff = 1; for (let n = e; n && n.nodeType === 1; n = n.parentElement) eff *= Number(getComputedStyle(n).opacity); out[id] = { opacity: Math.round(eff * 100) / 100, pointer: s.pointerEvents }; }
      out.submenu = getComputedStyle(document.getElementById("d_sub")).display; return out; })()`);
    for (const id of ["d_seg", "d_pill", "d_rail", "d_row", "d_menu", "d_ra", "d_ra_in_group"]) check(dis[id].opacity === (theme.endsWith("_dark") ? 0.55 : 0.62) && dis[id].pointer === "none", `${theme}: disabled #${id} is dimmed once and takes no pointer`, JSON.stringify(dis[id]));
    check(dis.submenu === "none", `${theme}: a disabled menu item keeps its submenu closed`, dis.submenu);
    // A disabled control does not change at all under a real pointer: moved onto it, then pressed.
    for (const id of ["x_cb", "x_sw", "x_btn", "x_in", "d_seg", "d_row"]) {
      const r = await js(`(() => { const e = document.getElementById("${id}"); e.scrollIntoView({ block: "center" }); const q = e.getBoundingClientRect(); return { x: q.left, y: q.top, w: q.width, h: q.height }; })()`);
      win.webContents.sendInputEvent({ type: "mouseMove", x: 2, y: 2 });
      const a = await grab(); let worst = 0;
      const cx = Math.round(r.x + Math.min(r.w / 2, 14)), cy = Math.round(r.y + r.h / 2);
      const diff = b => { const k = a.w / 900; let m = 0; for (let y = Math.max(0, Math.floor((r.y - 8) * k)); y < Math.ceil((r.y + r.h + 8) * k); y++) for (let x = Math.max(0, Math.floor((r.x - 8) * k)); x < Math.ceil((r.x + r.w + 8) * k); x++) { const i = (y * a.w + x) * 4; if (i + 2 >= a.b.length) continue; m = Math.max(m, Math.abs(a.b[i] - b.b[i]) + Math.abs(a.b[i + 1] - b.b[i + 1]) + Math.abs(a.b[i + 2] - b.b[i + 2])); } return m; };
      win.webContents.sendInputEvent({ type: "mouseMove", x: cx, y: cy }); await new Promise(f => setTimeout(f, 120));
      worst = Math.max(worst, diff(await grab()));
      win.webContents.sendInputEvent({ type: "mouseDown", x: cx, y: cy, button: "left", clickCount: 1 }); await new Promise(f => setTimeout(f, 120));
      worst = Math.max(worst, diff(await grab()));
      win.webContents.sendInputEvent({ type: "mouseUp", x: cx, y: cy, button: "left", clickCount: 1 }); win.webContents.sendInputEvent({ type: "mouseMove", x: 2, y: 2 }); await new Promise(f => setTimeout(f, 60));
      check(worst === 0, `${theme}: disabled #${id} does not change under the pointer`, `largest change ${worst}`);
    }
    // The pointer test itself works: the same move changes an enabled field.
    { const r = await js(`(() => { const e = document.getElementById("h_in"); e.scrollIntoView({ block: "center" }); const q = e.getBoundingClientRect(); return { x: q.left, y: q.top, w: q.width, h: q.height }; })()`);
      win.webContents.sendInputEvent({ type: "mouseMove", x: 2, y: 2 }); const a = await grab();
      win.webContents.sendInputEvent({ type: "mouseMove", x: Math.round(r.x + 14), y: Math.round(r.y + r.h / 2) }); await new Promise(f => setTimeout(f, 120)); const b = await grab();
      win.webContents.sendInputEvent({ type: "mouseMove", x: 2, y: 2 });
      let m = 0; const k = a.w / 900; for (let y = Math.max(0, Math.floor((r.y - 4) * k)); y < Math.ceil((r.y + r.h + 4) * k); y++) for (let x = Math.floor(r.x * k); x < Math.ceil((r.x + r.w) * k); x++) { const i = (y * a.w + x) * 4; if (i + 2 >= a.b.length) continue; m = Math.max(m, Math.abs(a.b[i] - b.b[i]) + Math.abs(a.b[i + 1] - b.b[i + 1]) + Math.abs(a.b[i + 2] - b.b[i + 2])); }
      check(m > 24, `${theme}: the real pointer does reach an enabled field (control of the test above)`, `largest change ${m}`); }
    // A pressed tab is clearly stronger than a hovered one, on the page as the application shows it.
    await js(`(() => { document.getElementById("backdrop").disabled = true; return true; })()`);
    for (const id of ["w_tab", "h_seg"]) {
      const r = await js(`(() => { const e = document.getElementById("${id}"); e.scrollIntoView({ block: "center" }); e.setAttribute("data-ui-hover", "true"); const q = e.getBoundingClientRect(); return { x: q.left, y: q.top, w: q.width, h: q.height }; })()`);
      const a = await grab();
      await js(`document.getElementById("${id}").setAttribute("data-ui-pressed", "true")`);
      const b = await grab();
      await js(`(e => { e.removeAttribute("data-ui-hover"); e.removeAttribute("data-ui-pressed"); })(document.getElementById("${id}"))`);
      let m = 0, n = 0; const k = a.w / 900; for (let y = Math.max(0, Math.floor(r.y * k)); y < Math.ceil((r.y + r.h) * k); y++) for (let x = Math.floor(r.x * k); x < Math.ceil((r.x + r.w) * k); x++) { const i = (y * a.w + x) * 4; if (i + 2 >= a.b.length) continue; const d = Math.abs(a.b[i] - b.b[i]) + Math.abs(a.b[i + 1] - b.b[i + 1]) + Math.abs(a.b[i + 2] - b.b[i + 2]); m = Math.max(m, d); if (d > 24) n++; }
      check(m >= 45 && n >= 40, `${theme}: pressed #${id} is clearly stronger than hovered`, `largest change ${m} of 765, ${n} pixels over 24`);
    }
    await js(`(() => { document.getElementById("backdrop").disabled = false; return true; })()`);
    // A heading on the shell of a window: its rule is straight and as wide as the column, not a bent line under the text.
    const head = await js(`(() => { const h = document.getElementById("w_head"); const s = getComputedStyle(h); return { radius: s.borderBottomLeftRadius, width: Math.round(h.getBoundingClientRect().width), column: Math.round(h.parentElement.getBoundingClientRect().width - parseFloat(getComputedStyle(h.parentElement).paddingLeft) - parseFloat(getComputedStyle(h.parentElement).paddingRight)), line: s.borderBottomWidth, padBottom: s.paddingBottom }; })()`);
    // Glass is frozen byte for byte: its heading still has the 4 px plate radius and no gap above the rule (open item),
    // so only the width is asserted there.
    const liquidHead = theme.startsWith("liquid") ? head.radius === "0px" && head.padBottom === "8px" : true;
    check(liquidHead && head.column - head.width <= 12 && head.line === "1px", `${theme}: a heading on the shell has a straight rule over the column`, JSON.stringify(head));
    // The separator under the title strip of a focused window: the structural rule and the package rule give the same.
    const sep = await js(`(() => { const w = document.getElementById("w_tabs"); const t = w.querySelector(".wm-titlebar"); const focused = getComputedStyle(t).borderBottomColor; w.classList.remove("focused"); const idle = getComputedStyle(t).borderBottomColor; w.classList.add("focused"); return { focused, idle }; })()`);
    check(sep.focused === sep.idle, `${theme}: the title separator is the same focused and idle`, JSON.stringify(sep));
    await js("window.scrollTo(0, 0)");

    // A dialog inside its scrim must blur what is behind the scrim: the scrim may not be a backdrop root at rest
    // (no opacity animation left in force, opacity 1, no filter of its own). Runs last: it lets animations run.
    const scrim = await js(`(async () => { document.getElementById("still").remove(); document.documentElement.setAttribute("data-wm-fx", "full"); const o = document.createElement("div"); o.className = "widget-dialog-overlay"; o.innerHTML = '<div class="widget-dialog"><div class="dialog-title">T</div></div>'; document.body.appendChild(o);
      document.getAnimations().forEach(a => a.finish()); await new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)));
      const cs = getComputedStyle(o); const res = { opacityAnimations: o.getAnimations().filter(a => a.effect.target === o && !a.effect.pseudoElement && a.effect.getKeyframes().some(k => "opacity" in k)).length, opacity: cs.opacity, backdrop: cs.backdropFilter, filter: cs.filter, dialogBlur: getComputedStyle(o.firstChild).backdropFilter }; o.remove(); return res; })()`);
    check(scrim.opacityAnimations === 0 && scrim.opacity === "1" && scrim.backdrop === "none" && scrim.filter === "none" && /blur/.test(scrim.dialogBlur), `${theme}: the dialog scrim is not a backdrop root, so the dialog blurs the page`, JSON.stringify(scrim));

    // A submenu opened by the keyboard (class "open") looks and moves like one opened by hover, also under reduced motion.
    const sub = await js(`(async () => { const bar = document.createElement("div"); bar.className = "widget-menubar";
      bar.innerHTML = '<span class="menu-item has-submenu" id="sm_h">A<div class="menu-submenu"><div class="submenu-item">x</div></div></span><span class="menu-item has-submenu" id="sm_o">B<div class="menu-submenu"><div class="submenu-item">x</div></div></span>';
      document.getElementById("app").appendChild(bar); const r = document.documentElement; const out = {};
      for (const mode of ["standard", "reduced"]) { const before = r.getAttribute("data-wm-motion"); if (mode === "reduced") r.setAttribute("data-wm-motion", "reduced");
        const h = document.getElementById("sm_h"), o = document.getElementById("sm_o"); h.setAttribute("data-ui-hover", "true"); o.classList.add("open");
        const pick = e => { const c = getComputedStyle(e.querySelector(".menu-submenu")); return [c.display, c.animationName, c.animationDuration, c.backgroundColor, c.borderRadius, c.boxShadow].join(" ; "); };
        out[mode] = { hover: pick(h), open: pick(o) }; h.removeAttribute("data-ui-hover"); o.classList.remove("open");
        if (mode === "reduced") { if (before === null) r.removeAttribute("data-wm-motion"); else r.setAttribute("data-wm-motion", before); } }
      const closed = getComputedStyle(document.querySelector("#sm_o .menu-submenu")).display; bar.remove(); return { ...out, closed }; })()`);
    check(sub.standard.hover === sub.standard.open && /^block ; ui-pop-in/.test(sub.standard.open) && sub.reduced.hover === sub.reduced.open && /^block ; none/.test(sub.reduced.open) && sub.closed === "none", `${theme}: a submenu opened by class looks and moves like one opened by hover`, JSON.stringify(sub));

    // Reduced modes, counted on the live page with a dialog mounted: no CSS animation runs and no transition is longer
    // than 80 ms under reduced motion; no element keeps a backdrop filter under reduced transparency.
    const modes = await js(`(async () => { const r = document.documentElement; const raf2 = () => new Promise(f => requestAnimationFrame(() => requestAnimationFrame(f)));
      const count = () => { let n = 0; for (const el of document.querySelectorAll("*")) if (getComputedStyle(el).backdropFilter !== "none") n++; return n; };
      const o = document.createElement("div"); o.className = "widget-dialog-overlay"; o.innerHTML = '<div class="widget-dialog"><div class="dialog-title">T</div></div>';
      const before = r.getAttribute("data-wm-motion"); r.setAttribute("data-wm-motion", "reduced"); document.body.appendChild(o); await raf2();
      const animations = document.getAnimations().filter(a => a.animationName !== undefined && a.playState === "running").length;
      let longest = 0; for (const el of document.querySelectorAll("*")) for (const d of getComputedStyle(el).transitionDuration.split(",")) longest = Math.max(longest, parseFloat(d) * (/ms\\s*$/.test(d) ? 1 : 1000));
      if (before === null) r.removeAttribute("data-wm-motion"); else r.setAttribute("data-wm-motion", before);
      const standard = count(); r.setAttribute("data-wm-transparency", "reduced"); await raf2(); const reduced = count(); r.removeAttribute("data-wm-transparency"); o.remove();
      return { animations, longest: Math.round(longest), backdropStandard: standard, backdropReduced: reduced }; })()`);
    check(modes.animations === 0 && modes.longest <= 80, `${theme}: reduced motion runs no animation and no transition over 80 ms`, JSON.stringify(modes));
    check(modes.backdropStandard > 0 && modes.backdropReduced === 0, `${theme}: reduced transparency leaves no backdrop filter`, JSON.stringify(modes));
  }
  console.log(`${total - failed}/${total} passed`);
  app.exit(failed ? 1 : 0);
}
main().catch(e => { console.error(e); app.exit(2); });
