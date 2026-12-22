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
<style>html, body { background: ${dark ? "#ffffff" : "#000000"} !important; } body::before, body::after { display: none !important; }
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

    // Finding 9: while the pill exists, a hovered active item paints no fill of its own.
    const pill = await js(`(() => { const cs = getComputedStyle(document.getElementById("pill_active")); return { bg: cs.backgroundColor, img: cs.backgroundImage, border: cs.borderTopColor }; })()`);
    check(pill.bg === "rgba(0, 0, 0, 0)" && pill.img === "none" && pill.border === "rgba(0, 0, 0, 0)", `${theme}: hovered active item under the pill has no second fill`, JSON.stringify(pill));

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
    // A dialog inside its scrim must blur what is behind the scrim: the scrim may not be a backdrop root at rest
    // (no opacity animation left in force, opacity 1, no filter of its own). Runs last: it lets animations run.
    const scrim = await js(`(async () => { document.getElementById("still").remove(); document.documentElement.setAttribute("data-wm-fx", "full"); const o = document.createElement("div"); o.className = "widget-dialog-overlay"; o.innerHTML = '<div class="widget-dialog"><div class="dialog-title">T</div></div>'; document.body.appendChild(o);
      document.getAnimations().forEach(a => a.finish()); await new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)));
      const cs = getComputedStyle(o); const res = { opacityAnimations: o.getAnimations().filter(a => a.effect.target === o && !a.effect.pseudoElement && a.effect.getKeyframes().some(k => "opacity" in k)).length, opacity: cs.opacity, backdrop: cs.backdropFilter, filter: cs.filter, dialogBlur: getComputedStyle(o.firstChild).backdropFilter }; o.remove(); return res; })()`);
    check(scrim.opacityAnimations === 0 && scrim.opacity === "1" && scrim.backdrop === "none" && scrim.filter === "none" && /blur/.test(scrim.dialogBlur), `${theme}: the dialog scrim is not a backdrop root, so the dialog blurs the page`, JSON.stringify(scrim));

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
