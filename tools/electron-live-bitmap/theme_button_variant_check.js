#!/usr/bin/env node
"use strict";
// Outline and text-only buttons of the four theme configs (design: doc/05_design/theme_pro_four_config.md, 17.21).
//   electron tools/electron-live-bitmap/theme_button_variant_check.js [--root <dir holding config/themes>]
// Computed-style and pixel checks: states, contrast over the worst backdrop, one baseline with the plain button.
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
  const read = p => fs.readFileSync(path.join(themeRoot, p), "utf8");
  const family = theme.startsWith("liquid") ? "liquid" : "glass";
  return [read(`config/themes/families/${family}/shape.css`), read(`config/themes/families/${family}/widgets/defaults.css`), read(`config/themes/${theme}/base.css`)].join("\n");
}
const row = s => `<button class="widget-button" id="${s}_plain">Plain</button><button class="widget-button" data-variant="outline" id="${s}_o">Outline</button><button class="widget-button" data-variant="text" id="${s}_t">Text</button><button class="widget-button outline" id="${s}_oc">Outline</button><button class="widget-button text" id="${s}_tc">Text</button><button class="widget-button" data-variant="outline" disabled id="${s}_od">Outline</button><button class="widget-button" data-variant="text" disabled id="${s}_td">Text</button>`;
const BODY = `<div id="app">
<div class="widget-command-bar" id="bar">${row("bar")}</div>
<div class="widget-panel" style="width:860px"><div class="panel-content"><div class="layout-hbox" style="display:flex;gap:8px">${row("well")}</div></div></div>
<div class="widget-card" style="width:860px"><div class="card-content"><div class="layout-hbox" style="display:flex;gap:8px">${row("card")}</div></div></div>
<div id="probe_edge" style="border:1px solid var(--ui-button-outline-border)"></div><div id="probe_hover" style="background-color:var(--ui-button-quiet-hover)"></div><div id="probe_press" style="background-color:var(--ui-button-quiet-pressed)"></div>
</div>`;
const RING = /0px 0px 0px 2px.*0px 0px 0px [45]px/;
const lin = v => { const s = v / 255; return s <= 0.04045 ? s / 12.92 : Math.pow((s + 0.055) / 1.055, 2.4); };
const lum = c => 0.2126 * lin(c[0]) + 0.7152 * lin(c[1]) + 0.0722 * lin(c[2]);
const ratio = (a, b) => { const x = lum(a), y = lum(b); return (Math.max(x, y) + 0.05) / (Math.min(x, y) + 0.05); };
const CLEAR = "rgba(0, 0, 0, 0)";

async function main() {
  await app.whenReady();
  const win = new BrowserWindow({ width: 900, height: 700, show: false, webPreferences: { offscreen: true } });
  const js = code => win.webContents.executeJavaScript(code);
  const adapter = adapterCss();
  let failed = 0, total = 0;
  const check = (ok, name, detail) => { total++; if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"} - ${name}${ok ? "" : " :: " + detail}`); };
  const tmp = path.join(app.getPath("temp"), "theme_button_variant_check");
  fs.mkdirSync(tmp, { recursive: true });
  const grab = async () => { await js("new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => r(1))))"); const im = await win.webContents.capturePage(); const s = im.getSize(); const b = im.toBitmap(); const k = s.width / 900; return { ok: s.width > 0 && b.length > 0, px: (x, y) => { const i = (Math.round(y * k) * s.width + Math.round(x * k)) * 4; return [b[i + 2], b[i + 1], b[i]]; } }; };
  for (const theme of THEMES) {
    const dark = theme.endsWith("dark");
    const html = `<!DOCTYPE html><html><head><meta charset="utf-8"><style>${adapter}\n${packageCss(theme)}</style>
<style id="backdrop">html, body { background: ${dark ? "#ffffff" : "#000000"} !important; } body::before, body::after { display: none !important; }</style><style>#app { padding: 0 !important; gap: 8px; } #bar { border-radius: 0 !important; }</style><style id="still">* { transition: none !important; animation: none !important; }</style></head><body>${BODY}</body></html>`;
    const file = path.join(tmp, theme + ".html");
    fs.writeFileSync(file, html);
    await win.loadFile(file);
    const cs = await js(`(() => { const g = (id, attr) => { const e = document.getElementById(id); if (attr) e.setAttribute(attr, "true"); const c = getComputedStyle(e); const r = e.getBoundingClientRect(); const o = { bg: c.backgroundColor, img: c.backgroundImage, shadow: c.boxShadow, edge: c.borderTopColor, edgeW: c.borderTopWidth, weight: c.fontWeight, h: r.height, top: r.top, transform: c.transform, opacity: c.opacity, cursor: c.cursor, radius: c.borderTopLeftRadius, deco: c.textDecorationLine, color: c.color }; if (attr) e.removeAttribute(attr); return o; };
      const out = { probe: { edge: getComputedStyle(document.getElementById("probe_edge")).borderTopColor, hover: getComputedStyle(document.getElementById("probe_hover")).backgroundColor, press: getComputedStyle(document.getElementById("probe_press")).backgroundColor } };
      for (const s of ["bar", "well", "card"]) for (const k of ["plain", "o", "t", "oc", "tc", "od", "td"]) { const id = s + "_" + k; out[id] = { rest: g(id), hover: g(id, "data-ui-hover"), press: g(id, "data-ui-pressed"), focus: g(id, "data-ui-focus-visible") }; } return out; })()`);
    check(cs.probe.edge !== CLEAR && cs.probe.hover !== CLEAR && cs.probe.press !== CLEAR, `${theme}: tokens --ui-button-outline-border and --ui-button-quiet-hover resolve`, JSON.stringify(cs.probe));
    for (const s of ["bar", "well", "card"]) {
      const plain = cs[s + "_plain"].rest;
      for (const [k, name] of [["o", "outline"], ["t", "text-only"]]) {
        const v = cs[s + "_" + k], r = v.rest, id = `${theme}: ${name} button on ${s}`;
        check(r.bg === CLEAR && r.img === "none" && r.shadow === "none", `${id}: no fill, no highlight, no shadow at rest`, JSON.stringify(r));
        check(k === "o" ? r.edge === cs.probe.edge && r.edgeW === "1px" : r.edge === CLEAR, `${id}: ${k === "o" ? "1 px edge of the outline token" : "no edge"}`, r.edge + " " + r.edgeW);
        check(r.h === plain.h && r.top === plain.top && r.radius === plain.radius, `${id}: height, baseline and corner of the plain button`, JSON.stringify([r.h, plain.h, r.top, plain.top, r.radius, plain.radius]));
        check(r.weight === "600" && r.deco === "none", `${id}: label weight 600, never underlined`, r.weight + " " + r.deco);
        check(v.hover.bg === cs.probe.hover && v.hover.transform === "none" && v.hover.shadow === "none" && (k === "o" ? v.hover.edge === r.edge : true), `${id}: hover fills with the quiet hover colour, no movement`, JSON.stringify(v.hover));
        check(v.press.bg === cs.probe.press && v.press.transform === "none", `${id}: pressed fill, no movement and no scale`, JSON.stringify(v.press));
        check(RING.test(v.focus.shadow), `${id}: the standard focus ring`, v.focus.shadow);
        const c = cs[s + "_" + k + "c"];
        check(JSON.stringify(c) === JSON.stringify({ ...v, rest: { ...v.rest, top: c.rest.top }, hover: { ...v.hover, top: c.hover.top }, press: { ...v.press, top: c.press.top }, focus: { ...v.focus, top: c.focus.top } }), `${id}: class .${k === "o" ? "outline" : "text"} equals data-variant`, JSON.stringify(c.rest));
        const d = cs[s + "_" + k + "d"];
        check(d.rest.opacity === (id.startsWith("liquid_dark") || id.startsWith("glass_dark") ? "0.55" : "0.62") && d.rest.cursor === "not-allowed" && d.hover.bg === CLEAR && d.press.bg === CLEAR, `${id}: disabled is dim and does not react`, JSON.stringify([d.rest.opacity, d.rest.cursor, d.hover.bg, d.press.bg]));
      }
    }
    // Pixels over the worst backdrop: label contrast at rest, hover and pressed; the outline edge against the surface beside it.
    const rects = await js(`(() => { const out = {}; for (const e of document.querySelectorAll("button")) { const r = e.getBoundingClientRect(); out[e.id] = { x: r.left, y: r.top, w: r.width, h: r.height, color: getComputedStyle(e).color }; } return out; })()`);
    for (const s of ["bar", "well", "card"]) for (const [k, name] of [["o", "outline"], ["t", "text-only"]]) {
      const id = s + "_" + k, r = rects[id], fg = r.color.match(/[\d.]+/g).slice(0, 3).map(Number);
      const shots = {};
      for (const [state, attr] of [["rest", ""], ["hover", "data-ui-hover"], ["pressed", "data-ui-pressed"]]) {
        if (attr) await js(`document.getElementById("${id}").setAttribute("${attr}", "true")`);
        const g = await grab(); shots[state] = g;
        if (attr) await js(`document.getElementById("${id}").removeAttribute("${attr}")`);
        check(g.ok, `${theme}: capture is not empty`, "");
        const worst = Math.min(...[g.px(r.x + r.w / 2, r.y + 4), g.px(r.x + 7, r.y + r.h / 2), g.px(r.x + r.w / 2, r.y + r.h - 4)].map(p => ratio(fg, p)));
        check(worst >= 4.5, `${theme}: label of the ${name} button on ${s}, ${state}, is ${worst.toFixed(2)}:1 over the worst backdrop (need 4.5)`, "");
      }
      if (k === "o") { const g = shots.rest; const my = r.y + r.h / 2, outside = g.px(r.x - 3, my); const e = Math.max(...[-0.5, 0, 0.5, 1, 1.5].map(d => ratio(g.px(r.x + d, my), outside))); check(e >= 3, `${theme}: edge of the outline button on ${s} against the surface beside it is ${e.toFixed(2)}:1 (need 3)`, ""); }
      let max = 0; for (let y = r.y + 2; y < r.y + r.h - 2; y += 2) for (let x = r.x + 4; x < r.x + r.w - 4; x += 2) { const a = shots.rest.px(x, y), b = shots.hover.px(x, y); max = Math.max(max, Math.abs(a[0] - b[0]) + Math.abs(a[1] - b[1]) + Math.abs(a[2] - b[2])); }
      check(max >= 45, `${theme}: hover of the ${name} button on ${s} is visible (largest change ${max} of 765, need 45)`, "");
      let diff = 0; for (let y = r.y + 2; y < r.y + r.h - 2; y += 2) for (let x = r.x + 4; x < r.x + r.w - 4; x += 2) { const a = shots.pressed.px(x, y), b = shots.hover.px(x, y); diff = Math.max(diff, Math.abs(a[0] - b[0]) + Math.abs(a[1] - b[1]) + Math.abs(a[2] - b[2])); }
      check(diff >= 12, `${theme}: pressed differs from hover on the ${name} button on ${s} (largest change ${diff})`, "");
    }
    // Reduced motion: no transition longer than --motion-fast on either variant.
    const rm = await js(`(() => { document.getElementById("still").disabled = true; document.documentElement.setAttribute("data-wm-motion", "reduced"); const d = id => Math.max(...getComputedStyle(document.getElementById(id)).transitionDuration.split(",").map(s => parseFloat(s) * (s.trim().endsWith("ms") ? 1 : 1000))); const out = [d("bar_o"), d("bar_t")]; document.documentElement.removeAttribute("data-wm-motion"); document.getElementById("still").disabled = false; return out; })()`);
    check(rm[0] <= 120 && rm[1] <= 120, `${theme}: reduced motion leaves no transition over 120 ms on the two variants`, JSON.stringify(rm));
  }
  console.log(`${total - failed}/${total} passed`);
  app.exit(failed ? 1 : 0);
}
main().catch(e => { console.error(e); app.exit(1); });
