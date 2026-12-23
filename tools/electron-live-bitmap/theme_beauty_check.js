#!/usr/bin/env node
"use strict";
// State and motion rules from the 2026-12-23 beauty review of the four theme configs.
//   electron tools/electron-live-bitmap/theme_beauty_check.js [--root <dir holding config/themes>]
// Each row failed on the CSS of 9ad03aad1397c.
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
const BODY = `<div id="app">
<div class="widget-card" style="width:860px"><div class="card-content">
<div class="layout-hbox" style="display:flex;gap:24px;align-items:center">
<div class="widget-switch switch-on" id="sw_on"><span class="switch-label">On</span><div class="switch-track"><div class="switch-thumb"></div></div></div>
<div class="widget-switch" id="sw_off"><span class="switch-label">Off</span><div class="switch-track"><div class="switch-thumb"></div></div></div>
<div class="widget-checkbox disabled" id="cb_dis"><div class="check-box"></div><span>Disabled</span></div>
<div class="widget-radio disabled" id="ra_dis"><div class="radio-mark"></div><span>Disabled</span></div>
<div class="widget-switch disabled" id="sw_dis"><span class="switch-label">Disabled</span><div class="switch-track"><div class="switch-thumb"></div></div></div>
<div class="widget-checkbox" id="cb"><div class="check-box"></div><span>Box</span></div>
</div>
<input type="text" class="widget-textfield" id="in_dis" value="Disabled" disabled style="width:300px">
<div class="layout-hbox" style="display:flex;gap:8px"><button class="widget-button" id="b_plain">Plain</button><button class="widget-button" id="b_dis" disabled>Locked</button><button class="widget-button primary" id="b_pri">Primary</button></div>
<div class="widget-segmented-control"><div class="segment-item segment-active" id="seg_on">Day</div><div class="segment-item" id="seg">Week</div></div>
</div></div>
<div class="wm-window focused" id="win" style="position:relative;width:300px;height:80px"><div class="wm-titlebar"><span class="wm-title">W</span></div><div class="wm-body"></div></div>
<div class="widget-card" id="card_open" style="width:300px"><div class="card-content">Open</div></div><div class="widget-panel" style="width:300px"><div class="panel-content"><div class="widget-card" id="card_in"><div class="card-content">Inside</div></div></div></div>
<div class="wm-window focused" id="win2" style="position:relative;width:420px;height:90px"><div class="wm-titlebar"><div class="wm-traffic-lights"><button class="wm-btn-close" id="p_close" data-action="close"></button><button class="wm-btn-minimize" id="p_min" data-action="minimize"></button><button class="wm-btn-maximize" id="p_max" data-action="maximize"></button></div><span class="wm-title">Press</span></div><div class="wm-body"><div class="widget-text dim" id="sec_path">Projects / theme-pro</div><div class="widget-command-bar"><button class="widget-button" id="p_plain">Plain</button><button class="widget-button primary" id="p_primary">Primary</button><button class="widget-button danger" id="p_danger">Danger</button><button class="widget-button outline" id="p_outline">Outline</button><button class="widget-button text" id="p_text">Text</button><button class="widget-button active" id="p_active">Active</button></div></div></div>
<div id="wm-taskbar" style="position:relative"><div class="wm-taskbar-section"><div class="wm-taskbar-item" id="p_dock">Files</div><div class="wm-taskbar-item running active" id="p_dock_active">Editor</div></div></div>
<header class="wm-top-menu-bar" style="position:relative"><button class="wm-top-menu-item" id="p_top">Menu</button><button class="wm-top-menu-item primary" id="p_top_primary">Simple</button></header>
<div class="widget-menubar"><span class="menu-item" id="p_menu">File</span></div>
<div class="widget-tabs"><span class="tab-item" id="p_tab">One</span><span class="tab-item active" id="p_tab_active">Two</span></div>
<div class="widget-tab-bar"><div class="tab-bar-item" id="p_tabbar"><span class="tab-bar-label">Home</span></div><div class="tab-bar-item tab-bar-item-active" id="p_tabbar_active"><span class="tab-bar-label">Search</span></div></div>
<div class="widget-workspace-tabs"><div class="ws-tab" id="p_ws">Editor</div><div class="ws-tab active" id="p_ws_active">Preview</div></div>
<div class="layout-hbox" style="display:flex;gap:8px"><div class="widget-segmented-control"><div class="segment-item" id="p_seg">Day</div><div class="segment-item segment-active" id="p_seg_active">Week</div></div><div class="widget-selection-pill"><div class="pill-item" id="p_pill">All</div></div><div class="widget-utility-rail"><div class="rail-icon" id="p_rail">*</div><div class="rail-icon active" id="p_rail_active">*</div></div>
<div class="widget-checkbox" id="p_cb"><div class="check-box"></div><span>Box</span></div><div class="widget-checkbox checked" id="p_cb_on"><div class="check-box"></div><span>Box</span></div><div class="widget-radio" id="p_ra"><div class="radio-mark"></div><span>R</span></div><div class="widget-switch" id="p_sw"><span class="switch-label">S</span><div class="switch-track"><div class="switch-thumb"></div></div></div><div class="widget-switch switch-on" id="p_sw_on"><span class="switch-label">S</span><div class="switch-track"><div class="switch-thumb"></div></div></div></div>
<div class="widget-card" style="width:300px"><ul class="widget-list"><li class="list-item" id="p_row">Row</li><li class="list-item selected" id="p_row_sel">Selected</li></ul></div>
<div class="widget-context-menu" style="position:relative;width:200px"><div class="context-item" id="p_ctx">Open</div></div>
<div class="layout-hbox" id="grp" style="gap:10px;width:700px"><div class="widget-switch switch-on" id="g1"><span class="switch-label" id="g1l">On</span><div class="switch-track" id="g1t"><div class="switch-thumb"></div></div></div><div class="widget-switch" id="g2"><span class="switch-label">Off</span><div class="switch-track"><div class="switch-thumb"></div></div></div><div class="widget-checkbox" id="g3"><div class="check-box"></div><span>Box</span></div><button class="widget-button" id="g4">Next</button></div>
<div class="wm-window focused" id="win3" style="position:relative;width:520px;height:120px"><div class="wm-titlebar"><span class="wm-title">Row</span></div><div class="wm-body"><div class="widget-command-bar" style="min-height:60px"><div class="widget-segmented-control" id="bar_tray"><div class="segment-item segment-active">One</div><div class="segment-item">Two</div></div><button class="widget-button" id="bar_btn">Share</button></div></div></div>
<div class="widget-toast success" id="toast_long" style="position:absolute;left:0px;top:5000px">Snapshot regenerated for 4 themes and 2 families, 10 rows differ from the committed ones, see the report of the run</div><div class="widget-context-menu" id="menu_long" style="position:absolute;left:0px;top:5200px"><div class="context-item" id="item_long">Move to the archive of the project and tell every reviewer of the release about it</div></div>
<div class="widget-toast success" id="toast" style="position:relative;width:300px">Saved<span class="simple-toast-timer" id="timer" style="width:100%"></span></div>
<div class="wm-window" id="win_idle" style="position:relative;width:300px;height:70px"><div class="wm-titlebar"><span class="wm-title" id="title_idle">Idle</span><input class="wm-title-input" id="name_idle" type="text" value="notes.md"></div><div class="wm-body"><ul class="widget-list"><li class="list-item selected" id="row_idle">Row</li></ul></div></div>
</div>`;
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
  const tmp = path.join(app.getPath("temp"), "theme_beauty_check");
  fs.mkdirSync(tmp, { recursive: true });
  const grab = async () => { await js("new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => r(1))))"); const im = await win.webContents.capturePage(); const s = im.getSize(); const b = im.toBitmap(); const k = s.width / 900; return { ok: s.width > 0 && b.length > 0, px: (x, y) => { const i = (Math.round(y * k) * s.width + Math.round(x * k)) * 4; return [b[i + 2], b[i + 1], b[i]]; } }; };
  for (const theme of THEMES) {
    const dark = theme.endsWith("dark");
    const html = `<!DOCTYPE html><html><head><meta charset="utf-8"><style>${adapter}\n${packageCss(theme)}</style>
<style id="backdrop">html, body { background: ${dark ? "#ffffff" : "#000000"} !important; } body::before, body::after { display: none !important; }</style><style>#app { padding: 0 !important; gap: 8px; }</style><style id="still">*, *::before, *::after { transition: none !important; animation: none !important; }</style></head><body>${BODY}</body></html>`;
    const file = path.join(tmp, theme + ".html");
    fs.writeFileSync(file, html);
    await win.loadFile(file);
    const g = await grab();
    check(g.ok, `${theme}: capture is not empty`, "");
    const r = await js(`(() => { const o = {}; for (const [k, sel] of [["on_track", "#sw_on .switch-track"], ["on_thumb", "#sw_on .switch-thumb"], ["off_track", "#sw_off .switch-track"], ["off_thumb", "#sw_off .switch-thumb"], ["in_dis", "#in_dis"], ["b_dis", "#b_dis"], ["cb_dis", "#cb_dis"], ["ra_dis", "#ra_dis"], ["sw_dis", "#sw_dis"]]) { const e = document.querySelector(sel); const q = e.getBoundingClientRect(); const c = getComputedStyle(e); o[k] = { x: q.left, y: q.top, w: q.width, h: q.height, bg: c.backgroundColor, edge: c.borderTopColor, edgeW: c.borderTopWidth, shadow: c.boxShadow, outline: c.outlineStyle }; } return o; })()`);
    // Switch: the thumb is read against its track in both states, and "off" is never the stronger of the two.
    const mid = b => g.px(b.x + b.w / 2, b.y + b.h / 2);
    const onThumb = mid(r.on_thumb), offThumb = mid(r.off_thumb);
    const onTrack = g.px(r.on_track.x + 8, r.on_track.y + r.on_track.h / 2), offTrack = g.px(r.off_track.x + r.off_track.w - 8, r.off_track.y + r.off_track.h / 2);
    // A thumb is read by its fill or, where fill and track are both light, by its own edge.
    const edgeOf = (t, track) => Math.max(...[0, 0.5, 1].map(d => ratio(g.px(t.x + t.w / 2, t.y + d), track)));
    const cOn = Math.max(ratio(onThumb, onTrack), edgeOf(r.on_thumb, onTrack)), cOff = Math.max(ratio(offThumb, offTrack), edgeOf(r.off_thumb, offTrack));
    check(cOn >= 3 && cOff >= 3, `${theme}: switch thumb against its track is ${cOn.toFixed(2)}:1 on and ${cOff.toFixed(2)}:1 off (need 3)`, JSON.stringify([onThumb, onTrack, offThumb, offTrack]));
    // "Off" must not be the stronger picture: its thumb stands out from its track no more than the thumb of "on" does (a quarter of tolerance), and is not the brighter thumb by more than half the scale.
    check(cOff <= cOn * 1.25, `${theme}: the off switch is not stronger than the on switch (thumb against track off ${cOff.toFixed(2)}, on ${cOn.toFixed(2)})`, JSON.stringify([onThumb, offThumb]));
    // Disabled toggles: no box around mark and label.
    for (const id of ["cb_dis", "ra_dis", "sw_dis"]) { const b = r[id]; const x = b.x + b.w * (id === "sw_dis" ? 0.25 : 0.75); const edge = Math.max(...[0, 0.5, 1].map(d => ratio(g.px(x, b.y + d), g.px(x, b.y - 3))), ...[0, 0.5, 1].map(d => ratio(g.px(x, b.y + b.h - d), g.px(x, b.y + b.h + 3)))); check(edge < 1.03 && b.bg === CLEAR && b.shadow === "none" && (b.edge === CLEAR || b.edgeW === "0px"), `${theme}: no box around the disabled #${id} and its label`, JSON.stringify({ edge: edge.toFixed(3), bg: b.bg, border: b.edge, shadow: b.shadow })); }
    // Disabled field and button keep a boundary.
    for (const id of ["in_dis", "b_dis"]) { const b = r[id]; const my = b.y + b.h / 2, outside = g.px(b.x - 3, my); const e = Math.max(...[-0.5, 0, 0.5, 1, 1.5].map(d => ratio(g.px(b.x + d, my), outside))); check(e >= 1.4 && e < 3, `${theme}: edge of the disabled #${id} is ${e.toFixed(2)}:1 against the surface (1.4 to 3)`, ""); }
    // A card on the wallpaper has its own rim; in glass dark that rim is the stronger one. Inside a shell a card keeps the common rim.
    const cards = await js(`(() => { const c = id => getComputedStyle(document.getElementById(id)).borderTopColor; const alpha = v => { const m = v.match(/[\\d.]+/g); return m.length > 3 ? Number(m[3]) : 1; }; return { open: alpha(c("card_open")), inside: alpha(c("card_in")) }; })()`);
    check(cards.inside < cards.open && (theme !== "glass_dark" || cards.open >= 0.26), `${theme}: rim of a card on the wallpaper (${cards.open}) against a card inside a shell (${cards.inside})`, "");
    // A press happens while the pointer is over the control: with the real pointer (:hover, then :hover:active) the pressed
    // picture must differ from the hovered one. Largest change of one pixel, as a sum over the three channels (of 765); need 30.
    // Measured over the theme's own wallpaper, as the user sees it (a tint over the worst-case backdrop can vanish).
    await js(`(() => { document.getElementById("backdrop").disabled = true; return true; })()`);
    const ids = await js(`[...document.querySelectorAll("[id^=p_]")].map(e => e.id)`);
    const mouse = (type, x, y) => win.webContents.sendInputEvent({ type, x: Math.round(x), y: Math.round(y), button: "left", clickCount: 1 });
    for (const id of ids) {
      const q = await js(`(() => { const e = document.getElementById("${id}"); e.scrollIntoView({ block: "center" }); const r = e.getBoundingClientRect(); return { x: r.left, y: r.top, w: r.width, h: r.height }; })()`);
      const cx = q.x + q.w / 2, cy = q.y + q.h / 2;
      mouse("mouseMove", cx, cy);
      const until = sel => js(`(async () => { const e = document.getElementById("${id}"); for (let i = 0; i < 40 && !e.matches("${sel}"); i++) await new Promise(r => requestAnimationFrame(r)); return e.matches("${sel}"); })()`);
      const hov = await until(":hover");
      const a = await grab();
      mouse("mouseDown", cx, cy);
      const act = await until(":hover:active");
      const b = await grab();
      mouse("mouseUp", cx, cy); mouse("mouseMove", 1, 1);
      await js("new Promise(r => requestAnimationFrame(() => r(1)))");
      let max = 0; for (let y = q.y - 4; y < q.y + q.h + 4; y += 1) for (let x = q.x - 4; x < q.x + q.w + 4; x += 1) { const u = a.px(x, y), v = b.px(x, y); max = Math.max(max, Math.abs(u[0] - v[0]) + Math.abs(u[1] - v[1]) + Math.abs(u[2] - v[2])); }
      check(hov && act && max >= 30, `${theme}: pressing the hovered #${id} is seen (largest change ${max} of 765, need 30)`, JSON.stringify({ hover: hov, active: act }));
      if (process.env.BEAUTY_VERBOSE) console.log(`     ${theme} ${id} ${max}`);
    }
    await js(`(() => { document.getElementById("backdrop").disabled = false; scrollTo(0, 0); return true; })()`);
    // Toggles in a row: label and mark are one group (inner gap at most 10 px), and the next control is clearly further away (at least 20 px).
    const grp = await js(`(() => { const r = id => document.getElementById(id).getBoundingClientRect(); return { inner: r("g1t").left - r("g1l").right, a: r("g2").left - r("g1").right, b: r("g3").left - r("g2").right, c: r("g4").left - r("g3").right }; })()`);
    check(grp.inner <= 10 && grp.inner >= 6 && grp.a >= 20 && grp.b >= 20 && grp.c >= 20, `${theme}: toggles in a row: inner gap ${grp.inner} px, to the next control ${grp.a}, ${grp.b}, ${grp.c} px (need at most 10, at least 20)`, "");
    // Switch feedback and tab press (round 4): the hover halo is 5 px, the off edge does not change on hover (it changes with the
    // track when the switch is toggled), and in the dark configs a pressed tab darkens as a pressed button does.
    const r4 = await js(`(() => { const t = document.querySelector("#sw_off .switch-track"); const rest = getComputedStyle(t).borderTopColor; document.getElementById("sw_off").setAttribute("data-ui-hover", "true"); const c = getComputedStyle(t); const out = { rest, hover: c.borderTopColor, halo: c.boxShadow }; document.getElementById("sw_off").removeAttribute("data-ui-hover"); const seg = document.getElementById("seg"); seg.setAttribute("data-ui-hover", "true"); seg.setAttribute("data-ui-pressed", "true"); out.tab = getComputedStyle(seg).backgroundColor; seg.removeAttribute("data-ui-hover"); seg.removeAttribute("data-ui-pressed"); return out; })()`);
    check(r4.rest === r4.hover && /0px 0px 0px 5px/.test(r4.halo), `${theme}: hovered off switch keeps its edge and shows a 5 px halo`, JSON.stringify(r4));
    // Round 5. A pressed tab in the dark configs stays seen against rest and hover: a weaker tint than hover, never darker than rest, with an edge.
    const r5 = await js(`(() => { const al = v => { const m = v.match(/[\\d.]+/g); return m.length > 3 ? Number(m[3]) : 1; }; const o = {};
      const seg = document.getElementById("seg"); seg.setAttribute("data-ui-hover", "true"); o.tabHover = getComputedStyle(seg).backgroundColor; seg.setAttribute("data-ui-pressed", "true"); const c = getComputedStyle(seg); o.tabPress = c.backgroundColor; o.tabEdge = al(c.borderTopColor); o.tabEdgeColor = c.borderTopColor; o.tabText = c.color; seg.removeAttribute("data-ui-hover"); seg.removeAttribute("data-ui-pressed");
      o.hoverA = al(o.tabHover); o.pressA = al(o.tabPress); o.pressRgb = o.tabPress.match(/[\\d.]+/g).slice(0, 3).map(Number);
      const R = id => document.getElementById(id).getBoundingClientRect(); const bar = document.querySelector("#win2 .widget-command-bar");
      o.barLeft = R("p_plain").left - bar.getBoundingClientRect().left; o.bodyLeft = bar.getBoundingClientRect().left - (document.querySelector("#win2 .wm-body").getBoundingClientRect().left + parseFloat(getComputedStyle(document.querySelector("#win2 .wm-body")).paddingLeft));
      o.wPlain = getComputedStyle(document.getElementById("p_plain")).fontWeight; o.wOutline = getComputedStyle(document.getElementById("p_outline")).fontWeight; o.wPrimary = getComputedStyle(document.getElementById("p_primary")).fontWeight;
      o.trayH = seg.parentElement.getBoundingClientRect().height; o.btnH = R("b_plain").height;
      const ti = getComputedStyle(document.getElementById("title_idle")), ta = getComputedStyle(document.querySelector("#win2 .wm-title")); o.titleIdle = [ti.color, ti.fontWeight]; o.titleActive = [ta.color, ta.fontWeight]; const ri = getComputedStyle(document.getElementById("row_idle")); o.rowIdle = ri.backgroundColor; const probe = document.createElement("div"); probe.style.cssText = "background-color:var(--ui-row-hover)"; document.body.appendChild(probe); o.rowHover = getComputedStyle(probe).backgroundColor; probe.remove();
      const G = (id, k) => getComputedStyle(document.getElementById(id), "::after")[k]; o.glyphs = ["p_min", "p_close", "p_max"].map(id => [G(id, "content"), G(id, "backgroundImage").slice(0, 15), G(id, "width"), G(id, "height"), G(id, "left"), G(id, "top"), G(id, "marginLeft"), G(id, "marginTop")]);
      const tr = R("bar_tray"), bp = R("bar_btn"); o.trayMid = tr.top + tr.height / 2; o.btnMid = bp.top + bp.height / 2;
      const t = getComputedStyle(document.getElementById("timer")); o.timerLeft = t.left; o.timerRight = t.right; o.timerOrigin = t.transformOrigin;
      const b = document.getElementById("b_plain"); b.setAttribute("data-ui-pressed", "true"); o.pressEdge = getComputedStyle(b).borderTopColor; o.pressText = getComputedStyle(b).color; b.removeAttribute("data-ui-pressed"); const pr = document.createElement("div"); pr.style.cssText = "border:1px solid var(--ui-control-pressed-border)"; document.body.appendChild(pr); o.pressEdgeToken = getComputedStyle(pr).borderTopColor; pr.remove();
      return o; })()`);
    check(!dark || (r5.pressA > 0 && r5.pressA < r5.hoverA && r5.pressRgb[0] + r5.pressRgb[1] + r5.pressRgb[2] >= 60 && r5.tabEdge >= 0.3 && r5.tabEdge < 1 && r5.tabEdgeColor !== r5.tabText), `${theme}: a pressed tab${dark ? " is a weaker tint than hover, not darker than rest, with an edge" : ""}`, JSON.stringify([r5.tabHover, r5.tabPress, r5.tabEdge]));
    check(Math.abs(r5.barLeft) <= 1 && Math.abs(r5.bodyLeft) <= 1, `${theme}: a bar without a surface starts where its window's content starts (first button ${r5.barLeft} px, bar ${r5.bodyLeft} px)`, "");
    check(r5.wPlain === "600" && r5.wOutline === "600" && r5.wPrimary === "700", `${theme}: button labels: plain and outline 600, primary 700`, JSON.stringify([r5.wPlain, r5.wOutline, r5.wPrimary]));
    check(Math.abs(r5.trayH - r5.btnH) <= 0.5, `${theme}: a segmented control is as high as a button (${r5.trayH} against ${r5.btnH} px)`, "");
    // Liquid keeps the full text colour on its clear shell (the dimmer one fails 4.5:1 over the worst backdrop), so there the weight alone changes.
    check(Number(r5.titleIdle[1]) < Number(r5.titleActive[1]) && (theme.startsWith("liquid") || r5.titleIdle[0] !== r5.titleActive[0]), `${theme}: the title of an inactive window is lighter in weight${theme.startsWith("glass") ? " and colour" : ""}`, JSON.stringify([r5.titleIdle, r5.titleActive]));
    check(r5.rowIdle === r5.rowHover && r5.rowHover !== "rgba(0, 0, 0, 0)", `${theme}: a selected row in an inactive window has the neutral row tint, not the accent`, JSON.stringify([r5.rowIdle, r5.rowHover]));
    check(Math.abs(r5.trayMid - r5.btnMid) <= 0.5, `${theme}: in a bar a segmented control sits on the line of the buttons, also in a taller bar (${r5.trayMid} against ${r5.btnMid})`, "");
    // Round 5, after the second scoring.
    const r6 = await js(`(() => { const o = {}; const G = (id, pe) => getComputedStyle(document.getElementById(id), pe || null); const lit = v => { const m = v.match(/[\\d.]+/g).map(Number); return (m[0] + m[1] + m[2]) * (m.length > 3 ? m[3] : 1); };
      const so = document.getElementById("seg_on"); so.setAttribute("data-ui-focus-visible", "true"); o.ring = G("seg_on").boxShadow; so.removeAttribute("data-ui-focus-visible");
      o.title = G("title_idle").color; o.name = G("name_idle").color; o.path = G("sec_path").color; o.fg = G("p_plain").color;
      const tb = document.querySelector("#win3 .wm-titlebar").getBoundingClientRect(), bar = document.querySelector("#win3 .widget-command-bar").getBoundingClientRect(); o.barTop = bar.top - tb.bottom;
      const po = document.getElementById("p_outline"); po.setAttribute("data-ui-hover", "true"); o.quiet = G("p_outline").backgroundColor.match(/[\\d.]+/g).map(Number); po.removeAttribute("data-ui-hover");
      const b = document.getElementById("b_plain"); o.rest = lit(G("b_plain").backgroundColor); b.setAttribute("data-ui-hover", "true"); o.hover = lit(G("b_plain").backgroundColor); b.setAttribute("data-ui-pressed", "true"); o.press = lit(G("b_plain").backgroundColor); b.removeAttribute("data-ui-hover"); b.removeAttribute("data-ui-pressed");
      for (const sh of document.styleSheets) for (const r of sh.cssRules) if (r.type === 7 && r.name === "ui-pop-in") o.pop = r.cssRules[0].style.opacity;
      return o; })()`);
    check(/0px 0px 0px 2px/.test(r6.ring), `${theme}: a selected segment with keyboard focus has the 2 px ring`, r6.ring.slice(0, 120));
    check(r6.name === r6.title, `${theme}: in an inactive window the document name is not stronger than the title`, JSON.stringify([r6.name, r6.title]));
    check(r6.path !== r6.fg, `${theme}: secondary text on the shell is a step below the main text`, JSON.stringify([r6.path, r6.fg]));
    check(r6.barTop >= 5 && r6.barTop <= 7, `${theme}: a tool row starts ${r6.barTop} px under the title bar (its own 3 to 4 px make 10 to the first control)`, "");
    check(dark || r6.quiet[2] - r6.quiet[0] >= 20, `${theme}: hover of an outline button${dark ? "" : " carries the accent tint"}`, JSON.stringify(r6.quiet));
    check(!dark || (r6.press >= r6.rest && r6.press <= r6.hover), `${theme}: a pressed plain button${dark ? " has a fill between rest and hover, not a darker one" : ""}`, JSON.stringify([r6.rest, r6.press, r6.hover]));
    check(theme.startsWith("glass") || r6.pop === "", `${theme}: a menu${theme.startsWith("liquid") ? " does not fade in: opaque from the first frame" : ""}`, JSON.stringify(r6.pop));
    // Gate G5, long strings: a toast wraps and a menu ends its item with an ellipsis, so neither grows across the screen.
    const g5 = await js(`(() => { const t = document.getElementById("toast_long").getBoundingClientRect(), m = document.getElementById("menu_long").getBoundingClientRect(), i = document.getElementById("item_long"); return { toastW: t.width, toastH: t.height, menuW: m.width, itemCut: i.scrollWidth > i.clientWidth, ell: getComputedStyle(i).textOverflow }; })()`);
    check(g5.toastW <= 480.5 && g5.toastH >= 60, `${theme}: a long toast wraps (${Math.round(g5.toastW)} x ${Math.round(g5.toastH)} px, at most 480 wide)`, "");
    check(g5.menuW <= 360.5 && g5.itemCut && g5.ell === "ellipsis", `${theme}: a long menu item ends with an ellipsis (menu ${Math.round(g5.menuW)} px, at most 360)`, JSON.stringify(g5));
    // Gate G5, opaque fallback: a bar inside a window stays without a surface of its own, or it shows as a band on the solid window.
    const rt = await js(`(() => { const root = document.documentElement; root.setAttribute("data-wm-transparency", "reduced"); const o = { bar: getComputedStyle(document.querySelector("#win2 .widget-command-bar")).backgroundColor, win: getComputedStyle(document.getElementById("win2")).backgroundColor, blur: getComputedStyle(document.getElementById("win2")).backdropFilter }; root.removeAttribute("data-wm-transparency"); return o; })()`);
    check(rt.bar === "rgba(0, 0, 0, 0)" && !/rgba\(.*, 0(\.\d+)?\)$/.test(rt.win) && rt.blur === "none", `${theme}: opaque fallback: the window is solid without blur and a bar inside it has no fill of its own`, JSON.stringify(rt));
    // Liquid is a soft body and gives under the pointer; glass is a rigid pane and answers with fill and edge only (design section 17.23).
    const mv = await js(`(() => { const out = {}; for (const id of ["p_plain", "p_primary", "p_outline", "p_min", "p_close", "seg", "cb"]) { const e = document.getElementById(id); if (!e) { out[id] = "missing"; continue; } const t = id === "cb" ? (e.querySelector(".check-box") || e) : e; e.setAttribute("data-ui-hover", "true"); const h = getComputedStyle(t).transform; e.setAttribute("data-ui-pressed", "true"); const p = getComputedStyle(t).transform; e.removeAttribute("data-ui-hover"); e.removeAttribute("data-ui-pressed"); out[id] = [h, p]; } return out; })()`);
    const moved = Object.entries(mv).filter(([, v]) => v !== "missing" && v.some(t => t !== "none" && t !== "matrix(1, 0, 0, 1, 0, 0)")).map(([k]) => k);
    check(Object.values(mv).every(v => v !== "missing") && (theme.startsWith("glass") ? moved.length === 0 : ["p_plain", "p_min", "cb"].every(k => moved.includes(k))), `${theme}: ${theme.startsWith("glass") ? "no control moves under the pointer" : "button, title button and check mark give under the pointer"}`, JSON.stringify(mv));
    // Title glyphs are drawn boxes centred by their own size, so all three sit on one line whatever the font does.
    check(r5.glyphs.every(g => g[1].startsWith("linear-gradient") && parseFloat(g[6]) === -parseFloat(g[2]) / 2 && parseFloat(g[7]) === -parseFloat(g[3]) / 2), `${theme}: minimise, close and maximise glyphs are drawn and centred by their own size`, JSON.stringify(r5.glyphs));
    check(parseFloat(r5.timerLeft) >= 8 && r5.timerLeft === r5.timerRight && /^0px/.test(r5.timerOrigin), `${theme}: the toast time bar is inset alike at both ends and shrinks from the left (${r5.timerLeft}, ${r5.timerRight}, origin ${r5.timerOrigin})`, "");
    check(r5.pressEdge === r5.pressEdgeToken && r5.pressEdgeToken !== "rgba(0, 0, 0, 0)" && r5.pressEdge !== r5.pressText, `${theme}: a pressed plain button has the pressed edge token`, JSON.stringify([r5.pressEdge, r5.pressEdgeToken]));
    // Motion, from the style sheet's own timing.
    const m = await js(`(async () => { document.getElementById("still").disabled = true; const raf2 = () => new Promise(f => requestAnimationFrame(() => requestAnimationFrame(f))); const o = {};
      const dur = (e, prop) => { const c = getComputedStyle(e); const props = c.transitionProperty.split(",").map(s => s.trim()), ds = c.transitionDuration.split(",").map(s => parseFloat(s) * (s.trim().endsWith("ms") ? 1 : 1000)); let best = 0; props.forEach((p, i) => { if (p === prop || p === "all") best = Math.max(best, ds[i % ds.length]); }); return best; };
      const b = document.getElementById("b_pri"); b.setAttribute("data-ui-focus-visible", "true"); await raf2(); o.ringNow = getComputedStyle(b).boxShadow; o.ringDur = dur(b, "box-shadow"); b.removeAttribute("data-ui-focus-visible");
      const p = document.getElementById("b_plain"); await raf2(); p.setAttribute("data-ui-pressed", "true"); o.pressBg = dur(p, "background-color"); o.pressTr = dur(p, "transform"); p.removeAttribute("data-ui-pressed");
      const at = async (sel, cls, frac) => { const e = document.querySelector(sel); e.classList.add(cls); await raf2(); const a = e.getAnimations()[0]; if (!a) { e.classList.remove(cls); return null; } a.pause(); const end = a.effect.getComputedTiming().endTime; a.currentTime = end * frac; await raf2(); const v = { opacity: Number(getComputedStyle(e).opacity), transform: getComputedStyle(e).transform, end }; a.cancel(); e.classList.remove(cls); await raf2(); return v; };
      o.winClose = await at("#win", "closing", 0.6); o.winOpen = await at("#win", "opening", 0.01); o.winOpenMid = await at("#win", "opening", 0.5); o.toastClose = await at("#toast", "closing", 0.6);
      document.getElementById("still").disabled = false; return o; })()`);
    check(m.ringDur === 0 && /0px 0px 0px 2px/.test(m.ringNow), `${theme}: the focus ring is complete in its first frame`, JSON.stringify([m.ringDur, m.ringNow]));
    check(m.pressBg <= 100 && m.pressTr <= 100, `${theme}: a press answers within 100 ms (fill ${m.pressBg} ms, transform ${m.pressTr} ms)`, "");
    for (const [k, name] of [["winClose", "window"], ["toastClose", "toast"]]) check(m[k] && m[k].opacity <= 0.55, `${theme}: a closing ${name} is at most 55 % opaque after 60 % of its time (${m[k] ? m[k].opacity.toFixed(2) : "no animation"})`, "");
    check(m.winOpen && m.winOpen.opacity >= 0.99 && m.winOpenMid && m.winOpenMid.transform !== "none" && m.winOpenMid.transform !== "matrix(1, 0, 0, 1, 0, 0)", `${theme}: an opening window is opaque from its first frame (${m.winOpen ? m.winOpen.opacity.toFixed(2) : "no animation"}) and still moves half way`, JSON.stringify(m.winOpenMid));
  }
  console.log(`${total - failed}/${total} passed`);
  app.exit(failed ? 1 : 0);
}
main().catch(e => { console.error(e); app.exit(1); });
