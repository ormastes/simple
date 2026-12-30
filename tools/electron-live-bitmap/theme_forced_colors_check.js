"use strict";
// Electron main: the four themes under forced colours and under the two preference media queries.
//
//   electron theme_forced_colors_check.js
//
// Forced colours (Windows contrast themes) are emulated with the debugger (Emulation.setEmulatedMedia). There the
// browser paints every outline, also a transparent one, removes shadows and replaces background colours, so:
//   - a field at rest must have no outline at all, and a focused field or search bar a Highlight outline;
//   - a selected row must carry Highlight / HighlightText itself, or it looks like any other row;
//   - a title icon drawn as a picture in the theme's text colour must show its initial instead.
// The media-query forms of "more contrast" and "reduced transparency" must give what the attribute forms
// (data-wm-contrast="more", data-wm-transparency="reduced") give: same placeholder and secondary text colour, same
// solid card inside a window.
const { app, BrowserWindow } = require("electron");
const fs = require("fs"), path = require("path");
const ROOT = path.resolve(__dirname, "../..");
const { fullCss } = require(path.join(ROOT, "tools/theme-four-config/compose.js"));
app.commandLine.appendSwitch("force-color-profile", "srgb");
const THEMES = ["liquid_dark", "liquid_light", "glass_dark", "glass_light"];
let total = 0, failed = 0;
const check = (ok, name, detail) => { total++; if (!ok) failed++; console.log(`${ok ? "ok   -" : "FAIL -"} ${name}${!ok && detail ? " :: " + detail : ""}`); };
const BODY = `<div id="wm-desktop"><div class="wm-window focused" id="win" style="position:absolute;left:20px;top:20px;width:760px;height:520px"><div class="wm-titlebar"><span class="wm-titlebar-icon wm-title-icon wm-round-icon" id="icon" data-icon-source="Terminal" data-icon-kind="glyph"><span class="wm-icon-glyph">T</span></span><div class="wm-title">Title</div></div><div class="wm-body">
<div class="widget-text dim" id="dim">secondary text on the shell</div>
<input type="text" class="widget-textfield" id="f_rest" placeholder="placeholder"><input type="text" class="widget-input" id="f_ph" placeholder="placeholder"><input type="text" class="widget-textfield focused" data-focused="true" id="f_focus" value="focused">
<textarea class="widget-textarea" id="ta_rest"></textarea><select class="widget-dropdown" id="dd_rest"><option>a</option></select>
<div class="widget-search-bar" id="s_rest"><span class="search-icon"></span><input class="search-input" type="text" placeholder="Search"></div>
<div class="widget-search-bar" id="s_focus"><span class="search-icon"></span><input class="search-input" id="s_focus_input" type="text" placeholder="Search"></div>
<ul class="widget-list" id="list"><li class="list-item" id="row">one</li><li class="list-item selected" id="row_sel">two</li></ul>
<div class="widget-context-menu" style="position:static"><div class="context-item" id="ctx">Open</div><div class="context-item selected" id="ctx_sel">Rename</div></div>
<table class="widget-table"><tbody><tr id="tr"><td>a</td></tr><tr class="selected" id="tr_sel"><td>b</td></tr></tbody></table>
<div class="widget-card" id="card"><div class="card-content"><div class="widget-text">card inside a window</div></div></div>
</div></div></div><div id="probe" style="forced-color-adjust:none;background-color:Highlight;color:HighlightText;border:1px solid CanvasText;width:4px;height:4px"></div>`;
process.on("unhandledRejection", e => { console.log("ERROR", e && e.stack || e); app.exit(2); });
app.whenReady().then(async () => {
  const win = new BrowserWindow({ width: 820, height: 620, show: false, webPreferences: { offscreen: true } });
  const js = c => win.webContents.executeJavaScript(c);
  // A page first: a debugger command sent to a window that has loaded nothing never answers.
  await win.loadURL("about:blank");
  win.webContents.debugger.attach("1.3");
  const media = features => win.webContents.debugger.sendCommand("Emulation.setEmulatedMedia", { features });
  await win.webContents.debugger.sendCommand("Emulation.setFocusEmulationEnabled", { enabled: true });
  const READ = `(() => { const g = (id, pe) => getComputedStyle(document.getElementById(id), pe || null); const ol = id => { const c = g(id); return { style: c.outlineStyle, width: c.outlineWidth, color: c.outlineColor }; }; const p = g("probe");
    return { hi: p.backgroundColor, hiText: p.color, canvasText: p.borderTopColor,
      rest: { f: ol("f_rest"), ta: ol("ta_rest"), dd: ol("dd_rest"), s: ol("s_rest") }, focus: ol("f_focus"), search: ol("s_focus"),
      rowSel: [g("row_sel").backgroundColor, g("row_sel").color], row: [g("row").backgroundColor, g("row").color], ctxSel: [g("ctx_sel").backgroundColor, g("ctx_sel").color], trSel: [g("tr_sel").backgroundColor, getComputedStyle(document.querySelector("#tr_sel td")).color],
      icon: { font: g("icon").fontSize, image: g("icon").backgroundImage.slice(0, 20) },
      ph: g("f_ph", "::placeholder").color, phField: g("f_rest", "::placeholder").color, dim: g("dim").color, fg: getComputedStyle(document.querySelector(".wm-title")).color, card: g("card").backgroundColor, cardImage: g("card").backgroundImage.slice(0, 20) }; })()`;
  const painted = o => o.style !== "none" && parseFloat(o.width) > 0;
  for (const theme of THEMES) {
    const html = `<!doctype html><html data-theme="${theme}"><head><meta charset="utf-8"><style>${fullCss(theme, ROOT, "*,*::before,*::after{transition:none!important;animation:none!important}")}</style></head><body class="simple-ui">${BODY}</body></html>`;
    const file = path.join(app.getPath("temp"), `forced_${theme}.html`); fs.writeFileSync(file, html);
    await media([]); await win.loadFile(file); await js("document.fonts.ready.then(() => true)");
    await js(`document.getElementById("s_focus_input").focus({ focusVisible: true }); true`); await new Promise(r => setTimeout(r, 200));
    const plain = await js(READ);
    // Normal mode: nothing here may paint an outline (the proof that pictures are unchanged is taken apart, by pixel comparison).
    check(Object.values(plain.rest).every(o => o.color === "rgba(0, 0, 0, 0)" || !painted(o)), `${theme}, normal: no field has a visible outline at rest`, JSON.stringify(plain.rest));

    await media([{ name: "forced-colors", value: "active" }]); await new Promise(r => setTimeout(r, 200));
    const fc = await js(READ);
    check(Object.values(fc.rest).every(o => !painted(o)), `${theme}, forced colours: a field, a text area, a select and a search bar at rest have no outline`, JSON.stringify(fc.rest));
    check(painted(fc.focus) && fc.focus.color === fc.hi, `${theme}, forced colours: a focused field has a Highlight outline`, JSON.stringify([fc.focus, fc.hi]));
    check(painted(fc.search) && fc.search.color === fc.hi, `${theme}, forced colours: a search bar with the focus inside has a Highlight outline`, JSON.stringify([fc.search, fc.hi]));
    check(fc.rowSel[0] === fc.hi && fc.rowSel[1] === fc.hiText && fc.row[0] !== fc.hi, `${theme}, forced colours: a selected list row is Highlight with HighlightText`, JSON.stringify([fc.rowSel, fc.row, fc.hi, fc.hiText]));
    check(fc.ctxSel[0] === fc.hi && fc.ctxSel[1] === fc.hiText && fc.trSel[0] === fc.hi && fc.trSel[1] === fc.hiText, `${theme}, forced colours: a selected menu entry and a selected table row too`, JSON.stringify([fc.ctxSel, fc.trSel]));
    check(parseFloat(fc.icon.font) >= 10 && fc.icon.image === "none", `${theme}, forced colours: the title icon shows its initial, not a picture in the theme's text colour`, JSON.stringify(fc.icon));

    await media([]); await js(`document.documentElement.setAttribute("data-wm-contrast", "more"); true`); const hcAttr = await js(READ); await js(`document.documentElement.removeAttribute("data-wm-contrast"); true`);
    await media([{ name: "prefers-contrast", value: "more" }]); await new Promise(r => setTimeout(r, 200)); const hcMedia = await js(READ);
    check(hcAttr.ph === hcAttr.fg && hcAttr.dim === hcAttr.fg, `${theme}, more contrast by attribute: placeholder and secondary text have the text colour`, JSON.stringify([hcAttr.ph, hcAttr.dim, hcAttr.fg]));
    check(hcMedia.ph === hcAttr.ph && hcMedia.phField === hcAttr.phField && hcMedia.dim === hcAttr.dim && hcMedia.card === hcAttr.card, `${theme}, more contrast by media query: the same as by attribute`, JSON.stringify([[hcMedia.ph, hcMedia.phField, hcMedia.dim, hcMedia.card], [hcAttr.ph, hcAttr.phField, hcAttr.dim, hcAttr.card]]));

    await media([]); await js(`document.documentElement.setAttribute("data-wm-transparency", "reduced"); true`); const rtAttr = await js(READ); await js(`document.documentElement.removeAttribute("data-wm-transparency"); true`);
    await media([{ name: "prefers-reduced-transparency", value: "reduce" }]); await new Promise(r => setTimeout(r, 200)); const rtMedia = await js(READ);
    check(rtMedia.card === rtAttr.card && rtMedia.cardImage === rtAttr.cardImage && !/, 0(\.\d+)?\)$/.test(rtMedia.card), `${theme}, reduced transparency by media query: a card inside a window is solid, as by attribute`, JSON.stringify([rtMedia.card, rtMedia.cardImage, rtAttr.card, rtAttr.cardImage]));
  }
  console.log(`${total - failed}/${total} passed`);
  app.exit(failed ? 1 : 0);
});
