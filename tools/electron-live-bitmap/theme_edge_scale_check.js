"use strict";
// Electron main: thin control edges at a display scale (gate G5 of the theme score sheet).
//
//   electron theme_edge_scale_check.js <scale> [--try "<liquid_dark>|<liquid_light>|<glass_dark>|<glass_light>"]
//
// A rounded 1 px edge is drawn anti-aliased. At a fractional scale the sides that fall between device pixels are spread
// over two of them and lose about a third of their contrast. That happens above 1 and below 1.5 device pixels per px
// (measured at 1.1, 1.25, 1.33); from 1.5 up the edge is as strong as at 1x (measured at 1.5, 1.75, 1.9, 2). The four
// themes therefore use a stronger control edge in that range only (--ui-border-control-fractional, set by a resolution
// media query) and keep the usual one elsewhere.
// Rows in that range: every side of an unchecked box and of a text field is at least 3:1 against the surface outside it,
// on the shell and on a reading well, at four pixel phases. Rows at the other scales: the query does not match, the edge
// is the usual token, and its weakest side is not under 2.85:1 (the value of the usual edge at 1x by this measure).
// Measure: per side, along its straight part, the strongest pixel within 2 px of the edge against the surface 3 px
// outside; the side's value is the median. --try sets the fractional edge colour per theme without the files (search).
const { app, BrowserWindow } = require("electron");
const fs = require("fs"), path = require("path");
const ROOT = path.resolve(__dirname, "../..");
const { fullCss } = require(path.join(ROOT, "tools/theme-four-config/compose.js"));
const SCALE = Number(process.argv.find(a => /^\d+(\.\d+)?$/.test(a)) || 1);
const TRY = (i => i >= 0 ? process.argv[i + 1].split("|") : null)(process.argv.indexOf("--try"));
app.commandLine.appendSwitch("force-device-scale-factor", String(SCALE));
app.commandLine.appendSwitch("force-color-profile", "srgb");
const THEMES = ["liquid_dark", "liquid_light", "glass_dark", "glass_light"];
const QUERY = "(min-resolution: 1.01dppx) and (max-resolution: 1.49dppx)";
const lin = v => { const s = v / 255; return s <= 0.04045 ? s / 12.92 : Math.pow((s + 0.055) / 1.055, 2.4); };
let total = 0, failed = 0;
const check = (ok, name, detail) => { total++; if (!ok) failed++; console.log(`${ok ? "ok   -" : "FAIL -"} ${name}${!ok && detail ? " :: " + detail : ""}`); };
app.whenReady().then(async () => {
  // A real window, not an offscreen one: offscreen pages report devicePixelRatio 1 at every scale, so the query could never match there.
  const win = new BrowserWindow({ width: 900, height: 520, useContentSize: true, show: false, frame: false, webPreferences: { backgroundThrottling: false } });
  const fractional = SCALE > 1 && SCALE < 1.5;
  for (const [ti, theme] of THEMES.entries()) {
    const group = where => [0, 1, 2, 3].map(p => `<div class="widget-checkbox" style="margin:${p}px 0px 0px ${p}px"><div class="check-box" data-m="box ${where} ${p}"></div><span>Draft</span></div>`).join("") + [0, 1, 2, 3].map(p => `<input type="text" class="widget-textfield" data-m="field ${where} ${p}" style="width:150px;margin:${p}px 0px 0px ${p}px" value="Title">`).join("");
    const extra = "*,*::before,*::after{transition:none!important;animation:none!important;caret-color:transparent!important}" + (TRY ? `@media ${QUERY}{:root{--ui-border-control-fractional:${TRY[ti]}}}` : "");
    const html = `<!doctype html><html data-theme="${theme}"><head><meta charset="utf-8"><style>${fullCss(theme, ROOT, extra)}</style></head><body class="simple-ui"><div id="wm-desktop"><div class="wm-window focused" style="position:absolute;left:20px;top:20px;width:860px;height:480px"><div class="wm-titlebar"><div class="wm-title">Edges</div></div><div class="wm-body"><div class="layout-hbox" style="display:flex;flex-wrap:wrap;gap:14px;padding:10px;align-items:flex-start">${group("shell")}</div><div class="widget-panel"><div class="panel-content"><div class="layout-hbox" style="display:flex;flex-wrap:wrap;gap:14px;align-items:flex-start">${group("well")}</div></div></div></div></div></div></body></html>`;
    const file = path.join(app.getPath("temp"), `edge_scale_${theme}.html`); fs.writeFileSync(file, html);
    await win.loadFile(file); await win.webContents.executeJavaScript("document.fonts.ready.then(() => true)"); await new Promise(r => setTimeout(r, 700));
    const info = await win.webContents.executeJavaScript(`(() => { const probe = document.createElement("div"); probe.style.cssText = "border:1px solid var(--ui-border-control-fractional)"; document.body.appendChild(probe); const frac = getComputedStyle(probe).borderTopColor; probe.remove();
      return { dpr: devicePixelRatio, matches: matchMedia(${JSON.stringify(QUERY)}).matches, edge: getComputedStyle(document.querySelector(".check-box")).borderTopColor, token: getComputedStyle(document.documentElement).getPropertyValue("--ui-border-control").trim(), frac,
        items: [...document.querySelectorAll("[data-m]")].map(e => { const r = e.getBoundingClientRect(); return { name: e.getAttribute("data-m"), l: r.left, t: r.top, w: r.width, h: r.height, rad: Math.min(parseFloat(getComputedStyle(e).borderTopLeftRadius) || 0, r.width / 2, r.height / 2) }; }) }; })()`);
    const im = await win.webContents.capturePage(); const sz = im.getSize(), b = im.toBitmap(); const k = info.dpr;   // not width / 900: the picture can be a few pixels wider than the page
    if (process.env.EDGE_SHOT) fs.writeFileSync(path.join(process.env.EDGE_SHOT, `edge_${theme}_${SCALE}.png`), im.toPNG());
    const L = (x, y) => { const i = (Math.max(0, Math.min(sz.height - 1, Math.round(y))) * sz.width + Math.max(0, Math.min(sz.width - 1, Math.round(x)))) * 4; return 0.2126 * lin(b[i + 2]) + 0.7152 * lin(b[i + 1]) + 0.0722 * lin(b[i]); };
    const ratio = (a, c) => (Math.max(a, c) + 0.05) / (Math.min(a, c) + 0.05);
    const med = v => v.slice().sort((a, c) => a - c)[v.length >> 1];
    let worst = { v: 99, at: "" };
    for (const it of info.items) {
      const sides = {};
      for (const side of ["top", "bottom", "left", "right"]) {
        const horiz = side === "top" || side === "bottom"; const vals = [];
        const from = Math.ceil(((horiz ? it.l : it.t) + it.rad + 1) * k), to = Math.floor(((horiz ? it.l + it.w : it.t + it.h) - it.rad - 1) * k);
        const edge = (side === "top" ? it.t : side === "bottom" ? it.t + it.h : side === "left" ? it.l : it.l + it.w) * k; const out = side === "top" || side === "left" ? -1 : 1;
        for (let u = from; u <= to; u++) { const o = horiz ? L(u, edge + out * 3 * k) : L(edge + out * 3 * k, u); let best = 1; for (let d = -Math.ceil(2 * k); d <= 1; d++) { const p = edge - out * d - (out > 0 ? 1 : 0); best = Math.max(best, ratio(horiz ? L(u, p) : L(p, u), o)); } vals.push(best); }
        if (vals.length) sides[side] = med(vals);
      }
      if (process.env.EDGE_DEBUG) console.log("  ", theme, it.name, Object.entries(sides).map(([s, v]) => s + " " + v.toFixed(2)).join(", "), JSON.stringify([it.l, it.t, it.w, it.h, it.rad]));
      for (const [s, v] of Object.entries(sides)) if (v < worst.v) worst = { v, at: `${it.name}, ${s}` };
    }
    if (fractional) {
      check(info.matches && info.edge === info.frac, `${theme} at ${SCALE}x: the control edge is the fractional-scale token`, JSON.stringify([info.matches, info.edge, info.frac]));
      check(worst.v >= 3, `${theme} at ${SCALE}x: every side of box and field is at least 3:1 (weakest ${worst.v.toFixed(2)}: ${worst.at})`, "");
    } else {
      check(!info.matches && info.edge !== info.frac, `${theme} at ${SCALE}x: the query does not match and the control edge is the usual token`, JSON.stringify([info.matches, info.edge, info.frac, info.dpr]));
      check(worst.v >= 2.85, `${theme} at ${SCALE}x: the usual edge is as strong as at 1x (weakest side ${worst.v.toFixed(2)}: ${worst.at})`, "");
    }
  }
  console.log(`${total - failed}/${total} passed`);
  app.exit(failed ? 1 : 0);
}).catch(e => { console.error(e); app.exit(1); });
