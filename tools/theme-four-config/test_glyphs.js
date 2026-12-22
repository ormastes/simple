"use strict";
// Electron main: the flattened glyph table against the original SVG, drawn by Chromium for 16, 20 and 40 px.
//
//   electron test_glyphs.js [--limit <levels>] [--sizes 16,20,40]
//
// Three drawings side by side as inline SVG with the same stroke (1.5 of 16 units, round caps and joins, black on
// white): O, the original elements of the --ui-glyph-* token; P, the same drawing with rect and circle written as
// paths with true arcs; T, the table's polylines. Per glyph and size the largest difference of any pixel, in levels
// of 255, and in brackets the number of pixels more than 8 levels apart.
//
// Two ways of drawing:
//   area    drawn 16 times larger and averaged down to the size, 256 samples per pixel. This shows where the ink
//           is, and so what the flattening costs. The limit (default 8 levels) applies to T-O here.
//   direct  drawn by Chromium at the size itself. Its antialiasing works in steps of 32 levels and differs between
//           a rect or circle element, a path and a polyline of the same outline: O-P is that difference with no
//           table involved, and T-O cannot be smaller than it. Printed, not limited.
const { app, BrowserWindow } = require("electron");
const path = require("path");
const { table, NAMES, svgOf, THEMES, exactPaths, nameForLabel } = require("./glyphs.js");
const { fullCss } = require("./compose.js");
// Labels for the rule list: one per rule, upper case, two that match two rules, and two that match none.
const LABELS = ["Files", "FINDER", "Terminal", "zsh shell", "Text Editor", "Notes", "Inspector", "Settings", "Browser", "Web", "Web File Browser", "Edit shell", "Shell settings", "Finder notes", "Calculator", "Paint"];
const LIMIT = (i => i >= 0 ? Number(process.argv[i + 1]) : 8)(process.argv.indexOf("--limit"));
const WIDTH = 2200;
const SIZES = (i => i >= 0 ? process.argv[i + 1].split(",").map(Number) : [16, 20, 40])(process.argv.indexOf("--sizes"));
app.on("window-all-closed", () => {});
const main = async () => {
  const win = new BrowserWindow({ width: WIDTH, height: 700, useContentSize: true, show: false, webPreferences: { offscreen: true } });
  const glyphs = table(); let bad = 0; const worst = { area: { "T-O": 0, "T-P": 0, "O-P": 0 }, direct: { "T-O": 0, "T-P": 0, "O-P": 0 } };
  for (const name of NAMES) {
    const original = svgOf(THEMES[1], name);
    const inner = /<svg[^>]*>([\s\S]*)<\/svg>/.exec(original)[1];
    const exact = exactPaths(original).map(d => `<path d="${d}"/>`).join("");
    const poly = glyphs[name].map(l => `<polyline points="${l.map(p => (p[0] / 256) + "," + (p[1] / 256)).join(" ")}"/>`).join("");
    const row = [];
    for (const size of SIZES) {
      const part = [];
      for (const [label, factor] of [["area", 16], ["direct", 1]]) {
        const px = size * factor;
        const svg = (id, content) => `<svg id="${id}" width="${px}" height="${px}" viewBox="0 0 16 16" fill="none" stroke="#000" stroke-width="1.5" stroke-linecap="round" stroke-linejoin="round">${content}</svg>`;
        const html = `<!doctype html><html><body style="margin:0;background:#fff"><div style="display:flex;gap:20px;padding:10px">${svg("o", inner)}${svg("p", exact)}${svg("t", poly)}</div></body></html>`;
        await win.loadURL("data:text/html;charset=utf-8," + encodeURIComponent(html));
        await new Promise(r => setTimeout(r, 200));
        const img = await win.webContents.capturePage(); const w = img.getSize().width, b = img.toBitmap();
        // Positions from the page, in device pixels: the capture may not be at scale 1.
        const pos = await win.webContents.executeJavaScript(`["o", "p", "t"].map(id => { const r = document.getElementById(id).getBoundingClientRect(); return [r.left, r.top, r.width]; })`);
        const k = w / WIDTH; const at = pos.map(q => [Math.round(q[0] * k), Math.round(q[1] * k)]); const f = Math.round(pos[0][2] * k) / size;
        if (f !== Math.round(f) || pos.some((q, i) => Math.abs(q[0] * k - at[i][0]) > 0.01 || Math.abs(q[1] * k - at[i][1]) > 0.01)) { console.log(`${name} ${size}px ${label}: the drawings are not on whole device pixels (scale ${k})`); bad++; continue; }
        // One value per pixel of the size: the mean of its f x f device pixels.
        const cell = (A, x, y) => { let s = 0; for (let v = 0; v < f; v++) for (let u = 0; u < f; u++) s += b[((A[1] + y * f + v) * w + A[0] + x * f + u) * 4]; return s / (f * f); };
        const grid = at.map(A => { const g = []; for (let y = 0; y < size; y++) for (let x = 0; x < size; x++) g.push(cell(A, x, y)); return g; });
        const cmp = (A, B) => { let max = 0, over = 0; for (let i = 0; i < A.length; i++) { const d = Math.abs(A[i] - B[i]); if (d > max) max = d; if (d > 8) over++; } return [Math.round(max * 10) / 10, over]; };
        if (!grid[2].some(v => v < 128)) { bad++; part.push(`${label} NOTHING DRAWN`); continue; }
        const r = { "T-O": cmp(grid[2], grid[0]), "T-P": cmp(grid[2], grid[1]), "O-P": cmp(grid[0], grid[1]) };
        for (const key of Object.keys(r)) if (r[key][0] > worst[label][key]) worst[label][key] = r[key][0];
        if (label === "area" && r["T-O"][0] > LIMIT) bad++;
        part.push(`${label} ` + Object.keys(r).map(key => `${key} ${r[key][0]} (${r[key][1]})`).join(", "));
      }
      row.push(`${size}px: ${part.join(" | ")}`);
    }
    console.log(`${name}\n  ${row.join("\n  ")}`);
  }
  // The label rules: the glyph the package CSS gives a round icon, against the table's first-match list.
  for (const theme of THEMES) {
    const html = `<!doctype html><html><head><style>${fullCss(theme, path.resolve(__dirname, "../.."))}</style></head><body>${LABELS.map((l, i) => `<span class="wm-round-icon wm-taskbar-icon" id="l${i}" data-icon-source="${l}">${l[0]}</span>`).join("")}</body></html>`;
    await win.loadURL("data:text/html;charset=utf-8," + encodeURIComponent(html));
    const got = await win.webContents.executeJavaScript(`(${JSON.stringify(LABELS)}).map((l, i) => getComputedStyle(document.getElementById("l" + i)).backgroundImage)`);
    const tokens = await win.webContents.executeJavaScript(`(${JSON.stringify(NAMES)}).map(n => getComputedStyle(document.documentElement).getPropertyValue("--ui-glyph-" + n).trim())`);
    const payload = v => (/svg\+xml,(.*)"\)$/.exec(v) || [null, v])[1];
    let wrong = 0;
    LABELS.forEach((l, i) => { const css = got[i] === "none" ? "" : (NAMES.find((n, k) => payload(tokens[k]) === payload(got[i])) || "?"); if (css !== nameForLabel(l)) { wrong++; console.log(`  ${theme}: label "${l}": the CSS gives "${css}", the rule list "${nameForLabel(l)}"`); } });
    if (wrong) bad++;
    console.log(`${theme}: label rules, ${LABELS.length - wrong} of ${LABELS.length} labels get the glyph the package CSS gives`);
  }
  console.log(`${bad ? "FAILED" : "passed"}: largest difference of 255, table against original: area ${worst.area["T-O"]} (limit ${LIMIT}), direct ${worst.direct["T-O"]}; original against its own path form: area ${worst.area["O-P"]}, direct ${worst.direct["O-P"]}`);
  console.log(`note: drawn directly, the table is up to ${worst.direct["T-O"]} of 255 from the original and is not pixel-equal to it. Finer flattening does not lower that figure: Chromium's antialiasing moves in steps of 32 levels at these sizes, and it draws the original's own rect and circle elements up to ${worst.direct["O-P"]} levels differently from the same outline as a path. The limit applies to the area figure.`);
  app.exit(bad ? 1 : 0);
};
// Every failure ends the process: an unhandled rejection would leave a window-less app running for ever.
app.whenReady().then(main).catch(e => { console.error(String(e && e.stack || e)); app.exit(1); });
setTimeout(() => { console.error("timeout"); app.exit(1); }, 120000);
