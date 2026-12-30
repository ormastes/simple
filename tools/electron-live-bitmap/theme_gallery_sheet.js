"use strict";
// Electron main process: build contact_sheet.html and contact_sheet.png from
// the per-theme metrics.json and PNGs under THEME_GALLERY_DIR.

const { app, BrowserWindow, nativeImage } = require("electron");
const fs = require("fs");
const path = require("path");

const root = path.resolve(process.env.THEME_GALLERY_DIR || "build/theme_gallery");
const esc = v => String(v).replace(/&/g, "&amp;").replace(/</g, "&lt;");

const VIEWS = ["scene", "gallery_controls", "gallery_data", "gallery_shell", "scene_reduced_motion", "scene_reduced_transparency", "input_typing", "input_scroll"];
const ROWS = [
  ["contrast: text runs / <4.5 (gallery)", m => `${m.contrast.gallery.textRuns} / ${m.contrast.gallery.below4_5}`],
  ["contrast min / median (gallery)", m => `${m.contrast.gallery.min} / ${m.contrast.gallery.median}`],
  ["contrast min / <4.5 (scene)", m => `${m.contrast.scene.min} / ${m.contrast.scene.below4_5}`],
  ["frame p50 / p95 ms", m => `${m.frames.p50Ms} / ${m.frames.p95Ms}`],
  ["dropped frames / samples", m => `${m.frames.droppedFrames} / ${m.frames.samples}`],
  ["gpu compositing", m => m.gpuFeatureStatus.gpu_compositing],
  ["window backdrop-filter", m => m.windowBackdropFilter],
  ["reduced motion: changed px", m => m.reducedMotion.changedPixelsVsDefault],
  ["reduced transparency: changed px", m => m.reducedTransparency.changedPixelsVsDefault],
  ["states with no visible style", m => Object.entries(m.states).flatMap(([k, v]) => (v.noVisibleStyle || []).map(s => `${k}:${s}`)).join(" ") || "none"],
  ["missing widgets", m => m.missingWidgets.join(" ") || "none"],
];

async function main() {
  await app.whenReady();
  const themes = fs.readdirSync(root).filter(d => fs.existsSync(path.join(root, d, "metrics.json"))).sort();
  if (!themes.length) throw new Error("no metrics.json under " + root);
  const metrics = themes.map(t => JSON.parse(fs.readFileSync(path.join(root, t, "metrics.json"), "utf8")));
  const head = `<tr><th></th>${themes.map(t => `<th>${esc(t)}</th>`).join("")}</tr>`;
  const table = ROWS.map(([label, f]) => `<tr><th>${esc(label)}</th>${metrics.map(m => `<td>${esc(f(m))}</td>`).join("")}</tr>`).join("");
  // Show thumbnails (full image one click away): hundreds of full-size captures
  // on one page stall the renderer.
  const thumb = (t, file) => {
    const img = nativeImage.createFromPath(path.join(root, t, file));
    if (img.isEmpty()) throw new Error(`unreadable image ${t}/${file}`);
    const name = `thumbs/${t}__${file}`;
    fs.mkdirSync(path.join(root, "thumbs"), { recursive: true });
    fs.writeFileSync(path.join(root, name), (img.getSize().width > 352 ? img.resize({ width: 352, quality: "best" }) : img).toPNG());
    return name;
  };
  const imgRow = (label, file) => `<tr><th>${esc(label)}</th>${themes.map(t => fs.existsSync(path.join(root, t, file)) ? `<td><a href="${t}/${file}"><img src="${thumb(t, file)}"></a></td>` : "<td>-</td>").join("")}</tr>`;
  const stateFiles = [...new Set(themes.flatMap(t => fs.readdirSync(path.join(root, t)).filter(f => f.startsWith("state_"))))].sort();
  const html = `<!DOCTYPE html><html><head><meta charset="utf-8"><title>Theme contact sheet</title><style>
body{font:13px system-ui;background:#777;color:#000;margin:12px}table{border-collapse:collapse;background:#fff}
th,td{border:1px solid #999;padding:4px;vertical-align:top;max-width:360px;word-break:break-word}img{width:352px;display:block}
.s img{width:auto;max-width:352px}
tr>th:first-child{min-width:240px;text-align:left}</style></head><body>
<h2>Theme gallery, Electron ${esc(metrics[0].electron)}</h2>
<table>${head}${table}${VIEWS.map(v => imgRow(v, v + ".png")).join("")}</table>
<h3>Forced states</h3><table class="s">${head}${stateFiles.map(f => imgRow(f.replace(/^state_|\.png$/g, ""), f)).join("")}</table>
</body></html>`;
  const out = path.join(root, "contact_sheet.html");
  fs.writeFileSync(out, html);
  const width = 260 + themes.length * 366;
  const win = new BrowserWindow({ show: true, x: 0, y: 0, width: 1200, height: 900, webPreferences: { backgroundThrottling: false } });
  win.webContents.debugger.attach("1.3");
  await win.loadFile(out);
  await new Promise(r => setTimeout(r, 1500)); // rAF does not fire for this window
  const height = await win.webContents.executeJavaScript("document.documentElement.scrollHeight");
  // One capture of the whole sheet hangs the compositor (about 3200 px wide and
  // thousands tall), so capture it in tiles and join them in a canvas.
  const scale = 0.5, tile = 1600;
  const tiles = [];
  for (let y = 0; y < height; y += tile) for (let x = 0; x < width; x += tile) {
    const clip = { x, y, width: Math.min(tile, width - x), height: Math.min(tile, height - y), scale };
    const shot = await Promise.race([
      win.webContents.debugger.sendCommand("Page.captureScreenshot", { format: "png", captureBeyondViewport: true, clip }),
      new Promise((_, reject) => setTimeout(() => reject(new Error(`tile capture timed out at ${x},${y}`)), 30000)),
    ]);
    tiles.push({ x: x * scale, y: y * scale, url: "data:image/png;base64," + shot.data });
  }
  const joined = await win.webContents.executeJavaScript(`(async () => {
    const c = document.createElement("canvas"); c.width = ${Math.ceil(width * scale)}; c.height = ${Math.ceil(height * scale)};
    const g = c.getContext("2d");
    for (const t of ${JSON.stringify(tiles)}) { const i = new Image(); i.src = t.url; await i.decode(); g.drawImage(i, t.x, t.y); }
    return c.toDataURL("image/png").split(",")[1];
  })()`);
  fs.writeFileSync(path.join(root, "contact_sheet.png"), Buffer.from(joined, "base64"));
  console.log(`contact_sheet=${out} themes=${themes.join(",")} height=${height}`);
  app.exit(0);
}

app.commandLine.appendSwitch("force-device-scale-factor", "1");
main().catch(err => { console.error(err.stack || err); app.exit(1); });
