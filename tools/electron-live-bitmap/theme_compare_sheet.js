// HTML sheet of the comparison: measured rows and visual rows kept apart, no scores.
"use strict";
const fs = require("fs");
const path = require("path");

const esc = s => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;");
const range = v => v.length ? `${Math.min(...v)}–${Math.max(...v)}` : "not measured";

function write(out) {
  const read = f => JSON.parse(fs.readFileSync(path.join(out, f), "utf8"));
  const cfg = read("config.json"), meta = read("meta.json");
  const m = fs.existsSync(path.join(out, "metrics.json")) ? read("metrics.json") : {};
  const get = (c, mode, k) => ((m[c] || {})[mode] || {})[k];
  const frames = (c, mode, tag, key) => Object.entries((m[c] || {})[mode] || {}).filter(([k]) => k.startsWith(`frames-${tag}-`)).map(([, v]) => v[key]);
  const covered = (s, state) => {
    const v = Object.values(s || {});
    return v.length ? `${v.filter(e => typeof e[state] === "number" && e[state] > 0).length}/${v.length}` : "not measured";
  };
  const rows = [
    ["font injection", c => esc((meta.fontInjection || {})[c] || "not recorded")],
    ["font used (button / table cell)", (c, mode) => { const x = get(c, mode, "fonts"); return x ? esc(x.button + " / " + x.tableCell) : "not measured"; }],
    ["text runs &lt; 4.5:1 / total", (c, mode) => { const x = get(c, mode, "contrast"); return x ? `${x.below4_5} / ${x.textRuns}` : "not measured"; }],
    ["lowest ratio (median)", (c, mode) => { const x = get(c, mode, "contrast"); return x ? `${x.min} (${x.median})` : "not measured"; }],
    ["unmeasured text runs", (c, mode) => { const x = get(c, mode, "contrast"); return x ? x.unmeasured.length : "not measured"; }],
    ["hover changes pixels", (c, mode) => covered(get(c, mode, "states"), "hover")],
    ["pressed differs from rest", (c, mode) => covered(get(c, mode, "states"), "pressed")],
    ["pressed differs from hover", (c, mode) => covered(get(c, mode, "states"), "pressedVsHover")],
    ["keyboard focus changes pixels", (c, mode) => covered(get(c, mode, "states"), "focus")],
    ...["vsync", "unthrottled"].flatMap(tag => ["p50", "p95"].map(k => [`frame ${k} ms, ${tag} (range of runs)`, (c, mode) => range(frames(c, mode, tag, k))])),
    ...["menu", "dialog"].flatMap(n => [
      [`${n}: longest animation ms, normal → reduced motion`, (c, mode) => { const x = get(c, mode, "reduced"); return x ? `${x.normal[n].longestMs} → ${x.reducedMotion[n].longestMs}` : "not measured"; }],
      [`${n}: backdrop-filter layers, normal → reduced transparency`, (c, mode) => { const x = get(c, mode, "reduced"); return x ? `${x.normal[n].backdropFilters} → ${x.reducedTransparency[n].backdropFilters}` : "not measured"; }],
    ]),
    ...["press", "switch", "tab", "menu", "dialog", "toast"].map(n => [`motion ${n}: declared ms / settle ms / overshoot % / missed rAF intervals (3 runs)`, (c, mode) => {
      const x = (get(c, mode, "motion") || {})[n];
      return !x ? "not measured" : x.error ? "failed: " + esc(x.error) : !x.changed ? "no visible change" : `${x.longestMs} / ${x.settleMs ?? "not sampled"} / ${x.overshootPct ?? "not sampled"}${x.easingOvershoots ? " (curve overshoots)" : ""} / ${x.dropped.join(",")}`;
    }]),
    ...["vsync"].map(tag => [`window drag: missed vsync intervals during 299 frames, ${tag} (range of runs)`, (c, mode) => range(frames(c, mode, tag, "dropped"))]),
  ];
  const table = mode => `<h2>Measured (${mode})</h2><table><tr><th>row</th>${cfg.columns.map(c => `<th>${esc(c.label)}</th>`).join("")}</tr>${rows.map(([name, f]) => `<tr><th>${name}</th>${cfg.columns.map(c => `<td>${f(c.id, mode)}</td>`).join("")}</tr>`).join("")}</table>`;
  const img = name => fs.existsSync(path.join(out, "montage", name)) ? `<h3>${name}</h3><a href="montage/${name}"><img src="montage/${name}"></a>` : "";
  const montages = fs.existsSync(path.join(out, "montage")) ? fs.readdirSync(path.join(out, "montage")).sort() : [];
  const lic = `<table><tr><th>package</th><th>version</th><th>licence</th><th>licence file says</th></tr>${meta.licences.map(l => `<tr><td>${esc(l.name)}</td><td>${esc(l.version)}</td><td>${esc(l.licence)}</td><td>${esc(l.firstLines)}</td></tr>`).join("")}</table>`;
  fs.writeFileSync(path.join(out, "sheet.html"), `<!doctype html><meta charset="utf-8"><title>Theme comparison</title>
<style>body{font:13px sans-serif;margin:16px}table{border-collapse:collapse;margin-bottom:24px}td,th{border:1px solid #999;padding:4px 8px;text-align:left;vertical-align:top}img{max-width:100%}</style>
<h1>Our themes and real libraries</h1><p>Electron ${esc(meta.electron)}, GPU raster: ${esc(((m._control || {}).gpu || {}).result?.renderer || "not recorded")}. Pages at rest are captured 1000 ms after load. ${cfg.columns.some(c => c.id.startsWith("ours")) ? `Ours: ${esc(meta.ours.ref)}.` : "Our themes are NOT in this sheet: their fonts are not yet loaded by the app; they are to be added when the fonts are merged."} No column is scored. Catppuccin, Nord and Tokyo Night are palettes mapped onto shadcn/ui by us; their numbers judge our mapping as much as the palette, so no claim about ours being better rests on them.</p>
${table("light")}${table("dark")}<h2>Visual (for a person to judge)</h2>${montages.map(img).join("")}<h2>Versions and licences</h2>${lic}`);
}
module.exports = { write };
if (require.main === module) write(path.join(path.resolve(process.argv[2] || "C:/dev/wt/theme-gallery-out"), "compare"));
