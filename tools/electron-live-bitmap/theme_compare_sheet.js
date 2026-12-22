// HTML sheet of the comparison: measured rows and visual rows kept apart, no scores.
"use strict";
const fs = require("fs");
const path = require("path");

const esc = s => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;");
const range = v => v.length ? `${Math.min(...v)}–${Math.max(...v)}` : "not measured";

// One summary per category. It only counts where a reference measures better than
// one of our columns; it gives no overall verdict. Our three palette mappings are
// never counted, and liquid-glass-react is left out of frame time (its cost on
// this GPU and page has not been separated from the library's own).
const frames = (m, c, mode, tag, key) => Object.entries((m[c] || {})[mode] || {}).filter(([k]) => k.startsWith(`frames-${tag}-`)).map(([, v]) => v[key]);
const PALETTES = ["catppuccin", "nord", "tokyonight"];
function summaries(m, cfg) {
  const ours = cfg.columns.filter(c => c.id.startsWith("ours"));
  const refs = cfg.columns.filter(c => !c.id.startsWith("ours") && !PALETTES.includes(c.id));
  const at = (c, mode, k) => ((m[c] || {})[mode] || {})[k];
  const framesOf = (c, mode, key) => frames(m, c, mode, key === "dropped" ? "vsync" : "unthrottled", key);
  const controls = { "btn-primary": "primary button", "btn-secondary": "secondary button", input: "input", "switch-off": "switch", "checkbox-off": "checkbox", tab1: "tab", radio: "radio group" };
  const categories = {
    "Keyboard operation": (o, r, mode) => {
      const a = at(o, mode, "keys"), b = at(r, mode, "keys"), lost = [];
      if (!a || !b) return lost;
      for (const [id, name] of [["checkbox-off", "checkbox"], ["switch-off", "switch"], ["radio", "radio"], ["tab1", "tab"]]) for (const k of ["Space", "Enter"]) if (a[id] && b[id] && a[id][k] === "nothing" && b[id][k] === "toggles") lost.push(`${k} does not operate the ${name}`);
      const x = a.disabledTab, y = b.disabledTab;
      if (x && y && typeof x === "object" && typeof y === "object") for (const [k, label] of [["hover", "reacts to hover"], ["pressed", "reacts to press"], ["selectedByClick", "is selected by a click"], ["arrowLandsOnIt", "takes arrow-key focus"]]) if (x[k] && !y[k]) lost.push(`disabled tab ${label}`);
      return lost;
    },
    Contrast: (o, r, mode) => {
      const a = at(o, mode, "contrast"), b = at(r, mode, "contrast");
      return a && b && b.below4_5 < a.below4_5 ? [`runs below 4.5:1: ${b.below4_5} against ${a.below4_5}`] : [];
    },
    "State changes": (o, r, mode) => {
      const a = at(o, mode, "states"), b = at(r, mode, "states"), lost = [];
      if (!a || !b) return lost;
      for (const id of ["btn-disabled", "switch-disabled", "checkbox-disabled", "input-disabled"]) if (a[id] && b[id]) for (const [key, label] of [["hover", "reacts to hover"], ["pressed", "reacts to press"]]) if (a[id][key] > 0 && b[id][key] === 0) lost.push(`disabled ${id.split("-")[0]} ${label}`);
      for (const [id, name] of Object.entries(controls)) {
        for (const [key, label] of [["hover", "hover"], ["pressed", "press"], ["pressedVsHover", "press distinct from hover"], ["focus", "focus"]]) {
          if (a[id] && b[id] && (a[id][key] === 0 || typeof a[id][key] === "string") && b[id][key] > 0) lost.push(`${name} ${label}`);
        }
      }
      if (a.tab1 && b.tab1 && !a.tab1.arrowMovesToNextTab && b.tab1.arrowMovesToNextTab) lost.push("arrow keys move tabs");
      return lost;
    },
    Motion: (o, r, mode) => {
      const a = at(o, mode, "motion"), b = at(r, mode, "motion"), lost = [];
      for (const n of ["press", "switch", "tab", "menu", "dialog", "toast"]) {
        const x = a && a[n], y = b && b[n], xd = (at(o, mode, "motiondrop") || {})[n], yd = (at(r, mode, "motiondrop") || {})[n];
        if (!x || !y || !y.changed || !y.animations) continue;
        if (!x.changed || !x.animations) lost.push(`${n}: the reference animates, ours does not`);
        // Counted only when the ranges over the three runs do not overlap.
        else if (xd && yd && xd.dropped && yd.dropped && Math.max(...yd.dropped) < Math.min(...xd.dropped)) lost.push(`${n}: ${yd.dropped.join(",")} missed intervals against ${xd.dropped.join(",")}`);
      }
      return lost;
    },
    "Reduced modes": (o, r, mode) => {
      const a = at(o, mode, "reduced"), b = at(r, mode, "reduced"), lost = [];
      if (!a || !b) return lost;
      for (const n of ["menu", "dialog"]) {
        if (a.reducedMotion[n].longestMs > b.reducedMotion[n].longestMs) lost.push(`${n} under reduced motion: ${b.reducedMotion[n].longestMs} ms against ${a.reducedMotion[n].longestMs} ms`);
        if (a.reducedTransparency[n].backdropFilters > b.reducedTransparency[n].backdropFilters) lost.push(`${n} under reduced transparency: ${b.reducedTransparency[n].backdropFilters} blur layers against ${a.reducedTransparency[n].backdropFilters}`);
      }
      return lost;
    },
    "Frame time": (o, r, mode) => {
      if (r === "liquidglass") return [];
      const lost = [];
      for (const [key, label] of [["p50", "unthrottled p50"], ["p95", "unthrottled p95"], ["dropped", "missed vsync intervals"]]) {
        const a = framesOf(o, mode, key), b = framesOf(r, mode, key);
        // Counted only when the two ranges over the runs do not overlap.
        if (a.length && b.length && Math.max(...b) < Math.min(...a)) lost.push(`${label}: ${range(b)} against ${range(a)}`);
      }
      return lost;
    },
  };
  const measured = { Contrast: "contrast", "State changes": "states", Motion: "motion", "Reduced modes": "reduced", "Keyboard operation": "keys" };
  return Object.entries(categories).map(([title, f]) => {
    const has = (c, mode) => title === "Frame time" ? framesOf(c, mode, "p50").length > 0 : !!at(c, mode, measured[title]);
    const lines = [];
    for (const o of ours) for (const mode of ["light", "dark"]) {
      if (!has(o.id, mode)) { lines.push(`<li>${esc(o.label)}, ${mode}: not measured</li>`); continue; }
      const lost = refs.map(r => [r, f(o.id, r.id, mode)]).filter(([, v]) => v.length);
      // A tie: neither side measures better than the other on any of the category's measures.
      const tied = refs.filter(r => has(r.id, mode) && !(title === "Frame time" && r.id === "liquidglass") && !f(o.id, r.id, mode).length && !f(r.id, o.id, mode).length).map(r => r.label);
      const ties = tied.length ? " Ties with: " + esc(tied.join(", ")) + "." : "";
      lines.push(`<li>${esc(o.label)}, ${mode}: ${lost.length ? "loses to<ul>" + lost.map(([r, v]) => `<li>${esc(r.label)}: ${esc(v.join("; "))}</li>`).join("") + "</ul>" : "no reference measures better on these measures."}${ties}</li>`);
    }
    return `<h3>${title}</h3><ul>${lines.join("") || "<li>our columns are not in this run</li>"}</ul>`;
  }).join("");
}

function write(out) {
  const read = f => JSON.parse(fs.readFileSync(path.join(out, f), "utf8"));
  const cfg = read("config.json"), meta = read("meta.json");
  const m = fs.existsSync(path.join(out, "metrics.json")) ? read("metrics.json") : {};
  const get = (c, mode, k) => ((m[c] || {})[mode] || {})[k];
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
    ...["vsync", "unthrottled"].flatMap(tag => ["p50", "p95"].map(k => [`frame ${k} ms, ${tag} (range of runs)`, (c, mode) => range(frames(m, c, mode, tag, k))])),
    ...["menu", "dialog"].flatMap(n => [
      [`${n}: longest animation ms, normal → reduced motion`, (c, mode) => { const x = get(c, mode, "reduced"); return x ? `${x.normal[n].longestMs} → ${x.reducedMotion[n].longestMs}` : "not measured"; }],
      [`${n}: backdrop-filter layers, normal → reduced transparency`, (c, mode) => { const x = get(c, mode, "reduced"); return x ? `${x.normal[n].backdropFilters} → ${x.reducedTransparency[n].backdropFilters}` : "not measured"; }],
    ]),
    ...["press", "switch", "tab", "menu", "dialog", "toast"].map(n => [`motion ${n}: declared ms / settle ms / overshoot % / missed rAF intervals (3 runs)`, (c, mode) => {
      const x = (get(c, mode, "motion") || {})[n], d = (get(c, mode, "motiondrop") || {})[n];
      return !x ? "not measured" : x.error ? "failed: " + esc(x.error) : !x.changed ? "no visible change" : `${x.longestMs} / ${x.settleMs ?? "not sampled"} / ${x.overshootPct ?? "not sampled"}${x.easingOvershoots ? " (curve overshoots)" : ""} / ${d && d.dropped ? d.dropped.join(",") : "not measured"}`;
    }]),
    ...["vsync"].map(tag => [`window drag: missed vsync intervals during 299 frames, ${tag} (range of runs)`, (c, mode) => range(frames(m, c, mode, tag, "dropped"))]),
  ];
  const table = mode => `<h2>Measured (${mode})</h2><table><tr><th>row</th>${cfg.columns.map(c => `<th>${esc(c.label)}</th>`).join("")}</tr>${rows.map(([name, f]) => `<tr><th>${name}</th>${cfg.columns.map(c => `<td>${f(c.id, mode)}</td>`).join("")}</tr>`).join("")}</table>`;
  const img = name => fs.existsSync(path.join(out, "montage", name)) ? `<h3>${name}</h3><a href="montage/${name}"><img src="montage/${name}"></a>` : "";
  const montages = fs.existsSync(path.join(out, "montage")) ? fs.readdirSync(path.join(out, "montage")).sort() : [];
  const lic = `<table><tr><th>package</th><th>version</th><th>licence</th><th>licence file says</th></tr>${meta.licences.map(l => `<tr><td>${esc(l.name)}</td><td>${esc(l.version)}</td><td>${esc(l.licence)}</td><td>${esc(l.firstLines)}</td></tr>`).join("")}</table>`;
  fs.writeFileSync(path.join(out, "sheet.html"), `<!doctype html><meta charset="utf-8"><title>Theme comparison</title>
<style>body{font:13px sans-serif;margin:16px}table{border-collapse:collapse;margin-bottom:24px}td,th{border:1px solid #999;padding:4px 8px;text-align:left;vertical-align:top}img{max-width:100%}</style>
<h1>Our themes and real libraries</h1>${meta.ours.appScripts ? "" : '<p style="font-size:24px;color:#c00"><b>VOID for our columns: every picture and number of ours below was captured with data-wm-fx="full", which the app never sets. Do not quote them.</b></p>'}<p>Earlier pictures and motion numbers of our columns (rehearsal and before, 2026-12-22) are void: the harness had set data-wm-fx="full", which the app never sets.</p><p>Electron ${esc(meta.electron)}, GPU raster: ${esc(((m._control || {}).gpu || {}).result?.renderer || "not recorded")}. Pages at rest are captured 1000 ms after load. ${cfg.columns.some(c => c.id.startsWith("ours")) ? `Ours: ${esc(meta.ours.ref)}, ${esc(meta.ours.appScripts || "")}.` : "Our themes are NOT in this sheet: their fonts are not yet loaded by the app; they are to be added when the fonts are merged."} No column is scored. Catppuccin, Nord and Tokyo Night are palettes mapped onto shadcn/ui by us; their numbers judge our mapping as much as the palette, so no claim about ours being better rests on them.</p>
${(() => { const x = (cfg.columns || []).filter(c => c.id.startsWith("ours")).flatMap(c => ["light", "dark"].map(m => [c.label + " " + m, c.id + "/" + m + "/extra-fx-full.png"])).filter(([, f]) => fs.existsSync(path.join(out, f))); return x.length ? '<h2>Extra, not counted: data-wm-fx="full"</h2><p>The app does not set this attribute, so these are not what it shows. No number on this sheet comes from them.</p>' + x.map(([n, f]) => '<figure style="display:inline-block;width:45%"><figcaption>' + esc(n) + ' (full effects, not counted)</figcaption><img style="width:100%" src="' + f + '"></figure>').join("") : ""; })()}<h2>Read this first</h2><ul>${fs.existsSync(path.join(out, "notes.txt")) ? fs.readFileSync(path.join(out, "notes.txt"), "utf8").split("\n").filter(Boolean).map(l => `<li>${esc(l)}</li>`).join("") : ""}</ul><h2>Display</h2><p>At the start of the run: ${esc(((meta.loads || [])[0] || {}).display || "not recorded")} (state per pass is in the load table). The harness asks Windows to keep the display from sleeping; it does not wake one that is off.</p><h2>What the harness adds to each column</h2><table><tr><th>column</th><th>added by the harness</th></tr>${(meta.adds || []).map(a => `<tr><td>${esc(a.column)}</td><td>${esc(a.added || "page layout CSS, radio group laid out as a row, third tab disabled by the harness")}</td></tr>`).join("")}</table><p>For every column: the same wallpaper, window position and content; helper styles that hide text for the contrast measure. Reduced modes are emulated as operating-system settings only, for every column.</p>
<h2>Keys (Space, Enter, disabled tab)</h2><table><tr><th>column</th><th>mode</th><th>result</th></tr>${cfg.columns.flatMap(c => ["light", "dark"].map(mode => `<tr><td>${esc(c.label)}</td><td>${mode}</td><td>${esc(JSON.stringify(((m[c.id] || {})[mode] || {}).keys || "not measured"))}</td></tr>`)).join("")}</table><p>By the ARIA pattern Enter does not toggle a checkbox or a radio button.</p><h2>Summary by category: where our columns lose or tie</h2>${summaries(m, cfg)}<p>Palette columns are marked own mapping and are in no claim. liquid-glass-react frame times are shown but not used: they are not shown to be independent of the GT 705 or of our page.</p><h2>Host load before each pass</h2><table><tr><th>pass</th><th>time</th><th>CPU busy %</th><th>free GB</th><th>build, node and electron processes</th></tr>${(meta.loads || []).map(l => `<tr><td>${esc(l.pass)}</td><td>${esc(l.at)}</td><td>${l.cpuBusyPct}</td><td>${l.freeGB}</td><td>${esc(Object.entries(l.processes).map(([n, k]) => n + " x" + k).join(", "))}</td></tr>`).join("")}</table>${table("light")}${table("dark")}<h2>Visual (for a person to judge)</h2>${montages.map(img).join("")}<h2>Versions and licences</h2>${lic}`);
}
module.exports = { write };
if (require.main === module) write(path.join(path.resolve(process.argv[2] || "C:/dev/wt/theme-gallery-out"), "compare"));
