const { app, nativeImage } = require("electron");
const fs = require("fs");
const path = require("path");

function argValue(flag, fallback) {
  const idx = process.argv.indexOf(flag);
  if (idx >= 0 && idx + 1 < process.argv.length) {
    return process.argv[idx + 1];
  }
  return fallback;
}

const COMPARE_DIR = path.resolve(argValue("--captures", argValue("--dir", process.cwd())));

function readJson(p) {
  return JSON.parse(fs.readFileSync(p, "utf8"));
}

function readTextSafe(p, fallback = "") {
  try {
    return fs.readFileSync(p, "utf8");
  } catch (_) {
    return fallback;
  }
}

function sizeKb(absPath) {
  return Number((fs.statSync(absPath).size / 1024).toFixed(1));
}

function generateDiffPng(chromeAbs, simpleAbs, diffAbs) {
  const imgA = nativeImage.createFromPath(chromeAbs);
  const imgB = nativeImage.createFromPath(simpleAbs);
  if (imgA.isEmpty() || imgB.isEmpty()) {
    throw new Error(`Empty image comparing ${chromeAbs} vs ${simpleAbs}`);
  }
  const szA = imgA.getSize();
  const szB = imgB.getSize();
  if (szA.width !== szB.width || szA.height !== szB.height) {
    throw new Error(`Size mismatch: ${chromeAbs} (${szA.width}x${szA.height}) vs ${simpleAbs} (${szB.width}x${szB.height})`);
  }
  const bufA = imgA.toBitmap();
  const bufB = imgB.toBitmap();
  const out = Buffer.alloc(bufA.length);
  for (let i = 0; i < bufA.length; i += 4) {
    out[i] = Math.min(255, Math.abs(bufA[i] - bufB[i]) * 4);
    out[i + 1] = Math.min(255, Math.abs(bufA[i + 1] - bufB[i + 1]) * 4);
    out[i + 2] = Math.min(255, Math.abs(bufA[i + 2] - bufB[i + 2]) * 4);
    out[i + 3] = 255;
  }
  const diffImg = nativeImage.createFromBitmap(out, { width: szA.width, height: szA.height });
  fs.mkdirSync(path.dirname(diffAbs), { recursive: true });
  fs.writeFileSync(diffAbs, diffImg.toPNG());
}

function normalizeRel(absOrRel) {
  const abs = path.isAbsolute(absOrRel) ? absOrRel : path.join(COMPARE_DIR, absOrRel);
  return path.relative(COMPARE_DIR, abs).replace(/\\/g, "/");
}

app.whenReady().then(() => {
  try {
    const existing = readJson(path.join(COMPARE_DIR, "all_suites_manifest.json"));
    const guiManifest = readJson(path.join(COMPARE_DIR, "gui_liquid/gui_liquid_manifest.json"));
    const evtManifest = readJson(path.join(COMPARE_DIR, "sys_events/sys_events_manifest.json"));
    const jsSsManifest = readJson(path.join(COMPARE_DIR, "js_ss_primitives/js_ss_manifest.json"));
    const msManifest = readJson(path.join(COMPARE_DIR, "multi_script/multi_script_manifest.json"));

    const layout = Array.isArray(existing.layout) ? existing.layout : [];
    const famous = Array.isArray(existing.famous) ? existing.famous : [];
    const liquid = Array.isArray(existing.liquid) ? existing.liquid : [];

    // Update lq06 from gui_liquid's fixed demo_kitchen_sink_fluid_dark (76.01% <=12)
    const kitchenCase = guiManifest.cases.find(c => c.id === "demo_kitchen_sink_fluid_dark");
    if (!kitchenCase) throw new Error("demo_kitchen_sink_fluid_dark missing in gui_liquid_manifest.json");
    const lq06Idx = liquid.findIndex(x => x.id === "lq06");
    const lq06Updated = {
      id: "lq06",
      title: "GUI Kitchen Sink .ui.sdn (fluid_dark)",
      tags: ["UI.SDN", "Fluid Dark", "GUI Parity"],
      w: kitchenCase.w,
      h: kitchenCase.h,
      html: readTextSafe(kitchenCase.html_path, lq06Idx >= 0 ? liquid[lq06Idx].html : ""),
      chrome_src: normalizeRel(kitchenCase.chrome_png),
      simple_src: normalizeRel(kitchenCase.simple_png),
      diff_src: normalizeRel(kitchenCase.diff_png),
      metrics: {
        exact_pct: kitchenCase.metrics.exact_pct,
        near12_pct: kitchenCase.metrics.near12_pct,
        near32_pct: kitchenCase.metrics.near32_pct,
        mean_abs_diff: kitchenCase.metrics.mean_abs_diff,
      },
      sizes_kb: {
        chrome: sizeKb(kitchenCase.chrome_png),
        simple: sizeKb(kitchenCase.simple_png),
        diff: sizeKb(kitchenCase.diff_png),
      },
    };
    if (lq06Idx >= 0) liquid[lq06Idx] = lq06Updated;
    else liquid.push(lq06Updated);

    // Suite 4: .ui.sdn GUI Liquid (all 5 cases)
    const gui_liquid = guiManifest.cases.map((c, idx) => {
      const sdnName = path.basename(c.sdn || c.id);
      return {
        id: `gl0${idx + 1}`,
        title: `${sdnName} (${c.theme})`,
        tags: [".ui.sdn", c.theme, "Pure-Simple GUI"],
        w: c.w,
        h: c.h,
        html: readTextSafe(c.html_path, `<!-- ${c.sdn} (${c.theme}) -->`),
        chrome_src: normalizeRel(c.chrome_png),
        simple_src: normalizeRel(c.simple_png),
        diff_src: normalizeRel(c.diff_png),
        metrics: {
          exact_pct: c.metrics.exact_pct,
          near12_pct: c.metrics.near12_pct,
          near32_pct: c.metrics.near32_pct,
          mean_abs_diff: c.metrics.mean_abs_diff,
        },
        sizes_kb: {
          chrome: sizeKb(c.chrome_png),
          simple: sizeKb(c.simple_png),
          diff: sizeKb(c.diff_png),
        },
      };
    });

    // Suite 5: UI/DOM Events (before + after for all 4 scenarios)
    const events = [];
    evtManifest.scenarios.forEach((s, idx) => {
      const phases = [
        { phase: "before", label: "Before Event", chromeKey: "chrome_before_png", simpleKey: "simple_before_png", metricKey: "parity_before_vs_chrome" },
        { phase: "after", label: "After Event", chromeKey: "chrome_after_png", simpleKey: "simple_after_png", metricKey: "parity_after_vs_chrome" },
      ];
      phases.forEach((p, pIdx) => {
        const chromeAbs = path.join(COMPARE_DIR, "sys_events", s[p.chromeKey]);
        const simpleAbs = path.join(COMPARE_DIR, "sys_events", s[p.simpleKey]);
        const diffAbs = path.join(COMPARE_DIR, "sys_events/diff", `${s.scenario}_${p.phase}.png`);
        const htmlAbs = path.join(COMPARE_DIR, "sys_events", `${s.scenario}_${p.phase}.html`);
        const pm = s[p.metricKey];
        events.push({
          id: `ev0${idx * 2 + pIdx + 1}`,
          title: `${s.scenario.toUpperCase()} — ${p.label}`,
          tags: ["System Events", s.scenario, p.phase],
          w: s.width,
          h: s.height,
          html: readTextSafe(htmlAbs, `<!-- ${s.scenario} ${p.phase} -->`),
          chrome_src: normalizeRel(chromeAbs),
          simple_src: normalizeRel(simpleAbs),
          diff_src: normalizeRel(diffAbs),
          metrics: {
            exact_pct: pm.exact_pct,
            near12_pct: pm.near12_pct,
            near32_pct: pm.near32_pct,
            mean_abs_diff: pm.mean_abs_diff,
          },
          sizes_kb: {
            chrome: sizeKb(chromeAbs),
            simple: sizeKb(simpleAbs),
            diff: sizeKb(diffAbs),
          },
        });
      });
    });

    // Suite 6: JS & SimpleScript (primitives + interactive events + multi-script)
    const js_ss = [];
    const jsSsCases = [
      { id: "js01", key: "01_primitives", variant: "js", label: "Primitives Baseline (Simple JS)", htmlFile: "pages_js/01_primitives.html" },
      { id: "ss01", key: "01_primitives", variant: "ss", label: "Primitives Baseline (SimpleScript)", htmlFile: "pages_ss/01_primitives.html" },
      { id: "js02", key: "02_events_before", variant: "js", label: "Events Before (Simple JS)", htmlFile: "pages_js/02_interactive_events.html" },
      { id: "ss02", key: "02_events_before", variant: "ss", label: "Events Before (SimpleScript)", htmlFile: "pages_ss/02_interactive_events.html" },
      { id: "js03", key: "02_events_after", variant: "js", label: "Events After (Simple JS)", htmlFile: "pages_js/02_interactive_events.html" },
      { id: "ss03", key: "02_events_after", variant: "ss", label: "Events After (SimpleScript)", htmlFile: "pages_ss/02_interactive_events.html" },
    ];
    for (const c of jsSsCases) {
      const chromeAbs = path.join(COMPARE_DIR, "js_ss_primitives/chrome", `${c.key}.png`);
      const simpleDir = c.variant === "js" ? "simple_js" : "simple_ss";
      const simpleAbs = path.join(COMPARE_DIR, "js_ss_primitives", simpleDir, `${c.key}.png`);
      const diffAbs = path.join(COMPARE_DIR, "js_ss_primitives/diff", `${c.variant}_${c.key}.png`);
      generateDiffPng(chromeAbs, simpleAbs, diffAbs);
      const cmp = jsSsManifest.pixel_comparisons[c.key][c.variant === "js" ? "chrome_vs_simple_js" : "chrome_vs_simple_ss"];
      js_ss.push({
        id: c.id,
        title: c.label,
        tags: [c.variant === "js" ? "Simple JS" : "SimpleScript", c.key],
        w: cmp.width,
        h: cmp.height,
        html: readTextSafe(path.join(COMPARE_DIR, "js_ss_primitives", c.htmlFile)),
        chrome_src: normalizeRel(chromeAbs),
        simple_src: normalizeRel(simpleAbs),
        diff_src: normalizeRel(diffAbs),
        metrics: {
          exact_pct: cmp.exact_pct,
          near12_pct: cmp.le12_pct,
          near32_pct: cmp.le32_pct,
          mean_abs_diff: Number(cmp.mad.toFixed(2)),
        },
        sizes_kb: {
          chrome: sizeKb(chromeAbs),
          simple: sizeKb(simpleAbs),
          diff: sizeKb(diffAbs),
        },
      });
    }

    for (const ms of msManifest) {
      const chromeAbs = path.join(COMPARE_DIR, "multi_script", ms.chrome_png);
      const simpleAbs = path.join(COMPARE_DIR, "multi_script", ms.simple_js_png);
      const diffAbs = path.join(COMPARE_DIR, "multi_script", ms.diff_js_png);
      js_ss.push({
        id: ms.id,
        title: `${ms.title} (Multi-Script Parity)`,
        tags: ms.tags || ["JS", "SimpleScript", "AgentScript"],
        w: ms.w,
        h: ms.h,
        html: ms.html || "",
        chrome_src: normalizeRel(chromeAbs),
        simple_src: normalizeRel(simpleAbs),
        diff_src: normalizeRel(diffAbs),
        metrics: ms.metrics.simple_js,
        sizes_kb: {
          chrome: sizeKb(chromeAbs),
          simple: sizeKb(simpleAbs),
          diff: sizeKb(diffAbs),
        },
      });
    }

    const bundle = { layout, famous, liquid, gui_liquid, events, js_ss };

    // Validate every single asset on disk
    let totalCount = 0;
    for (const [suiteKey, items] of Object.entries(bundle)) {
      if (!Array.isArray(items) || items.length === 0) {
        throw new Error(`Suite ${suiteKey} is empty`);
      }
      for (const item of items) {
        for (const k of ["chrome_src", "simple_src", "diff_src"]) {
          const rel = item[k];
          const abs = path.join(COMPARE_DIR, rel);
          if (!fs.existsSync(abs)) throw new Error(`Missing file ${abs} for ${suiteKey}:${item.id}`);
          const st = fs.statSync(abs);
          if (st.size <= 0) throw new Error(`Empty file ${abs} for ${suiteKey}:${item.id}`);
          const ni = nativeImage.createFromPath(abs);
          if (ni.isEmpty()) throw new Error(`Invalid PNG ${abs} for ${suiteKey}:${item.id}`);
        }
        totalCount += 1;
      }
    }

    fs.writeFileSync(path.join(COMPARE_DIR, "all_suites_manifest.json"), JSON.stringify(bundle, null, 2) + "\n", "utf8");
    fs.writeFileSync(path.join(COMPARE_DIR, "all_suites_manifest.js"), "window.COMPARE_SUITES = " + JSON.stringify(bundle, null, 2) + ";\n", "utf8");
    console.log(`[build-suites] OK total=${totalCount} suites=${Object.keys(bundle).map(k => `${k}:${bundle[k].length}`).join(",")} lq06_near12=${lq06Updated.metrics.near12_pct}`);
    app.exit(0);
  } catch (err) {
    console.error("[build-suites] ERROR:", err);
    app.exit(1);
  }
});
