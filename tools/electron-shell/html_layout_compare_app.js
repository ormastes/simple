// Electron runner for Chrome (Blink/Skia) vs Pure-Simple Web — 6-Suite Visual Parity Studio.
//
// Modes:
//   1. Offscreen Chrome sRGB batch capture:
//      electron tools/electron-shell/html_layout_compare_app.js --capture-chrome <out_dir> [--pages <pages_dir>]
//      ... --capture-chrome <out_dir> --suites events,animation [--device-scale K]
//        (ev01 click + scroll and anim01 Web Animations pause+seek goldens)
//   2. Interactive 1500x940 6-Suite Parity Studio UI:
//      electron tools/electron-shell/html_layout_compare_app.js [--captures <dir> | --dir <dir>]
//   3. Offscreen verification smoke check:
//      electron tools/electron-shell/html_layout_compare_app.js --smoke [--captures <dir> | --dir <dir>]

const fs = require("fs");
const os = require("os");
const path = require("path");
const { app, BrowserWindow } = require("electron");

app.commandLine.appendSwitch("force-color-profile", "srgb");

function hasFlag(flag) {
  return process.argv.includes(flag);
}

function argValue(flag, fallback) {
  const idx = process.argv.indexOf(flag);
  if (idx >= 0 && idx + 1 < process.argv.length) {
    return process.argv[idx + 1];
  }
  return fallback;
}

function resolveBundleDir() {
  const explicit = argValue("--captures", argValue("--dir", process.env.SIMPLE_COMPARE_DIR || ""));
  if (explicit) {
    return path.resolve(explicit);
  }
  const repoBuildDir = path.resolve(__dirname, "../../build/html_layout_compare");
  if (
    fs.existsSync(path.join(repoBuildDir, "all_suites_manifest.js")) ||
    fs.existsSync(path.join(repoBuildDir, "compare_manifest.js"))
  ) {
    return repoBuildDir;
  }
  const brainRoot = path.join(os.homedir(), ".gemini/antigravity-cli/brain");
  if (fs.existsSync(brainRoot)) {
    try {
      for (const entry of fs.readdirSync(brainRoot)) {
        const candidate = path.join(brainRoot, entry, "scratch/html_layout_compare");
        if (fs.existsSync(path.join(candidate, "all_suites_manifest.js"))) {
          return candidate;
        }
      }
    } catch (_err) {
      // Ignore unreadable brain directories.
    }
  }
  return repoBuildDir;
}

const CAPTURE_DIR = argValue("--capture-chrome", "");
const PAGES_DIR = path.resolve(argValue(
  "--pages",
  path.resolve(__dirname, "../../examples/browser/html_layout_compare/pages")
));
const BUNDLE_DIR = resolveBundleDir();
const IS_SMOKE = hasFlag("--smoke") || hasFlag("--headless");
// --suites events,animation captures the event/animation goldens instead of the
// static pages; --device-scale K renders them at K device px per CSS px.
const CAPTURE_SUITES = argValue("--suites", "")
  .split(",")
  .map((x) => x.trim())
  .filter((x) => x !== "");
const DEVICE_SCALE = Number.parseInt(argValue("--device-scale", "1"), 10);
if (!(DEVICE_SCALE >= 1)) {
  console.error("[chrome-suites] --device-scale must be an integer >= 1");
  process.exit(2);
}
if (CAPTURE_DIR && CAPTURE_SUITES.length > 0) {
  app.commandLine.appendSwitch("force-device-scale-factor", String(DEVICE_SCALE));
  // Simple Web paints no viewport scrollbars; same switch as
  // scripts/check/check-chrome-catalog-pixel-diff.shs uses on its Chrome side.
  app.commandLine.appendSwitch("hide-scrollbars");
}

if ((CAPTURE_DIR || IS_SMOKE) && app.dock) {
  app.dock.hide();
}

async function runChromeBatchCapture() {
  const outDir = path.resolve(CAPTURE_DIR, "chrome");
  fs.mkdirSync(outDir, { recursive: true });
  const win = new BrowserWindow({
    width: 520,
    height: 340,
    useContentSize: true,
    show: false,
    frame: false,
    backgroundColor: "#0f172a",
    webPreferences: {
      nodeIntegration: false,
      contextIsolation: true,
    },
  });

  const pages = fs
    .readdirSync(PAGES_DIR)
    .filter((f) => /^(v|fw|lq).*\.html$/i.test(f))
    .sort();
  for (const file of pages) {
    const htmlPath = path.join(PAGES_DIR, file);
    const outPath = path.join(outDir, file.replace(/\.html$/, ".png"));
    const isWide = /^(fw|lq|v13)/i.test(file);
    const w = isWide ? 640 : 520;
    const h = isWide ? 420 : 340;
    win.setContentSize(w, h);
    const t0 = Date.now();
    await win.loadFile(htmlPath);
    await win.webContents.executeJavaScript(`
      Promise.all(Array.from(document.images).map(img =>
        img.complete ? Promise.resolve() : new Promise(r => { img.onload = r; img.onerror = r; })
      ))
    `);
    await new Promise((r) => setTimeout(r, 90));
    const img = await win.webContents.capturePage();
    const sz = img.getSize();
    fs.writeFileSync(outPath, img.toPNG());
    console.log(`[chrome-batch] ${file} -> ${sz.width}x${sz.height} (${Date.now() - t0}ms)`);
  }
  win.destroy();
  app.quit();
}

// Event + animation goldens for the compare app's `events` / `animation`
// suites (src/app/html_layout_compare/main.spl). Names and times must match
// the app: ev01_{before,after,scroll120}.png and anim01_t<ms>.png.
const ANIM_TIMES_MS = [0, 150, 300, 500];

async function captureFrame(win, outPath, expectW, expectH) {
  const img = await win.webContents.capturePage();
  const sz = img.getSize();
  if (sz.width !== expectW || sz.height !== expectH) {
    throw new Error(`${path.basename(outPath)} captured ${sz.width}x${sz.height}, want ${expectW}x${expectH}`);
  }
  const png = img.toPNG();
  fs.writeFileSync(outPath, png);
  return { name: path.basename(outPath), width: sz.width, height: sz.height, bytes: png.length, bitmap: img.toBitmap() };
}

// Two compositor frames. rAF is not throttled because the window sets
// backgroundThrottling:false, and a timer races it so a stalled rAF can't hang.
function settleJs() {
  return `new Promise(r => { let done = false; const fin = () => { if (!done) { done = true; r(true); } };
    requestAnimationFrame(() => requestAnimationFrame(fin)); setTimeout(fin, 500); })`;
}

async function runChromeSuiteCapture(suites, scale) {
  const outDir = path.resolve(CAPTURE_DIR, "chrome");
  fs.mkdirSync(outDir, { recursive: true });
  const cssW = 520;
  const cssH = 340;
  const devW = cssW * scale;
  const devH = cssH * scale;
  const win = new BrowserWindow({
    width: cssW,
    height: cssH,
    useContentSize: true,
    show: false,
    frame: false,
    backgroundColor: "#0f172a",
    webPreferences: { nodeIntegration: false, contextIsolation: true, backgroundThrottling: false },
  });
  win.setContentSize(cssW, cssH);
  const manifest = {
    electron: process.versions.electron,
    chrome: process.versions.chrome,
    device_scale: scale,
    css_width: cssW,
    css_height: cssH,
    files: [],
    checks: {},
  };
  const frames = {};
  const keep = (f) => {
    frames[f.name] = f.bitmap;
    manifest.files.push({ name: f.name, width: f.width, height: f.height, bytes: f.bytes });
  };
  const differs = (a, b) => !frames[a].equals(frames[b]);

  if (suites.includes("events")) {
    await win.loadFile(path.join(PAGES_DIR, "ev01_click_mutation.html"));
    await win.webContents.executeJavaScript(settleJs());
    keep(await captureFrame(win, path.join(outDir, "ev01_before.png"), devW, devH));
    // Scroll is captured from the pre-click document, like the app's scroll lane.
    const scrolled = await win.webContents.executeJavaScript("window.scrollTo(0, 120); window.scrollY");
    await win.webContents.executeJavaScript(settleJs());
    keep(await captureFrame(win, path.join(outDir, "ev01_scroll120.png"), devW, devH));
    await win.webContents.executeJavaScript("window.scrollTo(0, 0)");
    await win.webContents.executeJavaScript(settleJs());
    // A real input event at the button's centre, not element.click().
    const rect = await win.webContents.executeJavaScript(
      "(() => { const r = document.getElementById('toggle-btn').getBoundingClientRect(); return { x: Math.round(r.left + r.width / 2), y: Math.round(r.top + r.height / 2) }; })()"
    );
    win.webContents.sendInputEvent({ type: "mouseMove", x: rect.x, y: rect.y });
    win.webContents.sendInputEvent({ type: "mouseDown", x: rect.x, y: rect.y, button: "left", clickCount: 1 });
    win.webContents.sendInputEvent({ type: "mouseUp", x: rect.x, y: rect.y, button: "left", clickCount: 1 });
    await win.webContents.executeJavaScript(settleJs());
    const banner = await win.webContents.executeJavaScript("document.getElementById('status-banner').textContent");
    // Move the pointer off the button so its :hover state is not captured.
    win.webContents.sendInputEvent({ type: "mouseMove", x: cssW - 2, y: cssH - 2 });
    await win.webContents.executeJavaScript(settleJs());
    keep(await captureFrame(win, path.join(outDir, "ev01_after.png"), devW, devH));
    manifest.checks.ev01_scroll_y = scrolled;
    manifest.checks.ev01_click_point = rect;
    manifest.checks.ev01_banner_after = banner;
    if (scrolled !== 120) throw new Error(`ev01 scrollY ${scrolled}, want 120`);
    if (banner !== "GPU OFFLOAD ACTIVE") throw new Error(`ev01 click did not run the handler: banner '${banner}'`);
    if (!differs("ev01_before.png", "ev01_after.png")) throw new Error("ev01 after-click frame equals before frame");
    if (!differs("ev01_before.png", "ev01_scroll120.png")) throw new Error("ev01 scrolled frame equals unscrolled frame");
  }

  if (suites.includes("animation")) {
    await win.loadFile(path.join(PAGES_DIR, "anim01_keyframes.html"));
    const seeks = [];
    for (const t of ANIM_TIMES_MS) {
      // Pause every animation and seek it: the frame depends on t, not on the wall clock.
      const state = await win.webContents.executeJavaScript(`(() => {
        const anims = document.getAnimations();
        for (const a of anims) { a.pause(); a.currentTime = ${t}; }
        return anims.map(a => ({ name: a.animationName, state: a.playState, t: a.currentTime }));
      })()`);
      await win.webContents.executeJavaScript(settleJs());
      if (state.length !== 3 || !state.every((s) => s.state === "paused" && s.t === t)) {
        throw new Error(`anim01 t=${t}: animations not paused at t: ${JSON.stringify(state)}`);
      }
      seeks.push({ t, animations: state });
      keep(await captureFrame(win, path.join(outDir, `anim01_t${t}.png`), devW, devH));
    }
    manifest.checks.anim01_seeks = seeks;
    for (const t of ANIM_TIMES_MS.slice(1)) {
      if (!differs("anim01_t0.png", `anim01_t${t}.png`)) throw new Error(`anim01 t=${t} frame equals t=0 frame`);
    }
  }

  fs.writeFileSync(path.join(outDir, "ev_anim_capture.json"), JSON.stringify(manifest, null, 2) + "\n");
  for (const f of manifest.files) {
    console.log(`[chrome-suites] ${f.name} -> ${f.width}x${f.height} (scale ${scale})`);
  }
  console.log(`[chrome-suites] electron ${manifest.electron} chrome ${manifest.chrome}: ${manifest.files.length} frame(s)`);
  win.destroy();
}

function launchCompareViewer() {
  const win = new BrowserWindow({
    width: 1500,
    height: 940,
    title: "Chrome vs Pure-Simple Web — 6-Suite Visual Parity Studio",
    titleBarStyle: "default",
    backgroundColor: "#080d17",
    show: !IS_SMOKE,
    webPreferences: {
      contextIsolation: true,
      nodeIntegration: false,
      backgroundThrottling: false,
    },
  });
  win.loadFile(path.join(__dirname, "html_layout_compare_viewer.html"), {
    query: { bundle: BUNDLE_DIR },
  });

  win.webContents.once("did-finish-load", async () => {
    if (!IS_SMOKE) {
      console.log(`[html-compare-app] ready (bundle=${BUNDLE_DIR})`);
      return;
    }
    try {
      const result = await win.webContents.executeJavaScript(`(async () => {
        if (window.__compareReadyPromise) await window.__compareReadyPromise;
        const suites = window.__compareTest.getSuites();
        const suiteKeys = ["layout", "famous", "liquid", "gui_liquid", "events", "js_ss"];
        const counts = {};
        let totalCount = 0;
        for (const k of suiteKeys) {
          counts[k] = (suites[k] || []).length;
          totalCount += counts[k];
        }
        const isFullSixSuite = suiteKeys.every((k) => counts[k] > 0);
        if (totalCount <= 0) {
          throw new Error("No comparison items loaded from bundle");
        }
        if (isFullSixSuite) {
          const lq06 = (suites.liquid || []).find((x) => x.id === "lq06");
          if (!lq06 || lq06.metrics.near12_pct !== 76.01) {
            throw new Error("Unexpected lq06 near12_pct: " + (lq06 && lq06.metrics.near12_pct));
          }
        }

        window.__compareTest.setSuite("all");
        window.__compareTest.setMode("matrix");
        const imgs = Array.from(document.querySelectorAll("#stage img"));
        await Promise.all(imgs.map((img) => img.complete ? Promise.resolve() : new Promise((res) => {
          img.addEventListener("load", res, { once: true });
          img.addEventListener("error", res, { once: true });
        })));
        const brokenImages = imgs
          .filter((img) => !img.complete || img.naturalWidth <= 0)
          .map((img) => img.getAttribute("src"));

        // Verify Side-by-Side defaults to Fit 3-Up and stays on one horizontal row
        window.__compareTest.setSuite(isFullSixSuite ? "gui_liquid" : "layout");
        window.__compareTest.setMode("sbs");
        await new Promise((r) => setTimeout(r, 80));
        const sbsState = window.__compareTest.getState();
        const boxes = Array.from(document.querySelectorAll(".sbs-box"));
        const tops = boxes.map((b) => Math.round(b.getBoundingClientRect().top));
        const threeUpHorizontal = boxes.length === 3 && Math.max(...tops) - Math.min(...tops) <= 2;

        // Verify Interactive Wipe pointer drag updates wipePct & #wipe-val
        window.__compareTest.setMode("wipe");
        await new Promise((r) => setTimeout(r, 80));
        const wrap = document.getElementById("wipe-wrap");
        const rect = wrap.getBoundingClientRect();
        const tx = rect.left + rect.width * 0.72;
        const ty = rect.top + rect.height * 0.5;
        wrap.dispatchEvent(new PointerEvent("pointerdown", { clientX: tx, clientY: ty, bubbles: true, pointerId: 1 }));
        wrap.dispatchEvent(new PointerEvent("pointermove", { clientX: tx, clientY: ty, bubbles: true, pointerId: 1 }));
        wrap.dispatchEvent(new PointerEvent("pointerup", { clientX: tx, clientY: ty, bubbles: true, pointerId: 1 }));
        const wipeText = document.getElementById("wipe-val").textContent;
        const wipePctAfter = window.__compareTest.getState().wipePct;

        return {
          counts,
          count: totalCount,
          isFullSixSuite,
          totalImages: imgs.length,
          brokenImages,
          sbsZoomMode: sbsState.sbsZoomMode,
          threeUpHorizontal,
          tops,
          wipePctAfter,
          wipeText,
        };
      })()`, true);

      if (result.brokenImages.length > 0 || !result.threeUpHorizontal || result.wipePctAfter === 50) {
        console.error("[html-compare-app] smoke FAIL", JSON.stringify(result));
        win.destroy();
        app.exit(1);
        return;
      }
      console.log("[html-compare-app] smoke PASS", JSON.stringify(result));
      win.destroy();
      app.exit(0);
    } catch (err) {
      console.error("[html-compare-app] smoke FAIL", err);
      win.destroy();
      app.exit(1);
    }
  });

  if (!IS_SMOKE) {
    const manifestPath = path.join(BUNDLE_DIR, "all_suites_manifest.js");
    if (fs.existsSync(manifestPath)) {
      fs.watchFile(manifestPath, { interval: 1500 }, () => {
        if (!win.isDestroyed()) {
          win.webContents.reloadIgnoringCache();
        }
      });
    }
  }
}

app.whenReady().then(async () => {
  if (CAPTURE_DIR && CAPTURE_SUITES.length > 0) {
    try {
      await runChromeSuiteCapture(CAPTURE_SUITES, DEVICE_SCALE);
      app.quit();
    } catch (err) {
      console.error("[chrome-suites] FAIL", err && err.message ? err.message : err);
      app.exit(1);
    }
  } else if (CAPTURE_DIR) {
    await runChromeBatchCapture();
  } else {
    launchCompareViewer();
  }
});

app.on("window-all-closed", () => {
  app.quit();
});
