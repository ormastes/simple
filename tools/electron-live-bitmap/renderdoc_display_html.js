#!/usr/bin/env node
"use strict";

const { app, BrowserWindow } = require("electron");
const fs = require("fs");
const path = require("path");

const htmlPath = process.env.ELECTRON_CAPTURE_HTML || "";
const width = Number(process.env.ELECTRON_CAPTURE_WIDTH || 1280);
const height = Number(process.env.ELECTRON_CAPTURE_HEIGHT || 720);
const outputPath = process.env.ELECTRON_CAPTURE_OUTPUT || "";
const stageLogPath = process.env.ELECTRON_CAPTURE_STAGE_LOG || "";
const settleMs = Number(process.env.ELECTRON_CAPTURE_SETTLE_MS || 1000);
const holdMs = Number(process.env.ELECTRON_RENDERDOC_HOLD_MS || 12000);
const loadTimeoutMs = Number(process.env.ELECTRON_CAPTURE_LOAD_TIMEOUT_MS || 5000);
const repaintIntervalMs = Number(process.env.ELECTRON_RENDERDOC_REPAINT_INTERVAL_MS || 120);
const doneFilePath = process.env.ELECTRON_RENDERDOC_DONE_FILE || "";
const forceDataUrl = /^(1|true|yes)$/i.test(process.env.ELECTRON_CAPTURE_FORCE_DATA_URL || "");
const showWindow = !/^(0|false|no)$/i.test(process.env.ELECTRON_CAPTURE_SHOW_WINDOW || "1");

app.commandLine.appendSwitch("force-device-scale-factor", "1");
app.commandLine.appendSwitch("force-color-profile", "srgb");
// RenderDoc can only hook a capturable Vulkan ICD (lavapipe on hosts whose GPU
// driver rejects the layer). Chromium blocklists llvmpipe and then composites
// in software, so the GPU process submits no Vulkan work and every frame
// capture is empty. This capture-only script opts out of the blocklist; the
// ARGB probe (capture_html_argb.js) keeps Chromium's default.
app.commandLine.appendSwitch("ignore-gpu-blocklist");

function stage(name) {
  if (!stageLogPath) return;
  fs.mkdirSync(path.dirname(stageLogPath), { recursive: true });
  fs.appendFileSync(stageLogPath, `electron_renderdoc_display_stage=${name}\n`);
}

function withTimeout(promise, ms, label) {
  let timer = null;
  const timeout = new Promise((_, reject) => {
    timer = setTimeout(() => reject(new Error(label + "-timeout")), ms);
  });
  return Promise.race([promise, timeout]).finally(() => {
    if (timer) clearTimeout(timer);
  });
}

function bitmapToLogicalArgb(image) {
  const size = image.getSize();
  const native = image.toBitmap({ scaleFactor: 1 });
  const nw = size.width;
  const nh = size.height;
  if (nw === width && nh === height) {
    const pixels = new Uint32Array(width * height);
    for (let i = 0; i < width * height; i++) {
      const off = i * 4;
      const b = native[off];
      const g = native[off + 1];
      const r = native[off + 2];
      const a = native[off + 3];
      pixels[i] = ((a << 24) | (r << 16) | (g << 8) | b) >>> 0;
    }
    return { pixels, nativeWidth: nw, nativeHeight: nh, downsampled: false };
  }
  const sx = Math.max(1, Math.round(nw / width));
  const sy = Math.max(1, Math.round(nh / height));
  const pixels = new Uint32Array(width * height);
  for (let ly = 0; ly < height; ly++) {
    for (let lx = 0; lx < width; lx++) {
      let rSum = 0, gSum = 0, bSum = 0, aSum = 0, n = 0;
      for (let dy = 0; dy < sy; dy++) {
        for (let dx = 0; dx < sx; dx++) {
          const nx = lx * sx + dx;
          const ny = ly * sy + dy;
          if (nx < nw && ny < nh) {
            const off = (ny * nw + nx) * 4;
            bSum += native[off];
            gSum += native[off + 1];
            rSum += native[off + 2];
            aSum += native[off + 3];
            n++;
          }
        }
      }
      const denom = n > 0 ? n : 1;
      const r = Math.round(rSum / denom);
      const g = Math.round(gSum / denom);
      const b = Math.round(bSum / denom);
      const a = Math.round(aSum / denom);
      pixels[ly * width + lx] = ((a << 24) | (r << 16) | (g << 8) | b) >>> 0;
    }
  }
  return { pixels, nativeWidth: nw, nativeHeight: nh, downsampled: true };
}

async function writeArgbCapture(win) {
  if (!outputPath) return;
  stage("before-capture-page");
  const image = await win.capturePage({ x: 0, y: 0, width, height });
  stage("after-capture-page");
  const result = bitmapToLogicalArgb(image);
  const payload = {
    width,
    height,
    format: "argb-u32",
    producer: "electron-chromium-capture",
    nativeWidth: result.nativeWidth,
    nativeHeight: result.nativeHeight,
    downsampled: result.downsampled,
    pixels: Array.from(result.pixels, v => v >>> 0),
  };
  fs.mkdirSync(path.dirname(outputPath), { recursive: true });
  fs.writeFileSync(outputPath, JSON.stringify(payload));
  stage("after-write-argb");
}

async function startFramePulse(win) {
  if (repaintIntervalMs <= 0) return null;
  await win.webContents.executeJavaScript(`
    (() => {
      if (window.__simpleRenderDocRepaintPulse) return;
      let tick = 0;
      const el = document.createElement("div");
      el.setAttribute("data-rdoc-display-pulse", "1");
      el.style.cssText = "position:fixed;right:0;bottom:0;width:1px;height:1px;opacity:0.01;pointer-events:none;z-index:2147483647;";
      (document.body || document.documentElement).appendChild(el);
      window.__simpleRenderDocRepaintPulse = setInterval(() => {
        tick = (tick + 1) & 1;
        el.style.backgroundColor = tick ? "rgb(35, 99, 235)" : "rgb(36, 99, 235)";
      }, ${Math.max(30, repaintIntervalMs)});
    })();
  `).catch(() => {});
  return setInterval(() => {
    if (!win.isDestroyed()) {
      win.webContents.invalidate();
    }
  }, Math.max(40, repaintIntervalMs));
}

async function holdForCapture(maxHoldMs) {
  const deadline = Date.now() + Math.max(0, maxHoldMs);
  while (Date.now() < deadline) {
    if (doneFilePath && fs.existsSync(doneFilePath)) {
      stage("capture-done-signaled");
      await new Promise(resolve => setTimeout(resolve, 300));
      return;
    }
    const remaining = deadline - Date.now();
    await new Promise(resolve => setTimeout(resolve, Math.min(150, Math.max(10, remaining))));
  }
}

async function main() {
  stage("main-start");
  if (!htmlPath) throw new Error("ELECTRON_CAPTURE_HTML is required");
  const absHtml = path.resolve(htmlPath);
  stage("before-app-ready");
  await app.whenReady();
  stage("after-app-ready");
  const win = new BrowserWindow({
    show: showWindow,
    useContentSize: true,
    width,
    height,
    backgroundColor: "#ffffff",
    webPreferences: {
      backgroundThrottling: false,
      nodeIntegration: false,
      contextIsolation: true,
    },
  });
  win.setContentSize(width, height);
  if (forceDataUrl) {
    stage("before-load-data-url");
    const html = fs.readFileSync(absHtml, "utf8");
    await withTimeout(
      win.loadURL("data:text/html;charset=utf-8," + encodeURIComponent(html)),
      loadTimeoutMs,
      "load-data-url"
    ).catch(err => {
      stage("load-data-url-failed");
      console.error(err && err.message ? err.message : err);
    });
    stage("after-load-data-url");
  } else {
    stage("before-load-file");
    await withTimeout(win.loadFile(absHtml), loadTimeoutMs, "load-file").catch(err => {
      stage("load-file-failed");
      console.error(err && err.message ? err.message : err);
    });
    stage("after-load-file");
  }
  if (settleMs > 0) {
    stage("before-settle");
    await new Promise(resolve => setTimeout(resolve, settleMs));
    stage("after-settle");
  }
  await writeArgbCapture(win).catch(err => {
    stage("write-argb-failed");
    console.error(err && err.message ? err.message : err);
  });
  const pulseTimer = await startFramePulse(win);
  stage("before-hold");
  try {
    await holdForCapture(holdMs);
  } finally {
    if (pulseTimer) clearInterval(pulseTimer);
  }
  stage("after-hold");
  app.quit();
}

main().catch(err => {
  stage("error");
  console.error(err && err.stack ? err.stack : err);
  process.exit(1);
});
