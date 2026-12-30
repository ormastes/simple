"use strict";
// Electron main: run capture jobs from a JSON file (first *.json argument); optional second *.json receives results.
// job: { html, out, width, height, clip {x,y,width,height}, full, reload, wait, pre (js before capture), post (js after, result returned), name }
// Scale comes from SHOT_SCALE (1 or 2). Offscreen rendering: a hidden window gets no animation frames.
const { app, BrowserWindow } = require("electron");
const fs = require("fs");
const path = require("path");
app.commandLine.appendSwitch("force-color-profile", "srgb");
app.commandLine.appendSwitch("disable-renderer-backgrounding");
app.commandLine.appendSwitch("disable-background-timer-throttling");
app.commandLine.appendSwitch("disable-features", "CalculateNativeWinOcclusion");
const SCALE = Number(process.env.SHOT_SCALE || 1);
const jsonArgs = process.argv.filter(a => /\.json$/.test(a));
const jobs = JSON.parse(fs.readFileSync(jsonArgs[0], "utf8"));
const sleep = ms => new Promise(r => setTimeout(r, ms));
async function main() {
  await app.whenReady();
  const win = new BrowserWindow({ width: 1440, height: 900, useContentSize: true, enableLargerThanScreen: true, frame: false, show: false, webPreferences: { offscreen: true, backgroundThrottling: false } });
  win.webContents.debugger.attach("1.3");
  const cdp = (m, p) => win.webContents.debugger.sendCommand(m, p || {});
  const js = code => win.webContents.executeJavaScript(code);
  const results = [];
  let loaded = null;
  for (const job of jobs) {
    const w = job.width || 1440, h = job.height || 900;
    const [cw, ch] = win.getContentSize();
    if (cw !== w || ch !== h) { win.setContentSize(w, h); await sleep(150); }
    if (loaded !== job.html || job.reload) {
      await win.loadFile(job.html);
      loaded = job.html;
      await js("document.fonts.ready.then(() => true)");
      // A page at rest is taken at 1000 ms: the longest theme animation is 420 ms.
      await sleep(job.wait === undefined ? 1000 : job.wait);
    }
    let ret = null;
    if (job.pre) ret = await js(`(async () => { ${job.pre} })()`);
    await js("new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => r(true))))");
    if (job.out) {
      // Height of the real content, so a page is not captured with an empty lower half.
      const size = await js("(() => { let b = 0; for (const el of document.querySelectorAll('#app *')) { const r = el.getBoundingClientRect(); if (r.width && r.height && !el.matches('.layout-vbox, .layout-hbox')) b = Math.max(b, r.bottom + scrollY); } return { w: document.documentElement.scrollWidth, h: document.documentElement.scrollHeight, fit: Math.ceil(b) + 20 }; })()");
      const clip = job.clip || (job.full ? { x: 0, y: 0, width: Math.max(w, size.w), height: size.fit > 40 ? size.fit : Math.max(h, size.h) } : { x: 0, y: 0, width: w, height: h });
      const { data } = await cdp("Page.captureScreenshot", { format: "png", clip: { ...clip, scale: SCALE }, captureBeyondViewport: true });
      fs.mkdirSync(path.dirname(job.out), { recursive: true });
      fs.writeFileSync(job.out, Buffer.from(data, "base64"));
      console.log("shot " + job.out);
    }
    if (job.post) ret = await js(`(async () => { ${job.post} })()`);
    results.push({ out: job.out || null, name: job.name || null, ret });
  }
  if (jsonArgs[1]) fs.writeFileSync(jsonArgs[1], JSON.stringify(results, null, 1));
  app.quit();
}
app.on("window-all-closed", () => {});
main().catch(e => { console.error(e); app.exit(1); });
