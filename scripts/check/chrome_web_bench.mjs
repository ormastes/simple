// Chrome side of scripts/check/check-web-4k-perf-parity.shs (perf leg).
//
// Usage: node scripts/check/chrome_web_bench.mjs <gpu|nogpu> <page.html> <N> <W> <H>
// Env:   CHROME_BIN (required), PROFILE_ROOT (dir for the throwaway profile),
//        DEVICE_SCALE=K (integer >= 1, default 1; W x H stay CSS px and the
//        frame is (W*K) x (H*K) device px, K=4 is the 384-dpi lane),
//        CHROME_NO_SANDBOX=1, CHROME_HEADLESS=1, SHOT_PREFIX (writes .png + .ppm).
//
// Receipt lines (stdout), read by the .shs driver:
//   gpu_compositing=<status> rasterization=<s> vulkan=<s> webgl=<s>
//   gl_renderer=<renderer> gl_impl=<impl>
//   startup_ms=<spawn -> DevTools ready>
//   cold_fcp_ms=.. cold_load_ms=.. viewport=<w>x<h> dpr=<d>
//   warm_frame=<i> ms=<full frame> sync_ms=<parse+style+layout>
//   shot=<prefix>.ppm
// A warm frame is a full re-parse (documentElement.innerHTML = src), a forced
// synchronous style+layout, then a double rAF (paint + commit). The driver,
// not this file, decides whether the GPU leg really ran on the GPU.
import { spawn } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { tmpdir } from 'node:os';
import { inflateSync } from 'node:zlib';

const [mode, page, nStr, wStr, hStr] = process.argv.slice(2);
if (mode !== 'gpu' && mode !== 'nogpu') { console.log('error=usage mode must be gpu|nogpu'); process.exit(2); }
const N = parseInt(nStr || '8', 10), W = parseInt(wStr || '900', 10), H = parseInt(hStr || '760', 10);
const K = parseInt(process.env.DEVICE_SCALE || '1', 10);
if (!(K >= 1)) { console.log('error=usage DEVICE_SCALE must be an integer >= 1'); process.exit(2); }
const CHROME = process.env.CHROME_BIN;
if (!CHROME) { console.log('error=no CHROME_BIN'); process.exit(2); }
const prof = mkdtempSync((process.env.PROFILE_ROOT || tmpdir()) + '/chrome-web-bench-');

// 8-bit RGB/RGBA, non-interlaced PNG -> binary P6 PPM. Chrome's screenshots
// are always that shape; anything else throws rather than guessing.
function pngToPpm(buf) {
  let o = 8, w = 0, h = 0, ct = 0; const idat = [];
  while (o < buf.length) {
    const len = buf.readUInt32BE(o), type = buf.toString('ascii', o + 4, o + 8), d = buf.subarray(o + 8, o + 8 + len);
    if (type === 'IHDR') { w = d.readUInt32BE(0); h = d.readUInt32BE(4); ct = d[9]; if (d[8] !== 8 || d[12] !== 0) throw new Error('unsupported png'); }
    else if (type === 'IDAT') idat.push(d);
    o += 12 + len;
  }
  const bpp = ct === 6 ? 4 : ct === 2 ? 3 : 0; if (!bpp) throw new Error('png color type ' + ct);
  const raw = inflateSync(Buffer.concat(idat)), stride = w * bpp, cur = Buffer.alloc(stride * h);
  for (let y = 0; y < h; y++) {
    const f = raw[y * (stride + 1)], src = y * (stride + 1) + 1, dst = y * stride;
    for (let x = 0; x < stride; x++) {
      const a = x >= bpp ? cur[dst + x - bpp] : 0, b = y ? cur[dst - stride + x] : 0, c = (x >= bpp && y) ? cur[dst - stride + x - bpp] : 0;
      let v = raw[src + x];
      if (f === 1) v += a; else if (f === 2) v += b; else if (f === 3) v += (a + b) >> 1;
      else if (f === 4) { const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c); v += (pa <= pb && pa <= pc) ? a : (pb <= pc ? b : c); }
      cur[dst + x] = v & 255;
    }
  }
  const out = Buffer.alloc(w * h * 3);
  for (let i = 0; i < w * h; i++) { out[i * 3] = cur[i * bpp]; out[i * 3 + 1] = cur[i * bpp + 1]; out[i * 3 + 2] = cur[i * bpp + 2]; }
  return Buffer.concat([Buffer.from(`P6\n${w} ${h}\n255\n`), out]);
}

const flags = [
  '--no-first-run', '--no-default-browser-check', '--disable-extensions',
  '--hide-scrollbars', `--force-device-scale-factor=${K}`, `--window-size=${W},${H}`,
  '--user-data-dir=' + prof, '--remote-debugging-port=0',
  '--disable-gpu-vsync', '--disable-frame-rate-limit',
  '--disable-background-timer-throttling', '--disable-renderer-backgrounding',
];
if (process.env.CHROME_NO_SANDBOX === '1') flags.push('--no-sandbox');
if (mode === 'gpu') {
  flags.push('--ignore-gpu-blocklist', '--enable-gpu-rasterization',
    '--use-gl=angle', '--use-angle=vulkan',
    '--enable-features=Vulkan,VulkanFromANGLE,DefaultANGLEVulkan');
} else {
  flags.push('--disable-gpu', '--disable-gpu-compositing');
}
if (process.env.CHROME_HEADLESS === '1') flags.push('--headless=new');
flags.push('about:blank');

const t0 = performance.now();
const proc = spawn(CHROME, flags, { stdio: ['ignore', 'ignore', 'pipe'] });
const cleanup = () => {
  try { process.kill(proc.pid, 'SIGKILL'); } catch (e) { /* already gone */ }
  rmSync(prof, { recursive: true, force: true });
};
const wsUrl = await new Promise((res, rej) => {
  let buf = '';
  const to = setTimeout(() => rej(new Error('devtools-timeout')), 60000);
  proc.stderr.on('data', d => {
    buf += d.toString();
    const m = buf.match(/DevTools listening on (ws:\/\/\S+)/);
    if (m) { clearTimeout(to); res(m[1]); }
  });
}).catch(e => { console.log('error=' + e.message); cleanup(); process.exit(2); });
const startupMs = performance.now() - t0;

function cdp(url) {
  const ws = new WebSocket(url);
  let id = 0; const pend = new Map(); const listeners = [];
  ws.onmessage = ev => {
    const m = JSON.parse(ev.data);
    if (m.id && pend.has(m.id)) { const p = pend.get(m.id); pend.delete(m.id); m.error ? p.rej(new Error(JSON.stringify(m.error))) : p.res(m.result); }
    else if (m.method) listeners.forEach(l => l(m));
  };
  const ready = new Promise(r => { ws.onopen = r; });
  return {
    ready,
    send: (method, params = {}, sessionId) => new Promise((res, rej) => { const i = ++id; pend.set(i, { res, rej }); ws.send(JSON.stringify({ id: i, method, params, sessionId })); }),
    on: l => listeners.push(l),
  };
}

try {
  const b = cdp(wsUrl); await b.ready;
  const info = await b.send('SystemInfo.getInfo');
  const fs = info.gpu.featureStatus || {};
  const aux = info.gpu.auxAttributes || {};
  console.log(`gpu_compositing=${fs.gpu_compositing} rasterization=${fs.rasterization} vulkan=${fs.vulkan} webgl=${fs.webgl}`);
  console.log('skia_features=' + Object.entries(fs).filter(([k]) => /skia|graphite|ganesh/i.test(k)).map(([k, v]) => k + ':' + v).join(','));
  console.log(`gl_renderer=${aux.glRenderer || ''} gl_impl=${aux.glImplementationParts || aux.glImplementation || ''}`);
  console.log(`startup_ms=${startupMs.toFixed(1)}`);

  const targets = await b.send('Target.getTargets');
  const pg = targets.targetInfos.find(t => t.type === 'page');
  const { sessionId } = await b.send('Target.attachToTarget', { targetId: pg.targetId, flatten: true });
  const S = (m, p) => b.send(m, p, sessionId);
  await S('Page.enable');
  await S('Emulation.setDeviceMetricsOverride', { width: W, height: H, deviceScaleFactor: K, mobile: false });
  const loaded = new Promise(r => b.on(m => { if (m.method === 'Page.loadEventFired' && m.sessionId === sessionId) r(); }));
  await S('Page.navigate', { url: 'file://' + resolve(page) });
  await loaded;
  const cold = await S('Runtime.evaluate', { returnByValue: true, awaitPromise: true, expression: `
    new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => {
      const p = performance.getEntriesByType('paint');
      const fcp = (p.find(e => e.name === 'first-contentful-paint') || {}).startTime || -1;
      const nav = performance.getEntriesByType('navigation')[0];
      r({ fcp, load: nav ? nav.loadEventEnd : -1, iw: innerWidth, ih: innerHeight, dpr: devicePixelRatio });
    })))` });
  const c = cold.result.value;
  console.log(`cold_fcp_ms=${c.fcp.toFixed(1)} cold_load_ms=${c.load.toFixed(1)} viewport=${c.iw}x${c.ih} dpr=${c.dpr}`);

  const warm = await S('Runtime.evaluate', { returnByValue: true, awaitPromise: true, expression: `
    (async () => {
      const src = document.documentElement.innerHTML;
      const raf2 = () => new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)));
      await raf2();
      const out = [];
      for (let i = 0; i < ${N} + 2; i++) {
        const t0 = performance.now();
        document.documentElement.innerHTML = src;
        document.body.offsetHeight;
        const ts = performance.now() - t0;
        await raf2();
        out.push((performance.now() - t0).toFixed(3) + " sync_ms=" + ts.toFixed(3));
      }
      return out.slice(2);
    })()` });
  warm.result.value.forEach((v, i) => console.log(`warm_frame=${i} ms=${v}`));
  if (process.env.SHOT_PREFIX) {
    const shot = await S('Page.captureScreenshot', { format: 'png', fromSurface: true, captureBeyondViewport: false, clip: { x: 0, y: 0, width: W, height: H, scale: 1 } });
    const png = Buffer.from(shot.data, 'base64');
    if (png.readUInt32BE(16) !== W * K || png.readUInt32BE(20) !== H * K) throw new Error('screenshot is ' + png.readUInt32BE(16) + 'x' + png.readUInt32BE(20) + ', want ' + W * K + 'x' + H * K);
    writeFileSync(process.env.SHOT_PREFIX + '.png', png);
    writeFileSync(process.env.SHOT_PREFIX + '.ppm', pngToPpm(png));
    console.log('shot=' + process.env.SHOT_PREFIX + '.ppm');
  }
  try { await b.send('Browser.close'); } catch (e) { /* closing */ }
  await new Promise(r => setTimeout(r, 500));
} catch (e) {
  console.log('error=' + e.message);
  cleanup();
  process.exit(2);
}
cleanup();
process.exit(0);
