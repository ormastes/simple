// Runs page tests inside a real Electron window (IME, focus, caret, layout and
// frame timing cannot be tested in a fake DOM). A test file calls
// run(__filename, tests) and is started with plain node; the harness finds
// Electron and starts the same file again inside it.
//
// Electron: SIMPLE_ELECTRON_BIN or ELECTRON_BIN, else the pinned copy in
// tools/electron-shell. Without one the tests are NOT run and the exit code is 2.
const assert = require('assert');
const fs = require('fs');
const Module = require('module');
const os = require('os');
const path = require('path');
const { spawn } = require('child_process');

const root = path.join(__dirname, '../../../..');
const TIMEOUT_MS = 240000;

function findElectron() {
  for (const name of ['SIMPLE_ELECTRON_BIN', 'ELECTRON_BIN']) if (process.env[name]) return process.env[name];
  const shell = path.join(root, 'tools/electron-shell/node_modules/electron');
  const exe = path.join(shell, 'path.txt');
  return fs.existsSync(exe) ? path.join(shell, 'dist', fs.readFileSync(exe, 'utf8').trim()) : null;
}

function launch(file) {
  const bin = findElectron();
  if (!bin) {
    console.error(`NOT RUN: ${path.basename(file)} needs Electron; set SIMPLE_ELECTRON_BIN`);
    process.exit(2);
  }
  const profile = fs.mkdtempSync(path.join(os.tmpdir(), 'simple-electron-page-'));
  const env = Object.assign({}, process.env, { SIMPLE_ELECTRON_PAGE_PROFILE: profile });
  delete env.ELECTRON_RUN_AS_NODE;
  const child = spawn(bin, [file, ...process.argv.slice(2)], { env, stdio: ['ignore', 'inherit', 'inherit'] });
  const timer = setTimeout(() => { console.error('TIMEOUT'); child.kill(); }, TIMEOUT_MS);
  child.on('error', err => { console.error(String(err)); process.exit(2); });
  child.on('exit', code => {
    clearTimeout(timer);
    try { fs.rmSync(profile, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 }); } catch (_) {}
    process.exit(code === null ? 1 : code);
  });
}

// bridge.js without its app start-up: only its message handling is used here.
function loadBridge() {
  const load = Module._load;
  Module._load = function (request, ...rest) { return request === 'electron' ? {} : load.call(this, request, ...rest); };
  try { return require(path.join(root, 'src/app/ui.electron/bridge.js')); } finally { Module._load = load; }
}

async function inside(tests) {
  const { app, BrowserWindow, ipcMain } = require('electron');
  app.setPath('userData', process.env.SIMPLE_ELECTRON_PAGE_PROFILE);
  app.disableHardwareAcceleration();
  app.on('window-all-closed', () => {});
  await app.whenReady();
  const bridge = loadBridge();
  const motion = fs.readFileSync(path.join(root, 'src/app/ui.electron/motion_runtime.js'), 'utf8');
  const only = process.argv.find(a => a.startsWith('--only='));
  let failed = 0;
  let count = 0;
  let sent = [];
  ipcMain.on('simple-input', (_event, envelope) => sent.push(envelope));

  for (const [name, fn] of tests) {
    if (only && !name.includes(only.slice(7))) continue;
    count += 1;
    sent = [];
    // Offscreen rendering: nothing on the desktop, and frames are not throttled.
    const win = new BrowserWindow({
      width: 800, height: 600, show: false,
      webPreferences: { contextIsolation: true, sandbox: true, offscreen: true, backgroundThrottling: false, preload: path.join(root, 'src/app/ui.electron/preload.js') }
    });
    win.webContents.setFrameRate(60);
    win.webContents.on('paint', () => {});
    const js = source => win.webContents.executeJavaScript(source, true);
    const cdp = (method, params) => win.webContents.debugger.sendCommand(method, params);
    const page = {
      win, js, cdp, bridge,
      // Runs fn(...args) in the page.
      call: (f, ...args) => js(`(${f})(...${JSON.stringify(args)})`),
      sent: () => sent,
      sleep: ms => new Promise(resolve => setTimeout(resolve, ms)),
      frames: () => js('new Promise(r => requestAnimationFrame(() => requestAnimationFrame(() => r(1))))'),
      // One message from the Simple process, through the real handler.
      async message(msg) {
        const pending = [];
        const webContents = { executeJavaScript: source => { const p = js(source); pending.push(p); return p; } };
        const result = bridge.handleSimpleMessageLine(JSON.stringify(msg), { webContents });
        assert(result.handled, 'message was not handled');
        for (let i = 0; i < pending.length; i++) await pending[i];
      },
      render: msg => page.message(Object.assign({ type: 'render' }, typeof msg === 'string' ? { body_html: msg } : msg)),
      // clock: the page's performance.now() becomes window.__clock.
      async motion({ clock = false } = {}) {
        if (clock) await js('window.__clock = 1000; performance.now = () => window.__clock; 1');
        await js(motion + '\ntrue;');
      },
      // What the bridge injects into every loaded page.
      fonts: () => js(bridge.bundledFontsScript()),
      async advance(ms) {
        await js(`window.__clock += ${ms}; 1`);
        await page.frames();
      },
      async ime(text) {
        await cdp('Input.imeSetComposition', { text, selectionStart: text.length, selectionEnd: text.length });
      },
      async commit(text) {
        await cdp('Input.insertText', { text });
      }
    };
    try {
      await win.loadURL('data:text/html;charset=utf-8,' + encodeURIComponent('<!doctype html><html><head><meta charset="utf-8"></head><body><div id="app"></div></body></html>'));
      // Focus events fire whichever window has the desktop focus.
      win.webContents.debugger.attach('1.3');
      await cdp('Emulation.setFocusEmulationEnabled', { enabled: true });
      await fn(page);
      console.log('ok -', name);
    } catch (e) {
      failed += 1;
      console.log('FAIL -', name, '\n   ', String(e && e.message || e).split('\n').slice(0, 14).join('\n    '));
    }
    win.destroy();
  }
  console.log(`${count - failed}/${count} passed (Electron ${process.versions.electron})`);
  app.exit(failed || !count ? 1 : 0);
}

function run(file, tests) {
  if (process.versions.electron) inside(tests).catch(e => { console.error(e); process.exit(1); });
  else launch(file);
}

module.exports = { run, findElectron };
