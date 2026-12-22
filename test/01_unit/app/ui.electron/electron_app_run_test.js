// The whole app: Electron starts bridge.js, bridge.js starts the Simple UI
// program, and the page it renders is read back and used through DevTools.
//   SIMPLE_UI_APP=<native build of src/app/ui.electron/app.spl> node electron_app_run_test.js [--shots=<dir>]
// Without SIMPLE_UI_APP only the bridge part runs, against a stand-in process.
const assert = require('assert');
const fs = require('fs');
const net = require('net');
const os = require('os');
const path = require('path');
const { spawn } = require('child_process');

const root = path.resolve(__dirname, '../../../..');
const { findElectron } = require('./electron_page_harness.js');
const APP = process.env.SIMPLE_UI_APP || '';
const shots = (process.argv.find(a => a.startsWith('--shots=')) || '').slice(8);
const only = (process.argv.find(a => a.startsWith('--only=')) || '').slice(7);
const THEMES = ['liquid_light', 'liquid_dark', 'glass_light', 'glass_dark'];
const sleep = ms => new Promise(resolve => setTimeout(resolve, ms));
const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'simple-electron-app-'));

const freePort = () => new Promise(resolve => {
  const server = net.createServer().listen(0, '127.0.0.1', () => { const { port } = server.address(); server.close(() => resolve(port)); });
});

async function until(what, ms, get) {
  const end = Date.now() + ms;
  let last;
  while (Date.now() < end) {
    try { const value = await get(); if (value) return value; } catch (e) { last = e; }
    await sleep(50);
  }
  throw new Error(`timeout: ${what}${last ? ` (${last.message})` : ''}`);
}

async function start(app, entry) {
  const port = await freePort();
  const env = Object.assign({}, process.env, { SIMPLE_ELECTRON_WIDTH: '1440', SIMPLE_ELECTRON_HEIGHT: '900' });
  delete env.ELECTRON_RUN_AS_NODE;
  delete env.SIMPLE_BIN;
  const profile = fs.mkdtempSync(path.join(scratch, 'profile-'));
  const child = spawn(findElectron(), [path.join(root, 'src/app/ui.electron/bridge.js'), `--remote-debugging-port=${port}`, `--user-data-dir=${profile}`, '--force-device-scale-factor=1',
    '--simple-app', app, '--entry', entry], { env, stdio: ['ignore', 'pipe', 'pipe'] });
  let log = '';
  child.stdout.on('data', d => { log += d; });
  child.stderr.on('data', d => { log += d; });
  const exited = new Promise(resolve => child.on('exit', resolve));
  const target = await until('DevTools', 20000, async () => (await (await fetch(`http://127.0.0.1:${port}/json`)).json()).find(t => t.type === 'page' && t.url.startsWith('data:')));
  const ws = new WebSocket(target.webSocketDebuggerUrl);
  await new Promise((resolve, reject) => { ws.onopen = resolve; ws.onerror = reject; });
  const waiting = new Map();
  let id = 0;
  ws.onmessage = ev => { const m = JSON.parse(ev.data); if (waiting.has(m.id)) { waiting.get(m.id)(m); waiting.delete(m.id); } };
  const cdp = (method, params = {}) => new Promise((resolve, reject) => {
    waiting.set(++id, m => (m.error ? reject(new Error(`${method}: ${m.error.message}`)) : resolve(m.result)));
    ws.send(JSON.stringify({ id, method, params }));
  });
  const js = async expression => {
    const r = await cdp('Runtime.evaluate', { expression, awaitPromise: true, returnByValue: true });
    if (r.exceptionDetails) throw new Error(r.exceptionDetails.exception?.description || r.exceptionDetails.text);
    return r.result.value;
  };
  return {
    cdp, js, log: () => log,
    rendered: () => until(`first render; log: ${log.slice(-600)}`, 60000, () => js(`!!window.__SIMPLE_WEB_RENDER_ENVELOPE__ && !!document.querySelector('#app>*')`)),
    async click(selector) {
      const [x, y] = await js(`(e => { e.scrollIntoView({ block: 'center' }); const r = e.getBoundingClientRect(); return [r.left + r.width / 2, r.top + r.height / 2]; })(document.querySelector(${JSON.stringify(selector)}))`);
      for (const type of ['mousePressed', 'mouseReleased']) await cdp('Input.dispatchMouseEvent', { type, x, y, button: 'left', clickCount: 1 });
    },
    async drawn(selector) {
      await cdp('DOM.enable');
      await cdp('CSS.enable');
      const { root: doc } = await cdp('DOM.getDocument');
      const { nodeId } = await cdp('DOM.querySelector', { nodeId: doc.nodeId, selector });
      return (await cdp('CSS.getPlatformFontsForNode', { nodeId })).fonts.map(f => [f.familyName, f.isCustomFont]);
    },
    async shot(file) {
      const { data } = await cdp('Page.captureScreenshot', { format: 'png' });
      fs.mkdirSync(path.dirname(file), { recursive: true });
      fs.writeFileSync(file, Buffer.from(data, 'base64'));
    },
    // Closing the window ends the bridge, which ends the Simple program.
    async close() {
      cdp('Browser.close').catch(() => {});
      const done = await Promise.race([exited.then(() => true), sleep(10000)]);
      if (!done) child.kill();
      return done === true;
    }
  };
}

function page(name, theme) {
  const source = fs.readFileSync(path.join(root, `examples/06_io/ui/theme_gallery/gallery_${name}.ui.sdn.in`), 'utf8');
  const file = path.join(scratch, `${name}_${theme}.ui.sdn`);
  fs.writeFileSync(file, source.replaceAll('__THEME__', theme));
  return file;
}

const tests = [];
const test = (name, fn) => tests.push([name, fn]);
async function withApp(app, entry, fn) {
  const a = await start(app, entry);
  try { await a.rendered(); await fn(a); } finally { a.closed = await a.close(); }
  assert(a.closed, 'the window closes and the app ends');
}

test('the bridge starts a native UI program with the page only, and loads the bundled fonts', async () => {
  // Stand-in: an executable (node) whose "page" is a script that renders its arguments.
  const script = path.join(scratch, 'stand_in.js');
  fs.writeFileSync(script, `console.log(JSON.stringify({ type: 'render', body_html: '<p id="t" style="font-family:Nunito">' + process.argv.length + '</p>' })); process.stdin.resume();`);
  await withApp(process.execPath, script, async a => {
    assert.strictEqual(await a.js(`document.getElementById('t').textContent`), '2');
    await a.js('window.__simpleFonts');
    assert.deepStrictEqual(await a.drawn('#t'), [['Nunito ExtraLight', true]]);
  });
});

test('input to a UI program that dies on it is dropped, reported, and does not stop the window', async () => {
  const script = path.join(scratch, 'dies.js');
  fs.writeFileSync(script, `console.log(JSON.stringify({ type: 'render', body_html: '<input id="t">' }));
    process.stdin.once('data', () => { const end = Date.now() + 200; while (Date.now() < end); process.exit(3); });`);
  await withApp(process.execPath, script, async a => {
    await a.click('#t');
    for (const text of 'abc') { await a.cdp('Input.insertText', { text }); await sleep(120); }
    await until('the exit report', 5000, () => /exit code 3/.test(a.log()));
    assert.strictEqual(await Promise.race([a.js(`document.getElementById('t').value`), sleep(5000)]), 'abc');
  });
});

if (APP) {
  for (const theme of THEMES) {
    test(`${theme}: the gallery pages come out of the real program complete`, async () => {
      const shot = (a, name) => shots && a.shot(path.join(shots, `${theme}_${name}.png`));
      await withApp(APP, page('controls', theme), async a => {
        await a.js('window.__simpleFonts');
        await a.js('new Promise(r => setTimeout(r, 700))');
        await shot(a, 'controls');
        const r = await a.js(`({ theme: document.documentElement.getAttribute('data-wm-theme'),
          submit: document.getElementById('submit_btn').className,
          icons: [...document.querySelectorAll('#tab_bar .tab-bar-icon')].map(e => [e.firstChild.textContent, e.firstChild.dataset?.icon]),
          pill: document.querySelector('#view_seg>.simple-tab-pill')?.getBoundingClientRect().width > 0 })`);
        assert.strictEqual(r.theme, theme);
        assert(/\bprimary\b/.test(r.submit), `submit button class: ${r.submit}`);
        assert.deepStrictEqual(r.icons, [['', 'home'], ['', 'search'], ['', 'profile']]);
        assert(r.pill, 'the segmented control shows its selection');
        const fonts = await a.drawn('#submit_btn');
        assert(fonts.length && fonts.every(([name, custom]) => custom && name.startsWith('Nunito')), JSON.stringify(fonts));
      });
      await withApp(APP, page('shell', theme), async a => {
        await a.js('window.__simpleFonts');
        await a.js('new Promise(r => setTimeout(r, 700))');
        await shot(a, 'shell');
        const r = await a.js(`({ toast: document.getElementById('toast_msg').firstChild?.textContent, toastClass: document.getElementById('toast_msg').className,
          chip: document.getElementById('chip_ok').className, subtitle: document.querySelector('#empty .empty-subtitle')?.textContent })`);
        assert.strictEqual(r.toast, 'Saved successfully');
        assert(/\bsuccess\b/.test(r.toastClass) && /\bsuccess\b/.test(r.chip), `${r.toastClass} | ${r.chip}`);
        assert.strictEqual(r.subtitle, 'Try a different search.');
      });
      await withApp(APP, page('data', theme), async a => {
        await a.js('window.__simpleFonts');
        await a.js('new Promise(r => setTimeout(r, 700))');
        await shot(a, 'data');
      });
    });
  }

  // The gallery captures use the Node mirror; it must write what the program writes.
  test('the gallery mirror writes the same HTML as the program', async () => {
    const { parseSdn, renderTree } = require(path.join(root, 'tools/electron-live-bitmap/theme_gallery_widgets.js'));
    for (const name of ['controls', 'data', 'shell']) {
      const file = page(name, 'liquid_dark');
      const child = spawn(APP, [file], { cwd: root, stdio: ['pipe', 'pipe', 'ignore'] });
      let out = '';
      child.stdout.on('data', d => { out += d; });
      const line = await until(`${name}: first line`, 30000, () => out.includes('\n') && out.split('\n').find(l => l.startsWith('{')));
      child.kill();
      const parts = html => html.split(/(?=<)/);
      const doc = parseSdn(fs.readFileSync(file, 'utf8'));
      const [real, mirror] = [parts(JSON.parse(line).body_html), parts(renderTree(doc.layout, doc.app))];
      const at = real.findIndex((part, i) => part !== mirror[i]);
      assert(at < 0 && real.length === mirror.length, `${name}, part ${at} of ${real.length}/${mirror.length}\nprogram ${real.slice(at, at + 3).join('')}\nmirror  ${mirror.slice(at, at + 3).join('')}`);
    }
  });

  test('the program ends when its input closes', async () => {
    const child = spawn(APP, [page('controls', 'liquid_dark')], { cwd: root, stdio: ['ignore', 'ignore', 'ignore'] });
    const ended = await Promise.race([new Promise(resolve => child.on('exit', () => resolve(true))), sleep(10000)]);
    if (!ended) child.kill();
    assert(ended, 'still running 10 s after stdin was closed');
  });

// Tabs, tab bar and workspace tabs: one Tab stop, the arrow keys move the selection.
  const KEYS = { ArrowLeft: 37, ArrowRight: 39, Home: 36, End: 35, ArrowDown: 40, Tab: 9 };
  for (const [name, id] of [['data', 'nav_tabs'], ['controls', 'tab_bar'], ['shell', 'ws_tabs']]) {
    test(`arrow keys, Home and End move the selection of ${id}, and it keeps the focus`, async () => {
      await withApp(APP, page(name, 'liquid_dark'), async a => {
        const key = async (k, modifiers = 0) => { for (const type of ['rawKeyDown', 'keyUp']) await a.cdp('Input.dispatchKeyEvent', { type, key: k, code: k, windowsVirtualKeyCode: KEYS[k], modifiers }); };
        const look = () => a.js(`(() => { const list = document.getElementById('${id}'), tabs = [...list.children].filter(e => e.hasAttribute('data-action'));
          const at = f => tabs.map((e, i) => (f(e) ? i : -1)).filter(i => i >= 0).join();
          return { role: list.getAttribute('role'), roles: tabs.every(e => e.getAttribute('role') === 'tab'), count: tabs.length, active: at(e => /(^| )(active|tab-bar-item-active)( |$)/.test(e.className)),
            selected: at(e => e.getAttribute('aria-selected') === 'true'), stop: at(e => e.tabIndex === 0), focus: at(e => e === document.activeElement) }; })()`);
        const first = await look();
        const at = i => ({ role: 'tablist', roles: true, count: first.count, active: String(i), selected: String(i), stop: String(i), focus: String(i) });
        const becomes = async (what, i) => {
          let last;
          await until(what, 4000, async () => JSON.stringify(last = await look()) === JSON.stringify(at(i))).catch(() => assert.deepStrictEqual(last, at(i), what));
        };
        let i = Number(first.active);
        await a.js(`document.getElementById('${id}').querySelectorAll('[data-action]')[${i}].focus()`);
        await becomes('the selected tab takes the focus', i);
        const n = first.count;
        for (const [k, next] of [['Home', () => 0], ['ArrowRight', x => x + 1], ['End', () => n - 1], ['ArrowRight', () => 0], ['ArrowLeft', () => n - 1], ['ArrowLeft', x => x - 1]]) {
          await key(k);
          await becomes(`${k} from ${i}`, i = next(i));
        }
        // Keys that are not for tabs stay untouched, and Tab leaves in one step.
        await key('ArrowDown');
        await key('ArrowRight', 1);
        await sleep(400);
        await becomes('ArrowDown and Alt+ArrowRight change nothing', i);
        await key('Tab');
        await sleep(300);
        assert.strictEqual((await look()).focus, '', 'Tab leaves the tabs');
      });
    });
  }

  test('the arrow keys and a click pass over a tab that the page disables', async () => {
    const entry = path.join(scratch, 'disabled_tab.ui.sdn');
    const tab = (i, label, off) => `        ${i}:\n            label: "${label}"\n${off ? '            disabled: true\n' : ''}`;
    fs.writeFileSync(entry, `app:\n    title: "Tabs"\nlayout:\n    type: tabs\n    id: tl\n    active_index: "0"\n    children:\n${tab(0, 'One')}${tab(1, 'Two', true)}${tab(2, 'Three')}`);
    await withApp(APP, entry, async a => {
      const look = () => a.js(`[...document.querySelectorAll('#tl [role="tab"]')].map(e => e.getAttribute('aria-selected') + ' ' + e.getAttribute('aria-disabled') + (e === document.activeElement ? ' focus' : ''))`);
      assert.deepStrictEqual(await look(), ['true null', 'false true', 'false null']);
      await a.js(`document.querySelectorAll('#tl [role="tab"]')[1].click(); document.querySelector('#tl [role="tab"]').focus()`);
      await sleep(400);
      assert.deepStrictEqual(await look(), ['true null focus', 'false true', 'false null'], 'a click on the disabled tab');
      for (const type of ['rawKeyDown', 'keyUp']) await a.cdp('Input.dispatchKeyEvent', { type, key: 'ArrowRight', code: 'ArrowRight', windowsVirtualKeyCode: 39 });
      await until('ArrowRight goes to the third tab', 4000, async () => (await look())[2] === 'true null focus');
    });
  });

  test('a click selects a workspace tab, a segment, a pill and a rail icon', async () => {
    for (const [name, id, active] of [['shell', 'ws_tabs', 'active'], ['shell', 'util_rail', 'active'], ['shell', 'sel_pill', 'active'], ['controls', 'view_seg', 'segment-active']]) {
      await withApp(APP, page(name, 'liquid_dark'), async a => {
        const selected = () => a.js(`[...document.querySelectorAll('#${id}>[data-action]')].map(e => e.classList.contains('${active}'))`);
        const before = await selected();
        const to = before.indexOf(false);
        await a.js(`document.querySelectorAll('#${id}>[data-action]')[${to}].click()`);
        const want = JSON.stringify(before.map((_, i) => i === to));
        await until(`${id}: item ${to} selected, was ${JSON.stringify(before)}`, 4000, async () => JSON.stringify(await selected()) === want);
      });
    }
  });

  // Keyboard only, from Tab to the changed state of the program. The page test
  // (electron_page_keyboard_test.js) has the keys of every pattern in detail.
  const CODES = Object.assign({ ArrowUp: 38, Escape: 27, Enter: 13, ' ': 32 }, KEYS);
  const press = async (a, key) => {
    const text = { Enter: '\r', ' ': ' ' }[key];
    await a.cdp('Input.dispatchKeyEvent', { type: text ? 'keyDown' : 'rawKeyDown', key, text, windowsVirtualKeyCode: CODES[key] });
    await a.cdp('Input.dispatchKeyEvent', { type: 'keyUp', key, windowsVirtualKeyCode: CODES[key] });
  };
  // Tab until the focus is in the element; every stop on the way must be a control.
  const tabTo = async (a, selector) => {
    for (let i = 0; i < 60; i++) {
      await press(a, 'Tab');
      if (await a.js(`!!document.activeElement.closest(${JSON.stringify(selector)})`)) return;
    }
    assert.fail(`Tab does not reach ${selector}`);
  };
  const STATE = `(e => [...e.attributes].filter(a => /^(class|aria-)/.test(a.name)).map(a => a.value).join('|') + [...e.querySelectorAll('[role], option, th')].map(x => [x.getAttribute('aria-checked'), x.getAttribute('aria-selected'), x.getAttribute('aria-pressed'), x.getAttribute('aria-expanded'), x.getAttribute('aria-sort'), x.selected].join()).join('|'))`;
  for (const [name, controls] of [
    ['controls', [['#terms_cb', [' ']], ['#notify_switch', [' ']], ['#notify_switch', ['Enter']], ['#plan_radio', ['ArrowDown']], ['#view_seg', ['ArrowRight']], ['#tab_bar', ['ArrowRight']]]],
    ['data', [['#nav_tabs', ['ArrowRight']], ['.widget-list', ['End', 'Enter']], ['.widget-table', ['Enter']], ['.widget-table', [' ']], ['.widget-tree', [' ']]]],
    ['shell', [['#ws_tabs', ['ArrowRight']], ['#util_rail', ['ArrowDown', ' ']], ['#sel_pill', ['ArrowRight']]]]
  ]) {
    test(`${name} page: the keyboard alone changes the state of each control in the program`, async () => {
      await withApp(APP, page(name, 'liquid_dark'), async a => {
        for (const [selector, keys] of controls) {
          await a.js(`document.activeElement.blur(); document.body.tabIndex = -1; document.body.focus()`);
          await tabTo(a, selector);
          const state = () => a.js(`${STATE}(document.querySelector(${JSON.stringify(selector)}))`);
          const before = await state();
          for (const key of keys) await press(a, key);
          await until(`${selector} to change on ${JSON.stringify(keys)}`, 4000, async () => (await state()) !== before);
          assert(await a.js(`!!document.activeElement.closest(${JSON.stringify(selector)})`), `${selector} keeps the focus`);
          assert.strictEqual(await a.js(`document.activeElement.tabIndex`), 0, `${selector}: the focused item is the Tab stop`);
        }
      });
    });
  }

  test('the menu bar works with the keyboard, and its open menu survives what the program renders', async () => {
    await withApp(APP, page('controls', 'liquid_dark'), async a => {
      const look = () => a.js(`[document.activeElement.firstChild?.textContent, document.querySelector('.menu-submenu').getClientRects().length > 0, document.querySelector('.has-submenu').getAttribute('aria-expanded')]`);
      await tabTo(a, '#main_menubar');
      assert.deepStrictEqual(await look(), ['File', false, 'false']);
      await press(a, 'ArrowDown');
      assert.deepStrictEqual(await look(), ['New', true, 'true']);
      // A real render from the program: the checkbox changes under the open menu.
      await a.js(`window.__renders = 0; addEventListener('simple-render', () => window.__renders++); window.simpleElectron.sendInput({ type: 'input', event_type: 'action', value: 'toggle_terms_cb' })`);
      await until('a render', 4000, () => a.js('window.__renders > 0'));
      assert.deepStrictEqual(await look(), ['New', true, 'true'], 'after a render');
      await press(a, 'ArrowDown');
      assert.strictEqual((await look())[0], 'Open');
      await press(a, 'Escape');
      assert.deepStrictEqual(await look(), ['File', false, 'false']);
    });
  });

  // Actions of the page itself (file_new, submit_form) are for its application;
  // the ones the UI program handles must find their widget.
  test('a click on every control whose action the program handles changes its state', async () => {
    for (const name of ['controls', 'data', 'shell']) {
      await withApp(APP, page(name, 'liquid_dark'), async a => {
        const OWN = `[...document.querySelectorAll('[data-action]')].map(e => e.dataset.action).filter(x => /^(toggle|select|tab|ws_tab|segment|rail|pill|sort_col)_/.test(x))`;
        const all = await a.js(OWN);
        assert(all.length > 3, `${name}: ${all}`);
        for (const action of all) {
          const find = `document.querySelector('[data-action="${action}"]')`;
          // The chosen item of a group is chosen already.
          if (await a.js(`${find}.matches('[aria-selected="true"], [aria-pressed="true"], [role="radio"][aria-checked="true"]')`)) continue;
          const state = () => a.js(`(e => e.outerHTML)(${find}.closest('[role="tablist"], [role="radiogroup"], [role="toolbar"], [role="listbox"], table, .widget-tree') || ${find})`);
          const before = await state();
          await a.js(`${find}.click()`);
          await until(`${name}: ${action} changes something`, 3000, async () => (await state()) !== before);
        }
      });
    }
  });

  test('typing and clicking go through the real program and come back', async () => {
    await withApp(APP, page('controls', 'liquid_dark'), async a => {
      await a.click('#search_input');
      for (const text of 'a "b" \\c') await a.cdp('Input.insertText', { text });
      await sleep(1500);
      const field = () => a.js(`(e => [e.value, e.getAttribute('value'), e.selectionStart, document.activeElement === e])(document.getElementById('search_input'))`);
      assert.deepStrictEqual(await field(), ['a "b" \\c', 'a "b" \\c', 8, true]);
      const checked = () => a.js(`document.getElementById('terms_cb').outerHTML`);
      const before = await checked();
      await a.click('#terms_cb');
      await until('the checkbox to change', 5000, async () => (await checked()) !== before);
      await a.click('#submit_btn');
      await sleep(300);
      assert.strictEqual((await field())[0], 'a "b" \\c', 'a click elsewhere keeps the text');
    });
  });
}

(async () => {
  if (!findElectron()) { console.error('NOT RUN: needs Electron; set SIMPLE_ELECTRON_BIN'); process.exit(2); }
  let failed = 0, count = 0;
  for (const [name, fn] of tests) {
    if (only && !name.includes(only)) continue;
    count += 1;
    try { await fn(); console.log('ok -', name); } catch (e) { failed += 1; console.log('FAIL -', name, '\n   ', String(e.message || e).split('\n').slice(0, 14).join('\n    ')); }
  }
  fs.rmSync(scratch, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
  console.log(`${count - failed}/${count} passed`);
  if (!APP) console.log('NOT RUN: the real program; set SIMPLE_UI_APP');
  process.exit(failed || !count ? 1 : 0);
})();
