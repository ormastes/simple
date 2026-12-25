// Window animations of the web window manager (wm.js, retained_renderer.js) in a
// real page with the real theme CSS: where they go, when they end, what an
// interruption does.
const assert = require('assert');
const fs = require('fs');
const path = require('path');
const { run } = require('./electron_page_harness.js');
const { packageCss } = require('../../../../tools/electron-live-bitmap/theme_gallery_css.js');

const root = path.resolve(__dirname, '../../../..');
const read = file => fs.readFileSync(path.join(root, file), 'utf8');
const tests = [];
const test = (name, fn) => tests.push([name, fn]);
const BOTH = [['liquid_dark', 360, 610], ['glass_light', 240, 240]];

// A page with the window manager, two windows and a dock. css: null = no theme.
async function open(p, theme, { css, motion = 'standard', windows = ['a', 'b'] } = {}) {
  await p.js(`document.body.innerHTML = '<div id="wm-desktop" style="position:fixed;inset:0"></div><div id="wm-taskbar"></div>';
    document.documentElement.setAttribute('data-wm-theme', ${JSON.stringify(theme)}); 1`);
  await p.call(text => { document.head.appendChild(document.createElement('style')).textContent = text; }, css === undefined ? packageCss(root, theme) : css);
  // Every listener and timer that is still pending.
  await p.call(() => {
    window.pending = { listeners: 0, timers: new Map() };
    const add = Animation.prototype.addEventListener, drop = Animation.prototype.removeEventListener;
    Animation.prototype.addEventListener = function (...a) { window.pending.listeners += 1; return add.apply(this, a); };
    Animation.prototype.removeEventListener = function (...a) { window.pending.listeners -= 1; return drop.apply(this, a); };
    const set = window.setTimeout, clear = window.clearTimeout;
    window.setTimeout = (f, ms, ...a) => { const id = set(() => { window.pending.timers.delete(id); f(...a); }, ms); window.pending.timers.set(id, ms); return id; };
    window.clearTimeout = id => { window.pending.timers.delete(id); clear(id); };
  });
  await p.js(`${read('src/app/ui.web/wm.js')}\n1`);
  await p.call(async (renderer, mode) => {
    const url = URL.createObjectURL(new Blob([renderer], { type: 'text/javascript' }));
    window.wm = new SimpleWindowManager({ transport: 'electron-ipc', rendererModuleUrl: url, motion: mode });
    while (!window.wm.renderer) await new Promise(r => setTimeout(r, 10));
  }, read('src/app/ui.web/retained_renderer.js'), motion);
  for (const [i, id] of windows.entries()) {
    await p.call((windowId, x) => window.wm.receiveElectronMessage({ type: 'openWindow', windowId, title: windowId, x, y: 40, width: 300, height: 200, html: '<p>text</p>' }), id, 60 + i * 320);
  }
  await p.sleep(900);
}
const send = (p, type, windowId = 'a') => p.call((t, id) => { window.wm.receiveElectronMessage({ type: t, windowId: id }); }, type, windowId);
const look = (p, id = 'a') => p.call(key => {
  const el = document.querySelector(`.wm-window[data-surface-id="${key}"]`);
  if (!el) return null;
  const s = getComputedStyle(el);
  return { opacity: Number(s.opacity), box: el.getBoundingClientRect().toJSON(), display: s.display, classes: el.className, style: el.getAttribute('style') };
}, id);
// Sends a message and samples the window until it stops changing state.
const sample = (p, type, ms, id = 'a') => p.call(async (t, key, until) => {
  const el = document.querySelector(`.wm-window[data-surface-id="${key}"]`);
  const start = performance.now();
  const out = [];
  window.wm.receiveElectronMessage({ type: t, windowId: key });
  while (performance.now() - start < until) {
    await new Promise(r => requestAnimationFrame(r));
    const s = getComputedStyle(el);
    out.push({ t: performance.now() - start, gone: !el.isConnected || s.display === 'none', cls: el.className, opacity: Number(s.opacity) });
  }
  return out;
}, type, id, ms);
// Holds the window's own animation at a time and reports the picture there.
const at = (p, ms, id = 'a') => p.call((key, time) => {
  const el = document.querySelector(`.wm-window[data-surface-id="${key}"]`);
  const own = el.getAnimations().filter(a => a.animationName);
  own.forEach(a => { a.pause(); a.currentTime = time; });
  const r = el.getBoundingClientRect();
  return { names: own.map(a => a.animationName), x: r.x + r.width / 2, bottom: r.bottom, width: r.width, opacity: Number(getComputedStyle(el).opacity) };
}, id, ms);
const dock = (p, id = 'a') => p.call(key => {
  const r = document.querySelector(`.wm-taskbar-item[data-window-id-hint="${key}"]`).getBoundingClientRect();
  return { x: r.x + r.width / 2, y: r.y + r.height / 2 };
}, id);
const near = (a, b, by, text) => assert(Math.abs(a - b) <= by, `${text}: ${a} against ${b}`);

for (const [theme, minimize, restore] of BOTH) {
  test(`${theme}: minimise ends at the middle of the window's own dock item`, async p => {
    await open(p, theme);
    await send(p, 'minimizeWindow');
    const end = await at(p, minimize - 0.01);
    const item = await dock(p);
    near(end.x, item.x, 1.5, 'x');
    near(end.bottom, item.y, 1.5, 'y');
  });

  test(`${theme}: minimise is hidden when its animation ends, and leaves nothing behind`, async p => {
    await open(p, theme);
    const before = (await look(p)).style;
    const frames = await sample(p, 'minimizeWindow', 900);
    const gone = frames.find(f => f.gone);
    assert(gone.t >= minimize - 20 && gone.t <= minimize + 150, `hidden after ${gone.t} ms`);
    assert(frames.filter(f => !f.gone).pop().opacity < 0.1, 'it was still visible when it went');
    const r = await look(p);
    assert.strictEqual(r.style.replace(/ display: none;/, ''), before);
    assert(/\bminimized\b/.test(r.classes) && !/minimizing|wm-window-minimize/.test(r.classes), r.classes);
  });

  for (const [type, name] of [['minimizeWindow', 'ui-window-minimize'], ['closeWindow', 'ui-window-close']]) {
    test(`${theme}: ${type} right after a snap still plays ${name}`, async p => {
      await open(p, theme);
      await p.call(() => window.wm._markSnapCommitted(document.querySelector('.wm-window[data-surface-id="a"]'), 'left'));
      await p.sleep(80);
      await send(p, type);
      const names = await p.call(() => document.querySelector('.wm-window[data-surface-id="a"]').getAnimations().map(a => a.animationName).filter(Boolean));
      assert(names.includes(name), `plays: ${names}`);
    });
  }

  test(`${theme}: restore starts at the dock item and plays to its end`, async p => {
    await open(p, theme);
    const rest = (await look(p)).box;
    await send(p, 'minimizeWindow');
    await p.sleep(900);
    await send(p, 'focusWindow');
    const start = await at(p, 0);
    const item = await dock(p);
    near(start.x, item.x, 1.5, 'x');
    near(start.bottom, item.y, 1.5, 'y');
    assert(start.width < rest.width * 0.25, `width ${start.width}`);
    await p.call(() => document.querySelector('.wm-window[data-surface-id="a"]').getAnimations().forEach(a => a.play()));
    const from = Date.now();
    while (/restoring/.test((await look(p)).classes) && Date.now() - from < 2000) await p.sleep(10);
    const took = Date.now() - from;
    assert(took >= restore - 40 && took <= restore + 200, `restored after ${took} ms`);
    const r = await look(p);
    assert.deepStrictEqual([r.box, r.opacity], [rest, 1]);
    assert(!/--/.test(r.style), r.style);
  });

  test(`${theme}: restore or close during minimise and close during open go on from the picture on screen`, async p => {
    await open(p, theme);
    const step = async (first, ms, then, text, id = 'a') => {
      await first();
      const shown = await at(p, ms, id);
      await then();
      const next = await at(p, 0, id);
      for (const k of ['x', 'bottom', 'width']) near(next[k], shown[k], 0.75, `${text} ${k}`);
      near(next.opacity, shown.opacity, 0.01, `${text} opacity`);
      return shown;
    };
    const half = await step(() => send(p, 'minimizeWindow'), minimize / 2, () => send(p, 'focusWindow'), 'restore during minimise');
    assert(half.opacity < 0.9 && half.opacity > 0.1, 'the sample is in the middle of the way');
    // It still ends at rest, and the first minimise does not hide it later.
    await p.call(() => document.querySelector('.wm-window[data-surface-id="a"]').getAnimations().forEach(a => a.play()));
    await p.sleep(1000);
    const r = await look(p);
    assert.deepStrictEqual([r.display, r.opacity, r.box.width], ['flex', 1, 300]);
    await step(() => send(p, 'minimizeWindow'), minimize / 3, () => send(p, 'closeWindow'), 'close during minimise');
    const openC = () => p.call(() => { window.wm.receiveElectronMessage({ type: 'openWindow', windowId: 'c', title: 'c', x: 200, y: 60, width: 300, height: 200, html: '' }); });
    await step(openC, 40, () => send(p, 'closeWindow', 'c'), 'close during open', 'c');
  });

  test(`${theme}: minimise, restore, minimise ends minimised, minimise, restore ends open`, async p => {
    await open(p, theme);
    for (const t of ['minimizeWindow', 'focusWindow', 'minimizeWindow']) { await send(p, t); await p.sleep(80); }
    await p.sleep(900);
    assert.strictEqual((await look(p)).display, 'none');
    for (const t of ['focusWindow', 'minimizeWindow', 'focusWindow']) { await send(p, t); await p.sleep(80); }
    await p.sleep(900);
    const r = await look(p);
    assert.deepStrictEqual([r.display, r.opacity, r.box.width], ['flex', 1, 300]);
  });
}

test('nothing keeps listening or waiting after the animations', async p => {
  await open(p, 'liquid_dark');
  await p.sleep(700);
  const idle = () => p.js('[pending.listeners, pending.timers.size]');
  const before = await idle();
  assert.strictEqual(before[0], 0);
  for (const t of ['minimizeWindow', 'focusWindow', 'minimizeWindow', 'focusWindow', 'closeWindow']) { await send(p, t); await p.sleep(60); }
  await p.sleep(1500);
  assert.deepStrictEqual(await idle(), before);
  assert.strictEqual(await look(p), null);
});

test('an animation of a child or an endless one does not end or hold the exit', async p => {
  await open(p, 'liquid_dark', { css: `${packageCss(root, 'liquid_dark')} @keyframes t-spin { to { rotate: 360deg; } } @keyframes t-blip { to { color: red; } }
    .t-spin { animation: t-spin 200ms infinite; } .minimizing .t-blip { animation: t-blip 40ms; }` });
  await p.js(`document.querySelector('.wm-window[data-surface-id="a"] .wm-body').innerHTML = '<i class="t-spin">x</i><i class="t-blip">y</i>'; 1`);
  const gone = (await sample(p, 'minimizeWindow', 800)).find(f => f.gone);
  assert(gone.t >= 340 && gone.t < 520, `hidden after ${gone.t} ms`);
  const closed = (await sample(p, 'closeWindow', 600, 'b')).find(f => f.gone);
  assert(closed.t >= 140 && closed.t < 330, `closed after ${closed.t} ms`);
});

for (const motion of ['reduced', 'off']) test(`motion ${motion}: minimise, restore and close are immediate`, async p => {
  await open(p, 'liquid_dark', { motion });
  await send(p, 'minimizeWindow');
  assert.strictEqual((await look(p)).display, 'none');
  await send(p, 'focusWindow');
  const r = await look(p);
  assert.deepStrictEqual([r.display, r.opacity, /restoring/.test(r.classes)], ['flex', 1, false]);
  await send(p, 'closeWindow');
  assert.strictEqual(await look(p), null);
});

test('a page that goes out of sight does not leave windows half way', async p => {
  await open(p, 'liquid_dark');
  await send(p, 'minimizeWindow');
  // No frames any more: the end of the animation is never reported.
  await p.call(() => document.querySelector('.wm-window[data-surface-id="a"]').getAnimations().forEach(a => a.pause()));
  await p.sleep(500);
  assert.strictEqual((await look(p)).display, 'flex');
  await p.sleep(400);
  assert.strictEqual((await look(p)).display, 'none');
  await p.js(`Object.defineProperty(document, 'hidden', { value: true, configurable: true }); 1`);
  await send(p, 'closeWindow', 'b');
  assert.strictEqual(await look(p, 'b'), null);
});

test('without keyframes the old holds stay', async p => {
  await open(p, 'none', { css: '.wm-window{position:absolute;display:flex}' });
  const gone = (await sample(p, 'minimizeWindow', 400)).find(f => f.gone);
  assert(gone.t >= 200 && gone.t < 290, `hidden after ${gone.t} ms`);
  const back = (await sample(p, 'focusWindow', 500)).find(f => !/restoring/.test(f.cls));
  assert(back.t >= 280 && back.t < 370, `restored after ${back.t} ms`);
  const closed = (await sample(p, 'closeWindow', 400)).find(f => f.gone);
  assert(closed.t >= 200 && closed.t < 290, `closed after ${closed.t} ms`);
});

test('the ring of a title button and the snap settle play to their end', async p => {
  await open(p, 'liquid_dark');
  const [ring, snap] = await p.call(async () => {
    const win = document.querySelector('.wm-window[data-surface-id="a"]'), button = win.querySelector('.wm-btn-maximize');
    const until = async (el, cls, start) => {
      const from = performance.now();
      start();
      // The element and its pseudo-elements may have animations of different lengths; the longest counts.
      const length = Math.max(...el.getAnimations({ subtree: true }).filter(a => a.effect.target === el).map(a => a.effect.getComputedTiming().endTime));
      while (el.classList.contains(cls)) await new Promise(r => requestAnimationFrame(r));
      return [length, performance.now() - from];
    };
    return [await until(button, 'commanding', () => window.wm._markTrafficCommandFeedback(button, 'maximize')),
      await until(win, 'snap-committed', () => window.wm._markSnapCommitted(win, 'left'))];
  });
  for (const [length, took] of [ring, snap]) assert(took >= length - 20 && took <= length + 150, `${took} of ${length} ms`);
});

// ---- Retained renderer ----

const node = (id, props = {}, children = []) => ({ surface_id: 's', widget_id: id, kind: 'panel', props, children });
const mount = (p, children, theme = 'liquid_dark', options) => open(p, theme, Object.assign({ windows: [] }, options)).then(() => p.call(tree => {
  window.wm.renderer.applySnapshot({ root: tree });
}, node('root', {}, children))).then(() => p.sleep(400));
const patch = (p, ...patches) => p.call(list => { window.wm.renderer.applyPatchBatch({ patches: list }); }, patches);

test('a removed overlay stays for the exits of its scrim and dialog, and takes no input meanwhile', async p => {
  await mount(p, [node('under', { class: 'under', style: 'position:fixed;inset:0' }),
    node('over', { class: 'widget-dialog-overlay' }, [node('dlg', { class: 'widget-dialog' }, [{ surface_id: 's', widget_id: 'in', kind: 'input', props: {}, children: [] }])])],
  'liquid_dark');
  const r = await p.call(async () => {
    const over = document.querySelector('.widget-dialog-overlay'), dialog = over.firstElementChild;
    dialog.querySelector('input').focus();
    const start = performance.now();
    window.wm.renderer.applyPatchBatch({ patches: [{ op: 'remove_child', parent: 's#root', index: 1 }] });
    const hit = document.elementFromPoint(400, 300).className;
    await new Promise(f => requestAnimationFrame(() => requestAnimationFrame(f)));
    const focus = document.activeElement.tagName;
    let last = null;
    while (over.isConnected) {
      last = [Number(getComputedStyle(over, '::before').opacity), Number(getComputedStyle(dialog).opacity)];
      await new Promise(f => requestAnimationFrame(f));
    }
    return { took: performance.now() - start, hit, focus, last };
  });
  assert(/under/.test(r.hit), `the click went to ${r.hit}`);
  assert.strictEqual(r.focus, 'BODY');
  assert(r.took >= 145 && r.took < 300, `removed after ${r.took} ms`);
  assert(r.last[0] < 0.25 && Math.abs(r.last[0] - r.last[1]) < 0.02, `scrim and dialog end together: ${r.last}`);
});

test('a leaving node is not counted by the next patches', async p => {
  await mount(p, ['1', '2', '3', '4'].map(n => node(n, { class: 'n' + n, text: n })));
  const remove = index => ({ op: 'remove_child', parent: 's#root', index });
  await patch(p, remove(0), remove(0), { op: 'insert_child', parent: 's#root', index: 1, node: node('5', { text: '5' }) }, { op: 'move_child', parent: 's#root', from: 0, to: 2 });
  await p.sleep(400);
  assert.strictEqual(await p.js(`document.querySelector('[data-widget-id="root"]').textContent`), '543');
});

test('a retained window goes to its dock item and is hidden, with its content, at the end', async p => {
  await open(p, 'liquid_dark', { windows: [] });
  await p.call(() => {
    window.wm.renderer.applySnapshot({ surfaces: [{ surface_id: 's', root_canonical_id: 's#r', title: 's' }],
      nodes: [{ canonical_id: 's#r', surface_id: 's', widget_id: 'r', kind: 'panel', props: { x: 100, y: 50, w: 300, h: 200 }, text: 'text' }] });
    window.wm.renderTaskbarModel({ pinned: [], running: [{ window_id: 'z', title: 'z' }, { window_id: 's', title: 's' }], tray: [] });
  });
  await p.sleep(800);
  const show = visible => patch(p, { op: 'update_visibility', id: 's#r', visible });
  await show(false);
  assert.strictEqual(await p.js(`document.querySelector('.wm-window').dataset.minimizeTarget`), 'dock-item');
  await p.sleep(280);
  assert.deepStrictEqual(await p.js(`['.wm-window', '[data-canonical-id="s#r"].wm-panel'].map(s => getComputedStyle(document.querySelector(s)).display !== 'none')`), [true, true]);
  await p.sleep(300);
  assert.strictEqual((await look(p, 's')).display, 'none');
  await show(true);
  await p.sleep(900);
  const r = await look(p, 's');
  assert.deepStrictEqual([r.display, r.opacity, r.box.width], ['flex', 1, 300]);
  assert.notStrictEqual(await p.js(`getComputedStyle(document.querySelector('.wm-panel')).display`), 'none');
});

run(__filename, tests);
