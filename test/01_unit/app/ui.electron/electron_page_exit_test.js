// Elements and windows that leave through the bridge's own messages play the exit
// of the theme, and until it is over nothing but the eye notices them.
const assert = require('assert');
const path = require('path');
const { run } = require('./electron_page_harness.js');
const { packageCss } = require('../../../../tools/electron-live-bitmap/theme_gallery_css.js');

const root = path.resolve(__dirname, '../../../..');
const tests = [];
const test = (name, fn) => tests.push([name, fn]);
const BOTH = [['liquid_dark', 160, 120, 360, 610], ['glass_light', 90, 90, 240, 240]];
const page = extra => `<div id="root"><p id="base">page</p><button id="under" style="position:fixed;inset:0;width:100%;height:100%">under</button>${extra || ''}</div>`;
const dialog = (text, value = '') => `<div class="widget-dialog-overlay"><div class="widget-dialog" id="d"><div class="dialog-title">${text}</div><div class="dialog-content"><input id="in" value="${value}"></div></div></div>`;

async function open(p, theme, html, { motion = 'standard', css = packageCss(root, theme) } = {}) {
  await p.call(text => { document.head.appendChild(document.createElement('style')).textContent = text; }, css);
  await p.render({ root_attrs: `data-wm-theme="${theme}" data-wm-motion="${motion}"`, body_html: html });
  await p.sleep(700);
}
// Samples an element in every frame until it is gone or no longer seen.
const watch = (p, selector) => p.call(sel => {
  const el = document.querySelector(sel);
  window.watched = { el, out: [], over: new Promise(done => {
    const step = now => {
      const s = getComputedStyle(el), r = el.getBoundingClientRect();
      const gone = !el.isConnected || s.display === 'none';
      if (gone || /closing|minimizing|restoring/.test(el.className)) {
        window.watched.out.push({ now, gone, cls: el.className, opacity: Number(s.opacity), scrim: Number(getComputedStyle(el, '::before').opacity),
          inner: el.firstElementChild ? Number(getComputedStyle(el.firstElementChild).opacity) : 1, x: r.x + r.width / 2, y: r.y, w: r.width, bottom: r.bottom });
      }
      if (gone || performance.now() - started > 2500) done(); else requestAnimationFrame(step);
    };
    const started = performance.now();
    requestAnimationFrame(step);
  }) };
}, selector);
const watched = p => p.call(async () => { await window.watched.over; return window.watched.out; });
const lasted = (out, ms, what) => {
  assert(out.length > 1 && out[out.length - 1].gone, `${what}: ${JSON.stringify(out.slice(-1))}`);
  const took = out[out.length - 1].now - out[0].now;
  assert(took >= ms - 60 && took <= ms + 150, `${what}: ${took} of ${ms} ms`);
};

for (const [theme, exit, popup] of BOTH) {
  test(`${theme}: a closed dialog and its scrim fade together and are then removed`, async p => {
    await open(p, theme, page(dialog('one')));
    await watch(p, '.widget-dialog-overlay');
    await p.render(page());
    assert.strictEqual(await p.js(`document.elementFromPoint(400, 300).id`), 'under', 'the page is free at once');
    const out = await watched(p);
    lasted(out, exit, 'exit');
    const seen = out.filter(s => !s.gone);
    assert(seen.some(s => s.scrim < 0.9 && s.scrim > 0.05), JSON.stringify(seen));
    for (const s of seen) assert(Math.abs(s.scrim - s.inner) < 0.02, `scrim ${s.scrim}, dialog ${s.inner}`);
    assert.strictEqual(await p.js(`document.getElementById('root').children.length`), 2);
  });

  test(`${theme}: a toast, a menu and a palette leave from their place, the page closes up at once`, async p => {
    for (const cls of ['widget-toast', 'widget-context-menu', 'widget-command-palette']) {
      const html = on => `<div id="root" style="padding:20px"><p>first</p>${on ? `<div class="${cls}" id="x"><div>text of it</div></div>` : ''}<p id="next">next</p></div>`;
      await open(p, theme, html(false));
      const free = await p.js(`document.getElementById('next').getBoundingClientRect().y`);
      await p.render(html(true));
      await p.sleep(700);
      const before = await p.js(`(r => ({ x: r.x + r.width / 2, y: r.y, w: r.width }))(document.getElementById('x').getBoundingClientRect())`);
      await watch(p, '#x');
      await p.render(html(false));
      assert.strictEqual(await p.js(`document.getElementById('next').getBoundingClientRect().y`), free, `${cls}: the next element`);
      const out = await watched(p);
      lasted(out, cls === 'widget-toast' ? exit : popup, cls);
      const first = out[0];
      assert(Math.abs(first.x - before.x) < 3 && Math.abs(first.w - before.w) < 4 && Math.abs(first.y - before.y) < 6, `${cls}: ${JSON.stringify([before, first])}`);
    }
  });

  test(`${theme}: the popup of a dropdown leaves although its wrapper is replaced`, async p => {
    const select = '<select class="widget-dropdown" id="s"><option>a</option><option>b</option></select>';
    const html = on => `<div id="root" style="padding:20px">${on ? `<div class="widget-dropdown-wrap" id="s_wrap" style="position:relative;display:inline-block">${select}<div class="widget-dropdown-popup" id="s_popup" style="position:absolute;left:0;top:100%;min-width:140px"><div class="widget-dropdown-item">a</div></div></div>` : select}</div>`;
    await open(p, theme, html(true));
    const before = await p.js(`document.getElementById('s_popup').getBoundingClientRect().toJSON()`);
    await watch(p, '#s_popup');
    await p.render(html(false));
    assert.deepStrictEqual(await p.js(`[document.querySelectorAll('select').length, document.querySelectorAll('.widget-dropdown-wrap').length, document.querySelectorAll('#s_popup').length]`), [1, 0, 0]);
    const out = await watched(p);
    lasted(out, popup, 'popup');
    assert(Math.abs(out[0].x - before.x - before.width / 2) < 3 && Math.abs(out[0].y - before.y) < 6, JSON.stringify([before, out[0]]));
  });
}

test('the focus leaves a closed dialog in the same moment and no stray input is sent', async p => {
  await open(p, 'liquid_dark', page(dialog('one')));
  await p.js(`document.getElementById('in').focus(); 1`);
  await p.commit('typed');
  await p.frames();
  const sent = p.sent().length;
  await p.render(page());
  assert.strictEqual(await p.js('document.activeElement.tagName'), 'BODY');
  await p.sleep(400);
  assert.deepStrictEqual(p.sent().slice(sent), []);
});

test('a field that keeps its id outside the closed dialog gets the focus at once', async p => {
  await open(p, 'liquid_dark', page(dialog('one')));
  await p.js(`document.getElementById('in').focus(); 1`);
  await p.render(page('<input id="in" value="">'));
  assert.deepStrictEqual(await p.js(`[document.activeElement.id, !!document.activeElement.closest('.widget-dialog-overlay')]`), ['in', false]);
});

test('a dialog that is opened again during its exit is a new one and stays', async p => {
  await open(p, 'liquid_dark', page(dialog('one', 'old')));
  await p.js(`document.getElementById('in').focus(); 1`);
  await p.commit('typed');
  await p.js(`window.first = document.getElementById('d'); 1`);
  await p.render(page());
  await p.sleep(40);
  await p.render(page(dialog('two', 'new')));
  assert.deepStrictEqual(await p.js(`[document.querySelectorAll('#d').length, document.getElementById('d') !== window.first, document.querySelector('#d .dialog-title').textContent, document.getElementById('in').value]`), [1, true, 'two', 'new']);
  await p.js(`document.getElementById('in').focus(); 1`);
  await p.sleep(600);
  assert.deepStrictEqual(await p.js(`[window.first.isConnected, document.querySelectorAll('.widget-dialog-overlay').length, document.activeElement.id, getComputedStyle(document.getElementById('d')).opacity, document.querySelector('.widget-dialog-overlay').inert]`), [false, 1, 'in', '1', false]);
});

test('renders during an exit neither see nor change the leaving element', async p => {
  const html = (n, on) => `<div id="root"><p>${n}</p>${on ? dialog('one') : ''}<div>last ${n}</div>${n > 2 ? '<div class="new">new</div>' : ''}</div>`;
  await open(p, 'liquid_dark', html(1, true));
  await p.js(`window.overlay = document.querySelector('.widget-dialog-overlay'); window.last = document.querySelector('#root>div:last-child'); 1`);
  await p.render(html(2, false));
  const markup = await p.js('window.overlay.outerHTML');
  await p.render(html(3, false));
  assert.deepStrictEqual(await p.js(`[window.overlay.isConnected, window.overlay.outerHTML === ${JSON.stringify(markup)}, window.last.textContent,
    [...document.getElementById('root').children].filter(e => e !== window.overlay).map(e => e.textContent).join()]`), [true, true, 'last 3', '3,last 3,new']);
  await p.sleep(400);
  assert.strictEqual(await p.js(`document.getElementById('root').innerHTML`), html(3, false).slice(15, -6));
});

test('a render that waits for a composition does not reach a dialog that has left', async p => {
  await open(p, 'liquid_dark', page(dialog('one')));
  await p.js(`document.getElementById('in').focus(); window.field = document.getElementById('in'); 1`);
  await p.ime('ha');
  await p.render(page(dialog('one', 'server')));
  await p.render(page());
  await p.frames();
  assert.notStrictEqual(await p.js('window.field.value'), 'server');
  await p.sleep(400);
  assert.strictEqual(await p.js(`document.querySelectorAll('.widget-dialog-overlay').length`), 0);
});

const NOTHING = [['reduced', { motion: 'reduced' }], ['off', { motion: 'off' }], ['no theme', { css: '' }]];
for (const [name, options] of NOTHING) test(`${name}: a closed dialog and a closed window are gone at once`, async p => {
  await open(p, 'liquid_dark', page(dialog('one')), options);
  await p.render(page());
  assert.strictEqual(await p.js(`document.querySelectorAll('.widget-dialog-overlay').length`), 0);
  await p.message({ type: 'openWindow', windowId: 'terminal', title: 't', html: '<p>x</p>' });
  await p.js(`document.querySelector('.wm-window [data-action="minimize"]').click(); 1`);
  assert.strictEqual(await p.js(`document.querySelector('.wm-window').style.display`), 'none');
  await p.message({ type: 'closeWindow', windowId: 'terminal' });
  assert.strictEqual(await p.js(`document.querySelectorAll('.wm-window').length`), 0);
});

test('hidden page: a closed dialog is gone at once', async p => {
  await open(p, 'liquid_dark', page(dialog('one')));
  await p.js(`Object.defineProperty(document, 'hidden', { value: true }); 1`);
  await p.render(page());
  assert.strictEqual(await p.js(`document.querySelectorAll('.widget-dialog-overlay').length`), 0);
});

test('a bottom sheet leaves with its own exit', async p => {
  await open(p, 'liquid_dark', page('<div class="widget-sheet-modal" id="x"><div class="sheet-title">t</div></div>'));
  await watch(p, '#x');
  await p.render(page());
  lasted(await watched(p), 220, 'sheet');
});

// The theme turns its CSS animations off there, and the runtime has no exit for a surface.
test('driven mode: a closed dialog is gone at once', async p => {
  await p.motion();
  await open(p, 'liquid_dark', page(dialog('one')));
  await p.js(`document.documentElement.setAttribute('data-wm-motion-driver', 'js'); 1`);
  await p.render(page());
  assert.strictEqual(await p.js(`document.querySelectorAll('.widget-dialog-overlay').length`), 0);
});

// ---- The bridge's window manager ----

const DOCK = '<div class="widget-tab-bar" id="dock" style="position:fixed;bottom:10px;left:200px;display:flex">' +
  ['files', 'terminal'].map(id => `<div class="tab-bar-item" data-action="app_${id}" style="width:80px;height:40px">${id}</div>`).join('') + '</div>';
const click = (p, action) => p.js(`document.querySelector('.wm-window [data-action="${action}"]').click(); 1`);
const openWindow = p => p.message({ type: 'openWindow', windowId: 'terminal', title: 't', x: 60, y: 40, width: 300, height: 200, html: '<input id="w">' });

for (const [theme, exit, , minimize, restore] of BOTH) {
  test(`${theme}: a bridge window goes to its dock item, comes back from there and closes`, async p => {
    await open(p, theme, DOCK);
    await openWindow(p);
    await p.js(`document.getElementById('w').focus(); 1`);
    const dock = await p.js(`(r => r.x + r.width / 2)(document.querySelector('[data-action="app_terminal"]').getBoundingClientRect())`);
    const rest = await p.js(`(r => r.x + r.width / 2)(document.querySelector('.wm-window').getBoundingClientRect())`);
    await watch(p, '.wm-window');
    await click(p, 'minimize');
    assert.strictEqual(await p.js('document.activeElement.tagName'), 'BODY');
    let out = await watched(p);
    lasted(out, minimize, 'minimise');
    const seen = out.filter(s => !s.gone);
    assert(Math.abs(seen[seen.length - 1].x - dock) < Math.abs(rest - dock) * 0.25, `${seen[seen.length - 1].x} towards ${dock} from ${rest}`);
    assert.strictEqual(p.sent().filter(e => e.value === 'minimize' && e.surface_id === 'terminal').length, 1);
    await openWindow(p);
    const back = await p.js(`(el => [el.className, el.getAnimations().map(a => a.animationName).join(), el.inert, el.style.display])(document.querySelector('.wm-window'))`);
    assert(/restoring/.test(back[0]) && /ui-window-restore/.test(back[1]), JSON.stringify(back));
    await p.sleep(restore + 200);
    assert.deepStrictEqual(await p.js(`(el => [el.className, Math.round((r => r.x + r.width / 2)(el.getBoundingClientRect())), el.inert])(document.querySelector('.wm-window'))`), ['wm-window', rest, false]);
    await watch(p, '.wm-window');
    await click(p, 'close');
    assert.strictEqual(await p.js('Object.keys(window.__SIMPLE_ELECTRON_WM__.windows).length'), 0);
    lasted(await watched(p), exit, 'close');
  });
}

test('a bridge window opened again during its exit is a new one; during its minimise it turns round', async p => {
  await open(p, 'liquid_dark', DOCK);
  await openWindow(p);
  await click(p, 'close');
  await openWindow(p);
  await p.sleep(400);
  assert.strictEqual(await p.js(`document.querySelectorAll('.wm-window').length`), 1);
  await click(p, 'minimize');
  await p.sleep(150);
  const before = await p.js(`document.querySelector('.wm-window').getBoundingClientRect().width`);
  await openWindow(p);
  const after = await p.js(`document.querySelector('.wm-window').getBoundingClientRect().width`);
  assert(before < 290 && Math.abs(after - before) < 60, `${before} to ${after}`);
  await p.sleep(900);
  assert.deepStrictEqual(await p.js(`(el => [el.className, el.style.display, el.getBoundingClientRect().width])(document.querySelector('.wm-window'))`), ['wm-window', '', 300]);
});

test('a window that is closed while it is dragged is no longer moved', async p => {
  await open(p, 'liquid_dark', DOCK);
  await openWindow(p);
  await p.js(`document.querySelector('.wm-titlebar').dispatchEvent(new MouseEvent('mousedown', { bubbles: true, button: 0, clientX: 200, clientY: 50 })); 1`);
  await p.message({ type: 'closeWindow', windowId: 'terminal' });
  assert.strictEqual(await p.js('window.__SIMPLE_ELECTRON_WM__.drag'), null);
});

run(__filename, tests);
