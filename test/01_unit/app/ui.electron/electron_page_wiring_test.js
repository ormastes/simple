// What the motion runtime attaches to a page: pills, state marks, scroll fades, toast timers.
const assert = require('assert');
const fs = require('fs');
const path = require('path');
const { run } = require('./electron_page_harness.js');
const motion = require('../../../../src/app/ui.electron/motion_runtime.js');

const tests = [];
const test = (name, fn) => tests.push([name, fn]);

const CSS = '.widget-tab-bar{--simple-tab-pill-background:red;display:flex;width:100%}.widget-tab-bar>span{flex:1}.widget-scroll{height:60px;overflow:auto}body{margin:0}';
const strip = (active, extra = '') => `<div class="widget-tab-bar" id="bar">${['A', 'B', 'C', 'D'].map((n, i) => `<span class="${i === active ? 'tab-bar-item-active' : ''}">${n}</span>`).join('')}</div>${extra}`;
const start = (p, theme, body, options) => p.motion(options).then(() => p.render({ root_attrs: `data-wm-theme="${theme}"`, css: CSS, body_html: body }));
const pill = p => p.js(`(() => { const s = document.querySelector('.simple-tab-pill').style; return [parseFloat(s.left), parseFloat(s.width)]; })()`);
const tab = p => p.js(`(() => { const t = document.querySelector('.tab-bar-item-active'); return [t.offsetLeft, t.offsetWidth]; })()`);
const carry = p => p.js(`window.__simpleMotion.current('tab-pill-slide', document.querySelector('.simple-tab-pill'))`);
// Counts the elements every live ResizeObserver watches.
const countObservers = p => p.js(`window.__watched = new Map(); (() => { const Real = window.ResizeObserver;
  window.ResizeObserver = class extends Real {
    observe(el) { if (!window.__watched.has(this)) window.__watched.set(this, new Set()); window.__watched.get(this).add(el); super.observe(el); }
    unobserve(el) { window.__watched.get(this).delete(el); super.unobserve(el); }
    disconnect() { window.__watched.delete(this); super.disconnect(); } }; })(); 1`);
const watched = p => p.js(`[...window.__watched.values()].reduce((n, s) => n + s.size, 0)`);

test('the pill follows the table from the old tab to the new one', async p => {
  for (const [theme, family, at] of [['liquid_dark', 'liquid', 120], ['glass_dark', 'glass', 60]]) {
    await p.render('');
    if (family === 'liquid') await start(p, theme, strip(0), { clock: true });
    else await p.render({ root_attrs: `data-wm-theme="${theme}"`, body_html: strip(0) });
    await p.advance(1000);
    await p.render(strip(3));
    await p.advance(at);
    const want = motion.tabPillSlide({ fromL: 0, fromR: 200, toL: 600, toR: 800, family }, at);
    assert.deepStrictEqual(await pill(p), [parseFloat(want.style.left), parseFloat(want.style.width)], family);
  }
});

test('every strip kind the renderer writes gets a pill on its active item', async p => {
  await start(p, 'liquid_dark', '');
  for (const [box, item, active] of [['tabs', 'tab-item', 'active'], ['tab-bar', 'tab-bar-item', 'tab-bar-item-active'], ['segmented-control', 'segment-item', 'segment-active'], ['selection-pill', 'pill-item', 'active'], ['workspace-tabs', 'ws-tab', 'active']]) {
    await p.render(`<style>.widget-${box}{display:flex;--simple-tab-pill-background:red}</style><div class="widget-${box}" id="x"><div class="${item}" style="width:50px">A</div><div class="${item} ${active}" style="width:70px">B</div></div>`);
    assert.deepStrictEqual(await p.js(`(s => s && [s.style.left, s.style.width])(document.querySelector('#x>.simple-tab-pill'))`), ['50px', '70px'], box);
  }
});

test('a pill sent back in flight goes on from its position with its speed', async p => {
  await start(p, 'liquid_dark', strip(0), { clock: true });
  await p.advance(1000);
  await p.render(strip(3));
  // Early in the slide: both edges are fast (the trailing one has nearly arrived at 100 ms).
  await p.advance(40);
  const before = await carry(p);
  assert(before.l > 50 && before.vL > 500 && before.vR > 500, JSON.stringify(before));
  await p.render(strip(1));
  const after = await carry(p);
  for (const k of ['l', 'r', 'vL', 'vR']) assert(Math.abs(after[k] - before[k]) < 1e-6, `${k}: ${after[k]} vs ${before[k]}`);
  await p.advance(8);
  assert((await carry(p)).l > before.l, 'it still moves right although the new target is to the left');
  const want = motion.tabPillSlide({ fromL: before.l, fromR: before.r, toL: 200, toR: 400, vL: before.vL, vR: before.vR, family: 'liquid' }, 8);
  assert.deepStrictEqual(await pill(p), [parseFloat(want.style.left), parseFloat(want.style.width)]);
  await p.advance(3000);
  assert.deepStrictEqual(await pill(p), [200, 200]);
  assert.strictEqual(await carry(p), null);
});

test('under a freeze the pill, its state and effects started meanwhile stand at the sought time', async p => {
  await start(p, 'liquid_dark', strip(0), { clock: true });
  await p.advance(1000);
  await p.render(strip(3));
  await p.js('window.__simpleMotion.seek(100); 1');
  const state = { fromL: 0, fromR: 200, toL: 600, toR: 800, family: 'liquid' };
  const want = motion.tabPillSlide(state, 100);
  await p.advance(777);
  assert.deepStrictEqual(await pill(p), [parseFloat(want.style.left), parseFloat(want.style.width)]);
  assert.deepStrictEqual(await carry(p), want.carry);
  await p.render(strip(3, '<div class="widget-toast" id="t">x</div>'));
  assert.strictEqual(await p.js(`document.querySelector('.simple-toast-timer').style.transform`), 'scaleX(0.98)');
  await p.js('window.__simpleMotion.resume(); 1');
  await p.advance(50);
  const next = motion.tabPillSlide(state, 150);
  assert.deepStrictEqual(await pill(p), [parseFloat(next.style.left), parseFloat(next.style.width)]);
});

test('the pill follows a resize and a font change without a render, at once', async p => {
  await start(p, 'liquid_dark', strip(1));
  await p.frames();
  assert.deepStrictEqual(await pill(p), [200, 200]);
  await p.js(`document.getElementById('app').style.width = '400px'; 1`);
  await p.frames();
  assert.deepStrictEqual(await pill(p), [100, 100]);
  // A label in front of the active tab grows (a font arrives): neither the strip
  // nor the active tab changes its size.
  await p.js(`document.querySelectorAll('#bar>span').forEach(s => { if (!s.className.includes('pill')) s.style.flex = '0 0 90px'; }); 1`);
  await p.frames();
  await p.js(`document.querySelector('#bar>span:not(.simple-tab-pill)').style.flexBasis = '130px'; 1`);
  await p.frames();
  assert.deepStrictEqual([await pill(p), await tab(p)], [[130, 90], [130, 90]]);
});

test('a resize in flight bends the slide instead of ending it', async p => {
  await start(p, 'liquid_dark', strip(0), { clock: true });
  await p.advance(1000);
  await p.render(strip(3));
  await p.advance(100);
  const before = await carry(p);
  await p.js(`document.getElementById('app').style.width = '400px'; 1`);
  await p.frames();
  const after = await carry(p);
  assert(after && Math.abs(after.l - before.l) < 1e-6 && Math.abs(after.vL - before.vL) < 1e-6, JSON.stringify([before, after]));
  await p.advance(3000);
  assert.deepStrictEqual(await pill(p), [300, 100]);
});

test('size observers end with their strip or scroller', async p => {
  await countObservers(p);
  const list = '<div class="widget-scroll" id="s"><div style="height:300px">x</div></div>';
  await start(p, 'liquid_dark', strip(1, list));
  const full = await watched(p);
  assert(full >= 6, `strip, four tabs and the scroller: ${full}`);
  for (let i = 0; i < 20; i++) await p.render(strip(i % 4, list + `<p>${i}</p>`));
  await p.frames();
  assert.strictEqual(await watched(p), full, 'renders do not add observers');
  // Removed by page code, without any render (closing an MDI window does this).
  await p.js(`document.getElementById('app').replaceChildren(); 1`);
  await p.frames();
  assert.strictEqual(await watched(p), 0);
  await p.render(strip(1, list));
  assert.strictEqual(await watched(p), full);
  await p.render('<p>gone</p>');
  assert.strictEqual(await watched(p), 0);
});

test('scroll fades follow scrolling, shrinking content and resizing', async p => {
  const box = rows => `<div class="widget-scroll" id="s"><div id="rows" style="height:${rows}px">x</div></div>`;
  const fades = () => p.js(`['top', 'bottom'].map(c => document.querySelector('.simple-scroll-fade.' + c)?.style.opacity)`);
  await start(p, 'liquid_dark', box(300));
  assert.deepStrictEqual(await fades(), ['0', '1']);
  await p.js(`s.scrollTop = 8; 1`);
  await p.frames();
  assert.deepStrictEqual(await fades(), ['0.5', '1']);
  await p.render(box(20));
  assert.deepStrictEqual(await fades(), ['0', '0'], 'the content stopped overflowing');
  await p.render(box(300));
  assert.deepStrictEqual(await fades(), ['0', '1']);
  await p.js(`s.style.height = '400px'; 1`);
  await p.frames();
  assert.deepStrictEqual(await fades(), ['0', '0'], 'the box grew without a render');
  assert.strictEqual(await p.js(`document.querySelectorAll('.simple-scroll-fade').length`), 2);
});

test('a scroller without overflow gets no fades until its box shrinks', async p => {
  const fades = () => p.js(`[...document.querySelectorAll('.simple-scroll-fade')].map(f => f.style.opacity)`);
  await start(p, 'liquid_dark', '<div class="widget-scroll" id="s"><div style="height:40px">x</div></div>');
  await p.frames();
  assert.deepStrictEqual(await fades(), []);
  await p.js(`s.style.height = '20px'; 1`);
  await p.frames();
  assert.deepStrictEqual(await fades(), ['0', '1']);
});

test('with the real theme files the fades, the pill and the toast bar have a size', async p => {
  const themes = path.resolve(__dirname, '../../../../config/themes');
  await p.motion();
  for (const [theme, family] of [['liquid_dark', 'liquid'], ['glass_dark', 'glass']]) {
    const css = [`families/${family}/shape.css`, `families/${family}/widgets/defaults.css`, `${theme}/base.css`]
      .map(file => fs.readFileSync(path.join(themes, file), 'utf8')).join('\n');
    const rows = '<div style="height:400px">x</div>';
    await p.render('');
    await p.render({ root_attrs: `data-wm-theme="${theme}"`, css, body_html: `${strip(1)}<div class="widget-scroll" id="s" style="height:100px;overflow:auto">${rows}</div><div class="widget-toast" id="t">x</div>` });
    const size = selector => p.js(`(r => [r.width, r.height, r.top - document.getElementById('s').getBoundingClientRect().top])(document.querySelector('${selector}').getBoundingClientRect())`);
    for (const [selector, top] of [['.simple-scroll-fade.top', 0], ['.simple-scroll-fade.bottom', 84]]) {
      const [w, h, y] = await size(selector);
      assert(w > 100, `${theme} ${selector} width ${w}`);
      assert.deepStrictEqual([h, y], [16, top], `${theme} ${selector}`);
    }
    assert.strictEqual(await p.js('s.scrollHeight'), 400, 'the fades add no scroll height');
    for (const selector of ['.simple-tab-pill', '.simple-toast-timer']) {
      const [w, h] = await size(selector);
      assert(w > 0 && h > 0, `${theme} ${selector}: ${w}x${h}`);
    }
  }
});

test('a new message in a reused toast restarts its timer; an unrelated render does not', async p => {
  const toast = (text, n) => `<div class="widget-toast" id="t">${text}</div><p>${n}</p>`;
  const bar = () => p.js(`document.querySelector('.simple-toast-timer').style.transform`);
  await start(p, 'liquid_dark', toast('first', 1), { clock: true });
  await p.advance(1250);
  assert.strictEqual(await bar(), 'scaleX(0.75)');
  await p.render(toast('first', 2));
  await p.advance(1250);
  assert.strictEqual(await bar(), 'scaleX(0.5)');
  await p.render(toast('second', 2));
  assert.strictEqual(await bar(), 'scaleX(1)');
  await p.advance(500);
  assert.strictEqual(await bar(), 'scaleX(0.9)');
  assert.strictEqual(await p.js(`document.querySelectorAll('.simple-toast-timer').length`), 1);
  // Also after the first bar has run out.
  await p.advance(6000);
  assert.strictEqual(await bar(), 'scaleX(0)');
  await p.render(toast('third', 2));
  assert.strictEqual(await bar(), 'scaleX(1)');
});

test('state marks follow real pointer and key events and survive a render', async p => {
  const html = n => `<button id="a" data-action="a" style="position:absolute;left:10px;top:10px;width:80px;height:30px">a</button><button id="b" style="position:absolute;left:10px;top:60px">b</button><p>${n}</p>`;
  const marks = id => p.js(`['hover', 'pressed', 'focus-visible'].map(s => document.getElementById('${id}').getAttribute('data-ui-' + s))`);
  const mouse = (type, x, y) => p.cdp('Input.dispatchMouseEvent', { type, x, y, button: type === 'mouseMoved' ? 'none' : 'left', clickCount: 1 });
  await start(p, 'liquid_dark', html(1));
  await mouse('mouseMoved', 30, 20);
  await mouse('mousePressed', 30, 20);
  assert.deepStrictEqual(await marks('a'), ['true', 'true', null], 'a pointer focus is not focus-visible');
  await p.render(html(2));
  assert.deepStrictEqual(await marks('a'), ['true', 'true', null]);
  await mouse('mouseReleased', 30, 20);
  assert.deepStrictEqual(await marks('a'), ['true', null, null]);
  await p.cdp('Input.dispatchKeyEvent', { type: 'keyDown', key: 'Tab', code: 'Tab', windowsVirtualKeyCode: 9 });
  await p.cdp('Input.dispatchKeyEvent', { type: 'keyUp', key: 'Tab', code: 'Tab', windowsVirtualKeyCode: 9 });
  assert.deepStrictEqual([await marks('a'), await marks('b')], [['true', null, null], [null, null, 'true']]);
  await p.render(html(3));
  assert.deepStrictEqual([await marks('a'), await marks('b')], [['true', null, null], [null, null, 'true']]);
  await mouse('mouseMoved', 400, 400);
  assert.deepStrictEqual(await marks('a'), [null, null, null]);
});

test('with the css driver the runtime plays no table effects', async p => {
  await start(p, 'liquid_dark', '<div class="widget-toast">x</div><div class="wm-window opening">w</div>');
  await p.js(`document.querySelector('.wm-window').classList.add('closing'); 1`);
  await p.frames();
  assert.strictEqual(await p.js('document.getAnimations().length'), 0);
});

run(__filename, tests);
