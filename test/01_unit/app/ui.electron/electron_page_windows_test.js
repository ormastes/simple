// MDI windows in a real page: a window render runs the same after-render path
// as the main view (state marks, pills, scroll fades, toast timers).
const assert = require('assert');
const { run } = require('./electron_page_harness.js');

const tests = [];
const test = (name, fn) => tests.push([name, fn]);

const CSS = '.widget-tab-bar{--simple-tab-pill-background:red;display:flex}.widget-tab-bar>span{width:80px}.widget-scroll{height:60px;overflow:auto}';
const body = (active, toast, rows) => '<input id="wi" value=""><button id="wb" data-action="go">go</button>'
  + `<div class="widget-tab-bar"><span class="${active === 0 ? 'tab-bar-item-active' : ''}">A</span><span class="${active === 1 ? 'tab-bar-item-active' : ''}">B</span></div>`
  + `<div class="widget-scroll" id="ws"><div style="height:${rows}px">rows</div></div>`
  + (toast ? `<div class="widget-toast" id="toast">${toast}</div>` : '');
const look = () => {
  const q = s => document.querySelector('#wm-desktop ' + s);
  const at = (el, a) => el && el.getAttribute(a);
  const pill = q('.simple-tab-pill'), top = q('.simple-scroll-fade.top'), bottom = q('.simple-scroll-fade.bottom');
  return {
    focus: at(q('#wb'), 'data-ui-focus-visible'), hover: at(q('#wb'), 'data-ui-hover'),
    pill: pill && [pill.style.left, pill.style.width], fades: top && [top.style.opacity, bottom.style.opacity],
    timer: !!q('.simple-toast-timer'), active: document.activeElement.id
  };
};
async function open(p, options) {
  await p.motion(options);
  await p.render({ root_attrs: 'data-wm-theme="glass_dark"', css: CSS, body_html: '<p>main</p>' });
  await p.js(`window.__events = []; addEventListener('simple-render', e => window.__events.push(e.detail.envelope.surface_id)); 1`);
  await p.message({ type: 'openWindow', windowId: 'w1', title: 'W', width: 500, height: 400, html: body(0, '', 300) });
}

test('opening a window creates pills and scroll fades in it', async p => {
  await open(p);
  const r = await p.call(look);
  assert.deepStrictEqual(r.pill, ['0px', '80px']);
  assert.deepStrictEqual(r.fades, ['0', '1']);
  assert.deepStrictEqual(await p.js('window.__events'), ['w1'], 'one event, naming the window');
});

test('a window render keeps hover and focus marks and updates pill and toast timer', async p => {
  await open(p, { clock: true });
  await p.js(`(() => { const b = document.getElementById('wb');
    document.dispatchEvent(new KeyboardEvent('keydown', { key: 'Tab', bubbles: true }));
    b.focus(); b.dispatchEvent(new PointerEvent('pointerover', { bubbles: true })); return 1; })()`);
  let r = await p.call(look);
  assert.deepStrictEqual([r.focus, r.hover, r.timer], ['true', 'true', false]);
  await p.message({ type: 'renderWindow', windowId: 'w1', html: body(1, 'saved', 300) });
  r = await p.call(look);
  assert.deepStrictEqual([r.focus, r.hover, r.active, r.timer], ['true', 'true', 'wb', true]);
  await p.advance(2000);
  assert.deepStrictEqual((await p.call(look)).pill, ['80px', '80px']);
  // The same window opened again takes the other branch of openWindow.
  await p.message({ type: 'openWindow', windowId: 'w1', title: 'W2', html: body(0, 'saved', 300) });
  await p.advance(2000);
  r = await p.call(look);
  assert.deepStrictEqual([r.focus, r.hover, r.pill], ['true', 'true', ['0px', '80px']]);
  assert.deepStrictEqual(await p.js('window.__events'), ['w1', 'w1', 'w1']);
});

test('css sent with the window message applies before the pill is measured', async p => {
  await open(p);
  await p.message({ type: 'openWindow', windowId: 'w2', title: 'X', css: '.wide>span{width:120px!important}',
    html: '<div class="widget-tab-bar wide"><span>A</span><span class="tab-bar-item-active">B</span></div>' });
  const pill = await p.js(`(() => { const s = [...document.querySelectorAll('.simple-tab-pill')].pop().style; return [s.left, s.width]; })()`);
  assert.deepStrictEqual(pill, ['120px', '120px']);
});

test('driven mode plays mounts inside a window', async p => {
  await open(p);
  await p.render({ root_attrs: 'data-wm-theme="liquid_dark" data-wm-motion-driver="js"', body_html: '<p>main</p>' });
  await p.message({ type: 'renderWindow', windowId: 'w1', html: body(0, 'saved', 300) });
  await p.js('window.__simpleMotion.seek(33); 1');
  assert.strictEqual(await p.js("getComputedStyle(document.getElementById('toast')).opacity"), '0.14');
});

test('a title bar input keeps its node, focus, text and marks across a window render', async p => {
  await open(p);
  const html = n => `<input data-simple-titlebar-widget="input" data-target-id="title" value="doc"><button data-simple-titlebar-widget="button" data-action="run">Run</button><p>${n}</p>`;
  await p.message({ type: 'renderWindow', windowId: 'w1', html: html(1) });
  await p.js(`(() => { window.__in = document.querySelector('.wm-titlebar input'); window.__in.focus(); window.__in.value = 'docs'; window.__in.setSelectionRange(2, 2);
    document.querySelector('.wm-titlebar-widgets button').dispatchEvent(new PointerEvent('pointerover', { bubbles: true })); return 1; })()`);
  await p.message({ type: 'renderWindow', windowId: 'w1', html: html(2) });
  assert.deepStrictEqual(await p.js(`(() => { const i = document.querySelector('.wm-titlebar input');
    return [i === window.__in, document.activeElement === i, i.value, i.selectionStart, document.querySelector('.wm-titlebar-widgets button').getAttribute('data-ui-hover')]; })()`),
    [true, true, 'docs', 2, 'true']);
  await p.message({ type: 'renderWindow', windowId: 'w1', html: '<p>3</p>' });
  assert.strictEqual(await p.js("document.querySelectorAll('.wm-titlebar-widgets').length"), 0);
});

test('a window render restores scroll, focus and caret of a node it had to replace', async p => {
  await open(p);
  const html = tag => `<${tag}><div id="sc" style="height:50px;overflow:auto"><div style="height:500px">x</div></div><input id="in" value="hello"></${tag}>`;
  await p.message({ type: 'renderWindow', windowId: 'w1', html: html('div') });
  await p.js(`document.getElementById('sc').scrollTop = 120; window.__in = document.getElementById('in'); window.__in.focus(); window.__in.setSelectionRange(2, 4); 1`);
  await p.message({ type: 'renderWindow', windowId: 'w1', html: html('section') });
  assert.deepStrictEqual(await p.js(`(() => { const i = document.getElementById('in'); return [i !== window.__in, document.activeElement === i, i.selectionStart, i.selectionEnd, document.getElementById('sc').scrollTop]; })()`),
    [true, true, 2, 4, 120]);
});

test('the title bar takes its colours from the theme, with a neutral fallback', async p => {
  await open(p);
  const bar = () => p.js(`(s => [s.backgroundColor, s.color, s.height])(getComputedStyle(document.querySelector('.wm-titlebar')))`);
  assert.deepStrictEqual(await bar(), ['rgba(127, 127, 127, 0.14)', 'rgb(0, 0, 0)', '46px']);
  await p.render({ css: ':root{--ui-titlebar-background:rgb(1,2,3);--ui-titlebar-text:rgb(4,5,6);--ui-titlebar-height:36px}', body_html: '<p>main</p>' });
  assert.deepStrictEqual(await bar(), ['rgb(1, 2, 3)', 'rgb(4, 5, 6)', '36px']);
});

run(__filename, tests);
