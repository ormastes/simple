// DOM morph, root_attrs, window colours and motion runtime of the Electron bridge.
// What needs a browser (focus, caret, IME, scroll, layout, frames) is in
// ../ui.electron/electron_page_*_test.js; this DOM cannot lose such state.
const assert = require('assert');
const fs = require('fs');
const path = require('path');
const vm = require('vm');

const ui = path.join(__dirname, '../../../../src/app/ui.electron');
const envelopes = require(path.join(ui, 'bridge_envelopes.js'));
const bridge = require(path.join(ui, 'bridge.js'));
const motion = require(path.join(ui, 'motion_runtime.js'));

// ---- minimal DOM (only what the render script touches) ----
class Node {
  constructor(type, name, value) {
    this.nodeType = type;
    this.nodeName = name;
    this.tagName = type === 1 ? name : undefined;
    this.nodeValue = value === undefined ? null : value;
    this.childNodes = [];
    this.parentNode = null;
    this.attributes = [];
    this.scrollTop = 0;
    this.style = {};
    this.moves = 0;
  }
  get firstChild() { return this.childNodes[0] || null; }
  get nextSibling() {
    const p = this.parentNode;
    return p ? p.childNodes[p.childNodes.indexOf(this) + 1] || null : null;
  }
  get id() { return this.getAttribute('id') || ''; }
  set id(v) { this.setAttribute('id', v); }
  getAttribute(n) { const a = this.attributes.find(x => x.name === n); return a ? a.value : null; }
  hasAttribute(n) { return this.getAttribute(n) !== null; }
  setAttribute(n, v) {
    const a = this.attributes.find(x => x.name === n);
    if (a) a.value = String(v); else this.attributes.push({ name: n, value: String(v) });
  }
  removeAttribute(n) { this.attributes = this.attributes.filter(x => x.name !== n); }
  removeChild(c) { this.childNodes.splice(this.childNodes.indexOf(c), 1); c.parentNode = null; return c; }
  insertBefore(c, ref) {
    if (c.parentNode) c.parentNode.removeChild(c);
    c.moves += 1;
    const at = ref ? this.childNodes.indexOf(ref) : this.childNodes.length;
    this.childNodes.splice(at, 0, c);
    c.parentNode = this;
    return c;
  }
  appendChild(c) { return this.insertBefore(c, null); }
  contains(n) { for (; n; n = n.parentNode) if (n === this) return true; return false; }
  get textContent() {
    return this.nodeType === 3 ? this.nodeValue : this.childNodes.map(c => c.textContent).join('');
  }
  set textContent(v) {
    this.childNodes = [];
    if (v !== '') this.appendChild(new Node(3, '#text', String(v)));
  }
  set innerHTML(html) {
    const target = this.content || this;
    target.childNodes = [];
    const stack = [target];
    const re = /<\/([\w-]+)>|<([\w-]+)((?:\s+[\w-]+(?:="[^"]*")?)*)\s*\/?>|([^<]+)/g;
    for (let m; (m = re.exec(html));) {
      if (m[1]) { stack.pop(); continue; }
      const top = stack[stack.length - 1];
      if (m[4] !== undefined) { top.appendChild(new Node(3, '#text', m[4])); continue; }
      const el = makeElement(m[2]);
      for (const a of m[3].matchAll(/([\w-]+)(?:="([^"]*)")?/g)) el.setAttribute(a[1], a[2] || '');
      if (el.nodeName === 'INPUT') el.value = el.getAttribute('value') || '';
      top.appendChild(el);
      if (el.nodeName !== 'INPUT') stack.push(el);
    }
  }
  walk(out) { for (const c of this.childNodes) if (c.nodeType === 1) { out.push(c); c.walk(out); } return out; }
  querySelectorAll() { return this.walk([]).filter(e => e.id); }
  focus() { page.document.activeElement = this; }
}
function makeElement(name) {
  const el = new Node(1, name.toUpperCase());
  if (el.nodeName === 'TEMPLATE') el.content = new Node(11, '#document-fragment');
  return el;
}
let page;
function makePage() {
  const root = makeElement('html');
  const head = root.appendChild(makeElement('head'));
  const body = root.appendChild(makeElement('body'));
  const app = body.appendChild(makeElement('div'));
  app.id = 'app';
  const events = [];
  const document = {
    documentElement: root, head, body, activeElement: body,
    createElement: makeElement, addEventListener() {},
    getElementById: id => root.walk([]).find(e => e.id === id) || null,
  };
  const window = { dispatchEvent: e => events.push(e), scrollX: 0, scrollY: 0 };
  class CustomEvent { constructor(type, init) { this.type = type; this.detail = init.detail; } }
  const context = vm.createContext({
    window, document, CustomEvent,
    getComputedStyle: () => ({ backgroundColor: 'rgb(236, 238, 242)', color: 'rgb(29, 29, 31)' }),
  });
  page = { document, window, events, app, root };
  page.render = msg => vm.runInContext(envelopes.renderEnvelopeScript(Object.assign({ type: 'render' }, msg)), context);
  return page;
}

const tests = [];
const test = (name, fn) => tests.push([name, fn]);

test('untouched nodes keep identity across renders', () => {
  const p = makePage();
  const first = '<div id="list"><p>a</p></div><input id="q" value="hi"><span>one</span>';
  p.render({ body_html: first });
  const [list, input, span] = p.app.childNodes;
  const para = list.childNodes[0];
  const text = para.childNodes[0];
  input.focus();
  const inputMoves = input.moves;
  p.render({ body_html: '<div id="list"><p>a</p></div><input id="q" value="hi"><span>two</span>' });
  assert.strictEqual(p.app.childNodes[0], list);
  assert.strictEqual(list.childNodes[0], para);
  assert.strictEqual(para.childNodes[0], text);
  assert.strictEqual(p.app.childNodes[1], input);
  assert.strictEqual(p.app.childNodes[2], span);
  assert.strictEqual(span.textContent, 'two');
  assert.strictEqual(input.moves, inputMoves);
  assert.strictEqual(p.events.length, 2);
  assert.strictEqual(p.events[1].type, 'simple-render');
});

test('keyed nodes follow their key; focused and owned nodes stay attached', () => {
  const p = makePage();
  p.render({ body_html: '<div data-action="a">A</div><div data-action="b">B</div>' });
  const [a, b] = p.app.childNodes;
  const pill = makeElement('span');
  pill.setAttribute('data-simple-owned', '');
  p.app.insertBefore(pill, a);
  b.focus();
  const focusedMoves = b.moves;
  p.render({ body_html: '<div data-action="b">B</div><div data-action="c">C</div><div data-action="a">A</div>' });
  const order = p.app.childNodes.filter(n => n !== pill);
  assert.strictEqual(order[0], b);
  assert.strictEqual(order[2], a);
  assert.strictEqual(b.moves, focusedMoves, 'focused node must not be re-inserted');
  assert.strictEqual(order[1].textContent, 'C');
  assert(p.app.childNodes.includes(pill));
});

test('form values and attributes follow the new render', () => {
  const p = makePage();
  p.render({ body_html: '<input id="q" value="x" data-old="1">' });
  const input = p.app.childNodes[0];
  input.value = 'typed';
  p.render({ body_html: '<input id="q" value="y">' });
  assert.strictEqual(input.value, 'y');
  assert.strictEqual(input.getAttribute('data-old'), null);
});

test('style element is rewritten only when its text changes', () => {
  const p = makePage();
  p.render({ body_html: '', css: 'a{}' });
  const style = p.document.getElementById('simple-server-css');
  const text = style.childNodes[0];
  p.render({ body_html: '', css: 'a{}' });
  assert.strictEqual(style.childNodes[0], text);
});

test('root_attrs: omitted preserves, empty clears, unknown names ignored', () => {
  const p = makePage();
  p.root.setAttribute('lang', 'en');
  p.render({ body_html: '', root_attrs: 'data-wm-theme="aqua" data-wm-motion="standard" onclick="x" lang="fr"' });
  assert.strictEqual(p.root.getAttribute('data-wm-theme'), 'aqua');
  assert.strictEqual(p.root.getAttribute('onclick'), null);
  assert.strictEqual(p.root.getAttribute('lang'), 'en');
  p.render({ body_html: '' });
  assert.strictEqual(p.root.getAttribute('data-wm-motion'), 'standard');
  p.render({ body_html: '', root_attrs: '' });
  assert.strictEqual(p.root.getAttribute('data-wm-theme'), null);
  assert.strictEqual(p.root.getAttribute('data-wm-motion'), null);
  assert.strictEqual(p.root.getAttribute('lang'), 'en');
});

test('allowed root attribute names cover what the producers and wm.js write', () => {
  const html = fs.readFileSync(path.join(ui, '../ui.web/html.spl'), 'utf8');
  const emitted = html.split('fn wm_root_data_attrs')[1].split('\nfn ')[0].match(/data-wm-[a-z-]+/g);
  const wm = fs.readFileSync(path.join(ui, '../ui.web/wm.js'), 'utf8');
  const written = [...wm.matchAll(/documentElement\.dataset\.(wm\w+) =/g)]
    .map(m => 'data-' + m[1].replace(/[A-Z]/g, c => '-' + c.toLowerCase()));
  assert(emitted.length > 20 && written.length > 20);
  for (const name of [...emitted, ...written]) assert(envelopes.ROOT_ATTR_NAMES.includes(name), name);
});

test('window colours come from the theme with a neutral fallback per mode', () => {
  assert.strictEqual(envelopes.cssColorToHex('rgb(236, 238, 242)'), '#eceef2');
  assert.strictEqual(envelopes.cssColorToHex('rgba(1, 2, 3, 0.5)'), '');
  assert.notStrictEqual(envelopes.neutralColors(true).background, envelopes.neutralColors(false).background);
  const result = makePage().render({ body_html: '' });
  assert.strictEqual(result.background, 'rgb(236, 238, 242)');
  const calls = [];
  const win = {
    setBackgroundColor: c => calls.push(['bg', c]),
    setTitleBarOverlay: o => calls.push(['overlay', o.color, o.symbolColor]),
  };
  bridge.applyWindowColors(win, result, true);
  assert.deepStrictEqual(calls, [['bg', '#eceef2'], ['overlay', '#eceef2', '#1d1d1f']]);
});

test('typed values survive a render whose markup for the control is unchanged', () => {
  const p = makePage();
  const html = n => `<input id="q" value="x"><textarea id="t">body</textarea><p>${n}</p>`;
  p.render({ body_html: html(1) });
  const [input, area] = p.app.childNodes;
  input.value = 'typed';
  area.value = 'draft';
  p.render({ body_html: html(2) });
  assert.strictEqual(input.value, 'typed');
  assert.strictEqual(area.value, 'draft');
});

test('window css is preserved when omitted and removed when empty', () => {
  const script = bridge.electronWmInitScript();
  const window = {};
  const document = {
    getElementById: () => ({}), createElement: makeElement, addEventListener() {},
    head: makeElement('head'), body: makeElement('body'),
  };
  vm.runInNewContext(script, { window, document });
  const body = makeElement('div');
  body.prepend = el => body.insertBefore(el, body.firstChild);
  body.querySelector = () => body.childNodes.find(n => n.hasAttribute('data-simple-window-css')) || null;
  const wm = window.__SIMPLE_ELECTRON_WM__;
  wm._applyElectronWindowEnvelope({ css: '.a{}' }, body);
  const style = body.childNodes[0];
  style.remove = () => body.removeChild(style);
  wm._applyElectronWindowEnvelope({}, body);
  assert.strictEqual(body.childNodes[0], style);
  wm._applyElectronWindowEnvelope({ css: '' }, body);
  assert.strictEqual(body.childNodes.length, 0);
});

test('fallback colour mode follows the theme before the OS, and never throws', () => {
  const calls = [];
  const win = { setBackgroundColor: c => calls.push(c) };
  const clear = 'rgba(0, 0, 0, 0)';
  bridge.applyWindowColors(win, { background: clear, foreground: 'rgb(29, 29, 31)', dark: true }, false);
  bridge.applyWindowColors(win, { background: clear, foreground: 'rgb(238, 244, 255)', dark: false }, false);
  assert.deepStrictEqual(calls, [envelopes.neutralColors(false).background, envelopes.neutralColors(true).background]);
  bridge.applyWindowColors({ setBackgroundColor() { throw new Error('gone'); } }, { background: clear }, false);
});

test('resume finishes animations that were sought past their end', () => {
  const h = harness();
  const calls = [];
  const make = (name, playState) => ({
    playState, currentTime: 0,
    effect: { getComputedTiming: () => ({ endTime: 200 }) },
    pause() { this.playState = 'paused'; },
    play() { calls.push(name + ':play'); },
    finish() { calls.push(name + ':finish'); },
  });
  h.animations = [make('run', 'running'), make('done', 'finished')];
  h.runtime.seek(500);
  h.runtime.resume();
  assert.deepStrictEqual(calls.sort(), ['done:finish', 'run:finish']);
});

// ---- motion runtime ----

// Independent transliteration of spring_step in src/lib/common/animation/spring.spl
function splStep(c, a, dt) {
  if (a.done) return a;
  const y0 = a.x - a.to, v0 = a.v, w0 = Math.sqrt(c.stiffness / c.mass);
  const zeta = c.damping / (2 * c.mass * w0);
  let y, v;
  if (zeta < 1 - 1e-6) {
    const al = zeta * w0, wd = w0 * Math.sqrt(1 - zeta * zeta), e = Math.exp(-al * dt);
    const B = (v0 + al * y0) / wd, s = Math.sin(wd * dt), k = Math.cos(wd * dt);
    y = e * (y0 * k + B * s);
    v = e * ((B * wd - al * y0) * k - (y0 * wd + al * B) * s);
  } else if (zeta <= 1 + 1e-6) {
    const e = Math.exp(-w0 * dt), C = v0 + w0 * y0;
    y = e * (y0 + C * dt);
    v = e * (v0 - w0 * C * dt);
  } else {
    const sq = Math.sqrt(zeta * zeta - 1), r2 = -w0 * (zeta + sq), r1 = (w0 * w0) / r2;
    const c1 = (v0 - r2 * y0) / (2 * w0 * sq), c2 = y0 - c1;
    y = c1 * Math.exp(r1 * dt) + c2 * Math.exp(r2 * dt);
    v = c1 * r1 * Math.exp(r1 * dt) + c2 * r2 * Math.exp(r2 * dt);
  }
  const x = a.to + y;
  if (Math.abs(x - a.to) < 1e-5 && Math.abs(v) < 1e-5) return { to: a.to, x: a.to, v: 0, done: true };
  return { to: a.to, x, v, done: false };
}

test('closed-form spring matches the spring.spl stepper', () => {
  const spl = fs.readFileSync(path.join(ui, '../../lib/common/animation/spring.spl'), 'utf8');
  for (const [fn, key] of [['default_config', 'default'], ['smooth', 'smooth'], ['bouncy', 'bouncy'], ['stiff', 'stiff']]) {
    const m = spl.match(new RegExp(`fn ${fn}\\(\\) -> SpringConfig:\\s*SpringConfig\\(stiffness: ([\\d.]+), damping: ([\\d.]+), mass: ([\\d.]+)`));
    assert.deepStrictEqual(motion.SPRINGS[key], { stiffness: +m[1], damping: +m[2], mass: +m[3] });
  }
  for (const [key, fn] of [['liquidCrisp', 'liquid_crisp'], ['liquidMorph', 'liquid_morph'], ['liquidPress', 'liquid_press'], ['aquaStudio', 'aqua_studio'], ['reducedMotion', 'reduced_motion']]) {
    const m = spl.match(new RegExp(`fn ${fn}\\(\\) -> SpringConfig:\\s*SpringConfig\\.from_response\\(([\\d.]+), ([\\d.]+)\\)`));
    assert.deepStrictEqual(motion.SPRINGS[key], motion.springFromResponse(+m[1], +m[2]));
  }
  const configs = [motion.SPRINGS.default, motion.SPRINGS.bouncy, motion.SPRINGS.liquidMorph,
    { stiffness: 100, damping: 20, mass: 1 }, { stiffness: 100, damping: 45, mass: 2 }];
  for (const c of configs) {
    let a = { to: 100, x: 10, v: 50, done: false };
    for (let ms = 16; ms <= 3200; ms += 16) {
      a = splStep(c, a, 0.016);
      if (![16, 64, 160, 320, 640, 3200].includes(ms)) continue;
      const got = motion.springAt(c, 10, 100, 50, ms / 1000);
      assert(Math.abs(got.value - a.x) < 2e-5, `${c.damping} @${ms}: ${got.value} vs ${a.x}`);
      assert(Math.abs(got.velocity - a.v) < 2e-4, `${c.damping} v@${ms}`);
    }
  }
  assert.deepStrictEqual(motion.springAt({ stiffness: 0, damping: 1, mass: 1 }, 0, 5, 0, 0.1), { value: 5, velocity: 0, done: true });
  assert.deepStrictEqual(motion.springAt(motion.SPRINGS.default, 0, 5, 0, Infinity), { value: 5, velocity: 0, done: true });
});

function harness(reduced) {
  const h = { time: 0, frames: [], animations: [] };
  h.runtime = motion.createMotionRuntime({
    now: () => h.time,
    requestAnimationFrame: cb => h.frames.push(cb),
    matchMedia: () => ({ matches: !!reduced }),
    document: { getAnimations: () => h.animations },
  });
  h.frame = ms => { h.time += ms; const q = h.frames; h.frames = []; q.forEach(cb => cb()); };
  h.runtime.register('line', (s, t) => ({ style: { width: `${Math.min(t, s.ms)}px` }, done: t >= s.ms }));
  h.target = () => ({ style: {}, isConnected: true });
  return h;
}

test('one shared frame loop that stops when idle', () => {
  const h = harness();
  const a = h.target(), b = h.target();
  h.runtime.start('line', a, { ms: 20 });
  h.runtime.start('line', b, { ms: 50 });
  assert.strictEqual(h.frames.length, 1);
  h.frame(30);
  assert.strictEqual(a.style.width, '20px');
  assert.strictEqual(h.frames.length, 1);
  h.frame(30);
  assert.strictEqual(b.style.width, '50px');
  assert.strictEqual(h.frames.length, 0);
});

test('seek freezes effects and document animations; resume continues', () => {
  const h = harness();
  const calls = [];
  const running = { playState: 'running', currentTime: 0, pause() { this.playState = 'paused'; calls.push('pause'); }, play() { this.playState = 'running'; calls.push('play'); } };
  const paused = { playState: 'paused', currentTime: 0, pause() {}, play() { calls.push('BAD'); } };
  h.animations = [running, paused];
  const a = h.target();
  h.runtime.start('line', a, { ms: 100 });
  h.runtime.seek(40);
  assert.strictEqual(a.style.width, '40px');
  assert.strictEqual(running.currentTime, 40);
  assert.strictEqual(paused.currentTime, 40);
  h.frame(500);
  assert.strictEqual(a.style.width, '40px');
  assert.strictEqual(h.frames.length, 0);
  h.runtime.seek(100);
  h.runtime.seek(10);
  assert.strictEqual(a.style.width, '10px', 'can scrub back while frozen');
  h.runtime.resume();
  assert.deepStrictEqual(calls.filter(c => c !== 'pause'), ['play']);
  h.frame(5);
  assert.strictEqual(a.style.width, '15px');
});

test('reduced motion jumps to the end state without a loop', () => {
  const h = harness(true);
  const a = h.target();
  h.runtime.start('line', a, { ms: 100 });
  assert.strictEqual(a.style.width, '100px');
  assert.strictEqual(h.frames.length, 0);
});

test('tab-pill slide is registered and pure, in whole px on left and width', () => {
  const state = { fromL: 0, fromR: 50, toL: 120, toR: 200 };
  const h = harness();
  const at = t => h.runtime.effects['tab-pill-slide'](state, t);
  assert.deepStrictEqual(at(0).style, { left: '0px', width: '50px' });
  assert.deepStrictEqual(at(80), at(80));
  const end = at(Infinity);
  assert.deepStrictEqual(end.style, { left: '120px', width: '80px' });
  assert.strictEqual(end.done, true);
  for (const t of [33, 67, 100, 150, 200, 300, 450]) {
    assert(/^-?\d+px$/.test(at(t).style.left) && /^\d+px$/.test(at(t).style.width), `whole px at ${t}`);
  }
});

test('the tab pill starts at once: its leading edge covers half the way in 33 ms (liquid) or 67 ms (glass) and all is at rest after 450 ms', () => {
  for (const family of ['liquid', 'glass']) {
    const state = { fromL: 0, fromR: 60, toL: 300, toR: 360, family };
    const right = t => { const r = motion.tabPillSlide(state, t); return parseInt(r.style.left, 10) + parseInt(r.style.width, 10); };
    const at = family === 'glass' ? 67 : 33;
    assert(right(at) >= 60 + 150, `${family}: leading edge at ${at} ms is ${right(at)}`);
    assert.strictEqual(motion.tabPillSlide(state, 450).done, true, family);
  }
});

test('curve table reproduces the brief values at the capture timestamps', () => {
  const rows = [
    ['spring-press', 200, { 33: 0.4251, 67: 0.8171, 100: 0.9598, 150: 1.0004 }],
    ['spring-pop', 400, { 33: 0.2490, 67: 0.6424, 100: 0.9107, 150: 1.0502, 200: 1.0387, 300: 0.9981 }],
    ['spring-morph', 450, { 33: 0.1368, 67: 0.3957, 100: 0.6342, 150: 0.8761, 200: 0.9859, 300: 1.0178 }],
    ['spring-settle', 610, { 33: 0.0873, 67: 0.2628, 100: 0.4467, 150: 0.6802, 200: 0.8349, 300: 0.9718, 450: 1.0029 }],
    ['liquid-ease', 220, { 33: 0.5540, 67: 0.8373, 100: 0.9449, 150: 0.9929 }],
    ['liquid-exit', 160, { 33: 0.0995, 67: 0.3170, 100: 0.5749, 150: 0.9533 }],
    ['color-ease', 120, { 33: 0.4119, 67: 0.8522, 100: 0.9837 }],
    ['glass-ease', 160, { 33: 0.6942, 67: 0.9132, 100: 0.9758, 150: 0.9996 }],
    ['glass-exit', 90, { 33: 0.2455, 67: 0.7459 }],
    ['glass-move', 160, { 33: 0.1206, 67: 0.6647, 100: 0.9041, 150: 0.9981 }],
    ['glass-move', 240, { 33: 0.0431, 67: 0.2841, 100: 0.6606, 150: 0.9041, 200: 0.9851 }],
  ];
  for (const [name, duration, points] of rows) {
    assert.strictEqual(motion.curveAt(name, 0), 0);
    assert.strictEqual(motion.curveAt(name, 1), 1);
    for (const [ms, want] of Object.entries(points)) {
      const got = motion.curveAt(name, ms / duration);
      assert(Math.abs(got - want) < 6e-4, `${name}/${duration} @${ms}: ${got} vs ${want}`);
    }
  }
});

test('spring stop lists stay within 0.011 of the closed form they were sampled from', () => {
  for (const [name, spec] of Object.entries(motion.SPRING_SPECS)) {
    const config = motion.springFromResponse(spec.response, spec.damping);
    let worst = 0;
    for (let ms = 0; ms <= spec.duration; ms += 1) {
      const closed = motion.springAt(config, 0, 1, 0, ms / 1000).value;
      worst = Math.max(worst, Math.abs(closed - motion.curveAt(name, ms / spec.duration)));
    }
    assert(worst <= 0.0115, `${name}: ${worst}`);
    assert.strictEqual(motion.STOPS[name].length, name === 'spring-press' ? 25 : 33);
  }
});

test('liquid pill stretches (leading edge first); glass pill slides rigidly without overshoot', () => {
  const liquid = t => motion.tabPillSlide({ fromL: 0, fromR: 60, toL: 200, toR: 260, family: 'liquid' }, t);
  const glass = t => motion.tabPillSlide({ fromL: 0, fromR: 60, toL: 200, toR: 260, family: 'glass' }, t);
  assert(parseInt(liquid(100).style.width, 10) > 60, 'moving right: right edge leads, so the pill is wider mid-flight');
  const back = motion.tabPillSlide({ fromL: 200, fromR: 260, toL: 0, toR: 60, family: 'liquid' }, 100);
  assert(parseInt(back.style.width, 10) > 60 && parseInt(back.style.left, 10) < 200, 'moving left: left edge leads');
  assert.strictEqual(liquid(160).done, false, 'trailing edge runs for 200 ms');
  assert.strictEqual(liquid(200).done, true);
  // The trailing edge is past four fifths of its way after 67 ms and nearly there at 100 ms, so the pill's edge does not stand in the old label.
  assert(parseInt(liquid(67).style.left, 10) >= 160 && parseInt(liquid(100).style.left, 10) >= 190, `trailing edge at 67 and 100 ms: ${liquid(67).style.left}, ${liquid(100).style.left}`);
  for (let t = 0; t <= 200; t += 5) {
    const f = glass(t);
    assert.strictEqual(f.style.width, '60px', `glass width at ${t}`);
    assert(parseInt(f.style.left, 10) <= 200, `glass never passes its target at ${t}`);
  }
  assert.strictEqual(glass(160).done, true);
});

test('retargeting a running effect keeps position and velocity', () => {
  for (const family of ['liquid', 'glass']) {
    const h = harness();
    const pill = h.target();
    h.runtime.start('tab-pill-slide', pill, { fromL: 0, fromR: 60, toL: 300, toR: 360, family });
    h.frame(60);
    const before = h.runtime.current('tab-pill-slide', pill);
    assert(before.vR > 100, `${family}: right edge is moving (${before.vR} px/s)`);
    // Retarget back towards the start while it is still moving right.
    const next = { fromL: before.l, fromR: before.r, toL: 100, toR: 160, vL: before.vL, vR: before.vR, family };
    h.runtime.start('tab-pill-slide', pill, next);
    const at0 = motion.tabPillSlide(next, 0).carry;
    // Measured over a tenth of a millisecond: the liquid trailing edge is a stiff spring (response 150 ms) that takes
    // about 350 px/s off in one millisecond when its target is 200 px behind it. The speed at the hand-over is what is tested.
    const at1 = motion.tabPillSlide(next, 0.1).carry;
    const speed = (at1.r - at0.r) * 10000;
    assert(Math.abs(speed - before.vR) < Math.abs(before.vR) * 0.12 + 5, `${family}: velocity carried (${speed} vs ${before.vR})`);
    assert(at1.r > at0.r, `${family}: it keeps moving right for a moment even though the new target is to the left`);
    // And it still arrives.
    assert.deepStrictEqual(motion.tabPillSlide(next, Infinity).style, { left: '100px', width: '60px' });
    let done = false;
    for (let t = 0; t <= 3000 && !done; t += 8) done = motion.tabPillSlide(next, t).done;
    assert(done, `${family}: retargeted effect settles`);
  }
  // At rest there is nothing to carry.
  const h = harness();
  assert.strictEqual(h.runtime.current('tab-pill-slide', h.target()), null);
});

test('a glass retarget cannot overshoot, whatever speed it enters with', () => {
  const spec = { curve: 'glass-move', duration: 160 };
  for (const v0 of [200, 2000, 20000, -500]) {
    let max = -Infinity;
    for (let t = 0; t <= 600; t += 2) max = Math.max(max, motion.trackAt(spec, 0, 100, v0, t).value);
    assert(max <= 100 + 1e-6, `v0=${v0}: peak ${max}`);
    assert.strictEqual(motion.trackAt(spec, 0, 100, v0, 600).done, true);
  }
});

test('a glass retarget is symmetric, also onto its current position', () => {
  const spec = { curve: 'glass-move', duration: 160 };
  for (const v0 of [800, -800]) {
    for (let t = 0; t <= 600; t += 4) {
      assert(Math.abs(motion.trackAt(spec, 100, 100, v0, t).value - 100) < 1e-9, `v0=${v0} leaves the target at ${t}`);
      // Mirrored start, target and speed give the mirrored path.
      for (const from of [0, 60, 100, 100.4, 180]) {
        const a = motion.trackAt(spec, from, 100, v0, t).value - 100;
        const b = motion.trackAt(spec, 200 - from, 100, -v0, t).value - 100;
        assert(Math.abs(a + b) < 1e-9, `from ${from}, v0=${v0} at ${t}: ${a} and ${b}`);
      }
    }
  }
});

test('whole pixels round half away from zero', () => {
  assert.deepStrictEqual([0.4, 0.5, 1.7, 2.5, -0.5, -1.4, -1.5].map(motion.quant.px).map(v => v + 0), [0, 1, 2, 3, -1, -1, -2]);
});

function rootHarness(attrs, reducedMedia) {
  const h = { time: 0, frames: [] };
  h.runtime = motion.createMotionRuntime({
    now: () => h.time,
    requestAnimationFrame: cb => h.frames.push(cb),
    matchMedia: () => ({ matches: !!reducedMedia }),
    document: { getAnimations: () => [], documentElement: { getAttribute: n => (n in attrs ? attrs[n] : null) } },
  });
  return h;
}

test('runtime reads motion, driver, fx and family from the root attributes', () => {
  const dflt = rootHarness({}).runtime;
  assert.deepStrictEqual([dflt.motion, dflt.driver, dflt.fx, dflt.family], ['standard', 'css', 'parity', 'liquid']);
  const glass = rootHarness({ 'data-wm-theme': 'glass_light', 'data-wm-motion-driver': 'js', 'data-wm-fx': 'full', 'data-wm-motion': 'off' }).runtime;
  assert.deepStrictEqual([glass.motion, glass.driver, glass.fx, glass.family], ['off', 'js', 'full', 'glass']);
  assert.strictEqual(rootHarness({ 'data-wm-motion': 'reduced' }).runtime.motion, 'reduced');
  assert.strictEqual(rootHarness({}, true).runtime.motion, 'reduced', 'media query still counts');
  // The attribute alone makes effects jump to their end state.
  const h = rootHarness({ 'data-wm-motion': 'reduced' });
  const pill = { style: {}, isConnected: true };
  h.runtime.start('tab-pill-slide', pill, { fromL: 0, fromR: 10, toL: 50, toR: 80 });
  assert.deepStrictEqual(pill.style, { left: '50px', width: '30px' });
  assert.strictEqual(h.frames.length, 0);
});

test('effect table: quantised values, reduced and off modes', () => {
  const open100 = motion.effectAt('liquid', 'window-open', 100, 'standard');
  // spring-morph at 100/450 = 0.6342 of the way: scale to 0.001, translate to whole px. Opacity has its own, shorter track
  // (30 % of the time in liquid, 60 % in glass), so the surface is opaque while it still moves.
  // At 100 of its 135 ms the opacity track is past 1 by the spring's overshoot; a page clamps opacity to 1.
  assert.deepStrictEqual(open100.values, { opacity: 1, scale: 0.985, translateY: 3 });
  assert.strictEqual(motion.effectAt('liquid', 'window-open', 0, 'standard').values.opacity, 1, 'a window does not fade in');
  assert.strictEqual(motion.effectAt('glass', 'dialog-in', 0, 'standard').values.opacity, 1, 'a dialog does not fade in');
  assert.strictEqual(motion.effectAt('liquid', 'popup-in', 0, 'standard').values.opacity, 1, 'a liquid menu does not fade in');
  assert.strictEqual(motion.effectAt('glass', 'popup-in', 0, 'standard').values.opacity, 0, 'a glass menu fades in for 90 ms');
  assert.strictEqual(motion.effectAt('liquid', 'window-open', 135, 'standard').values.opacity, 1);
  assert.strictEqual(motion.effectAt('liquid', 'dialog-in', 135, 'standard').values.opacity, 1);
  assert.strictEqual(motion.effectAt('liquid', 'toast-in', 135, 'standard').values.opacity, 1);
  assert.strictEqual(motion.effectAt('glass', 'window-open', 96, 'standard').values.opacity, 1);
  assert(motion.effectAt('glass', 'window-open', 96, 'standard').values.scale < 1);
  // A press answers within 80 ms, and the focus ring has no fade-in.
  assert.strictEqual(motion.effectAt('liquid', 'press', 80, 'standard').done, true);
  assert.deepStrictEqual(motion.effectAt('liquid', 'focus-ring', 1, 'standard').values, { ringSpread: 4, ringAlpha: 1 });
  assert.deepStrictEqual(motion.effectAt('glass', 'focus-ring', 1, 'standard').values, { ringAlpha: 1 });
  assert.strictEqual(open100.done, false);
  assert.deepStrictEqual(motion.effectAt('liquid', 'window-open', 450, 'standard'), { values: { opacity: 1, scale: 1, translateY: 0 }, done: true, end: 450 });
  assert.deepStrictEqual(motion.effectAt('glass', 'window-open', 0, 'standard').values, { opacity: 1, scale: 0.98, translateY: 6 });
  assert.strictEqual(motion.effectAt('glass', 'window-close', 0, 'standard').values.scale, undefined, 'glass close has no transform track');
  // Reduced: geometry is final at t = 0. A window does not fade in any more, so its opacity is 1 throughout; a toast still fades.
  assert.deepStrictEqual(motion.effectAt('liquid', 'window-open', 0, 'reduced').values, { opacity: 1, scale: 1, translateY: 0 });
  assert.strictEqual(motion.effectAt('glass', 'toast-in', 40, 'reduced').values.opacity, 0.5);
  assert.deepStrictEqual(motion.effectAt('liquid', 'window-open', 40, 'reduced').values, { opacity: 1, scale: 1, translateY: 0 });
  assert.deepStrictEqual(motion.effectAt('liquid', 'window-open', 80, 'reduced'), { values: { opacity: 1, scale: 1, translateY: 0 }, done: true, end: 80 });
  assert.deepStrictEqual(motion.effectAt('liquid', 'window-open', 0, 'off'), { values: { opacity: 1, scale: 1, translateY: 0 }, done: true, end: 0 });
  // The tooltip waits 400 ms.
  assert.strictEqual(motion.effectAt('liquid', 'tooltip-in', 399, 'standard').values.opacity, 0);
  assert.strictEqual(motion.effectAt('liquid', 'tooltip-in', 520, 'standard').values.opacity, 1);
  assert.strictEqual(motion.effectAt('liquid', 'no-such-effect', 0, 'standard'), null);
  // Every track names a curve the table knows.
  for (const fam of Object.values(motion.EFFECTS)) for (const tracks of Object.values(fam)) for (const tr of tracks) {
    assert(motion.STOPS[tr[3]] || motion.BEZIERS[tr[3]], `unknown curve ${tr[3]}`);
  }
  assert.deepStrictEqual([1, 2, 11, 40].map(i => motion.staggerDelay('liquid', i)), [0, 24, 240, 240]);
  assert.deepStrictEqual([1, 2, 11, 40].map(i => motion.staggerDelay('glass', i)), [0, 16, 160, 160]);
});

test('the effect table has the values of the theme keyframes', () => {
  const from = (family, name) => { const r = motion.effectAt(family, name, 0, 'standard'); return Object.assign({ end: r.end }, r.values); };
  assert.deepStrictEqual(from('liquid', 'window-open'), { end: 450, opacity: 1, scale: 0.96, translateY: 8 });
  assert.deepStrictEqual(from('liquid', 'dialog-in'), { end: 450, opacity: 1, scale: 0.97, translateY: 6 });
  assert.deepStrictEqual(from('liquid', 'check-in'), { end: 400, opacity: 0, scale: 0.8 });
  assert.deepStrictEqual(from('liquid', 'toast-in'), { end: 450, opacity: 0, translateY: 10, scale: 0.98 });
  assert.deepStrictEqual(from('liquid', 'pulse-ring'), { end: 300, ringSpread: 0, ringAlpha: 0.4 });
  assert.deepStrictEqual([from('liquid', 'scrim-out'), from('glass', 'scrim-out')], [{ end: 160, opacity: 1 }, { end: 90, opacity: 1 }]);
  assert.deepStrictEqual(from('glass', 'window-open'), { end: 160, opacity: 1, scale: 0.98, translateY: 6 });
  assert(!('glare-sweep' in motion.EFFECTS.glass));
});

test('scroll fade, scrollbar thumb and toast timer are functions of their inputs only', () => {
  assert.deepStrictEqual(motion.scrollFadeAt(0, 300), { top: 0, bottom: 1 });
  assert.deepStrictEqual(motion.scrollFadeAt(8, 300), { top: 0.5, bottom: 1 });
  assert.deepStrictEqual(motion.scrollFadeAt(296, 300), { top: 1, bottom: 0.25 });
  assert.deepStrictEqual(motion.scrollFadeAt(300, 300), { top: 1, bottom: 0 });
  assert.strictEqual(motion.scrollThumbAt(0, false), 0.6);
  assert.strictEqual(motion.scrollThumbAt(800, false), 0.6);
  assert.strictEqual(motion.scrollThumbAt(1020, false), 0);
  assert(motion.scrollThumbAt(900, false) > 0 && motion.scrollThumbAt(900, false) < 0.6);
  assert.strictEqual(motion.scrollThumbAt(5000, true), 0.6, 'reduced motion keeps the thumb visible');
  assert.deepStrictEqual(motion.toastTimer({ lifetime: 5000 }, 0), { style: { transform: 'scaleX(1)' }, done: false });
  assert.deepStrictEqual(motion.toastTimer({ lifetime: 5000 }, 2500), { style: { transform: 'scaleX(0.5)' }, done: false });
  assert.deepStrictEqual(motion.toastTimer({ lifetime: 5000 }, 5000), { style: { transform: 'scaleX(0)' }, done: true });
});

test('motion driver and fx are root attributes a render may set', () => {
  for (const name of ['data-wm-motion', 'data-wm-transparency', 'data-wm-contrast', 'data-wm-fx', 'data-wm-motion-driver', 'data-wm-theme']) {
    assert(envelopes.ROOT_ATTR_NAMES.includes(name), name);
  }
});

let failed = 0;
for (const [name, fn] of tests) {
  try { fn(); console.log('ok -', name); }
  catch (e) { failed += 1; console.log('FAIL -', name, '\n   ', e.message.split('\n').slice(0, 4).join('\n    ')); }
}
console.log(`${tests.length - failed}/${tests.length} passed`);
process.exit(failed ? 1 : 0);
