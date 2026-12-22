// DOM morph, root_attrs, window colours and motion runtime of the Electron bridge.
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
    createElement: makeElement,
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

test('untouched nodes keep identity, focus and scroll across renders', () => {
  const p = makePage();
  const first = '<div id="list"><p>a</p></div><input id="q" value="hi"><span>one</span>';
  p.render({ body_html: first });
  const [list, input, span] = p.app.childNodes;
  const para = list.childNodes[0];
  const text = para.childNodes[0];
  list.scrollTop = 40;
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
  assert.strictEqual(list.scrollTop, 40);
  assert.strictEqual(p.document.activeElement, input);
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
  const source = fs.readFileSync(path.join(ui, 'bridge.js'), 'utf8');
  assert(!source.includes('#0b0d10'));
  assert(!source.includes('rgba(255,255,255,.12)'));
});

test('MDI window script defines the envelope applier it calls and morphs bodies', () => {
  const script = bridge.electronWmInitScript();
  assert(script.includes('_applyElectronWindowEnvelope: function'));
  assert(!script.includes('body.innerHTML = msg.html'));
  new vm.Script(script);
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
    getElementById: () => ({}), createElement: makeElement,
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

test('tab-pill slide is registered and pure', () => {
  const state = { fromX: 0, fromW: 50, toX: 120, toW: 80 };
  const h = harness();
  const at = t => h.runtime.effects['tab-pill-slide'](state, t);
  assert.deepStrictEqual(at(0).style, { transform: 'translateX(0px)', width: '50px' });
  assert.deepStrictEqual(at(80), at(80));
  assert.deepStrictEqual(at(Infinity), { style: { transform: 'translateX(120px)', width: '80px' }, done: true });
});

let failed = 0;
for (const [name, fn] of tests) {
  try { fn(); console.log('ok -', name); }
  catch (e) { failed += 1; console.log('FAIL -', name, '\n   ', e.message.split('\n').slice(0, 4).join('\n    ')); }
}
console.log(`${tests.length - failed}/${tests.length} passed`);
process.exit(failed ? 1 : 0);
