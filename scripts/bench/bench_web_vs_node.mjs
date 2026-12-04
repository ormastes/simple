#!/usr/bin/env node
// Matched head-to-head benchmark runner comparing Simple Web JS + Page-Simple
// engines (reusing test/05_perf/web/web_script_engines_jir_bench.spl and
// scripts/bench/bench_web_scripts.spl stepCalc) against Node.js (V8 direct + vm).
//
// Usage:
//   node scripts/bench/bench_web_vs_node.mjs [--reps=3] [--node-only]
//        [--simple-bin=D:\t\cargo-target-perf-20261204\release\simple.exe]
//        [--simple-lib=D:/t/wt-sess-web-vs-node/src]

import { spawnSync } from 'node:child_process';
import vm from 'node:vm';

const args = process.argv.slice(2);
let reps = 3;
let nodeOnly = false;
let simpleBin = process.env.SIMPLE_BIN || 'D:\\t\\cargo-target-perf-20261204\\release\\simple.exe';
let simpleLib = process.env.SIMPLE_LIB || 'D:/t/wt-sess-web-vs-node/src';
let benchFile = 'test/05_perf/web/web_script_engines_jir_bench.spl';

for (const a of args) {
  if (a.startsWith('--reps=')) reps = Math.max(1, parseInt(a.slice(7), 10) || 3);
  else if (a === '--node-only') nodeOnly = true;
  else if (a.startsWith('--simple-bin=')) simpleBin = a.slice(13);
  else if (a.startsWith('--simple-lib=')) simpleLib = a.slice(13);
  else if (a.startsWith('--bench-file=')) benchFile = a.slice(13);
}

const JS_WORKLOADS = [
  {
    name: 'loop200k',
    setup: 'function loop200k() { var s = 0; for (var i = 0; i < 200000; i = i + 1) { s = s + i; } return s; }',
    call: "var r = '' + loop200k();",
    directExpr: 'loop200k()',
    expected: '19999900000',
  },
  {
    name: 'call50k',
    setup: 'function step(x) { return x + 1; } function call50k() { var s = 0; for (var i = 0; i < 50000; i = i + 1) { s = step(s); } return s; }',
    call: "var r = '' + call50k();",
    directExpr: 'call50k()',
    expected: '50000',
  },
  {
    name: 'fib20',
    setup: 'function fib(n) { if (n <= 1) { return n; } return fib(n - 1) + fib(n - 2); }',
    call: "var r = '' + fib(20);",
    directExpr: 'fib(20)',
    expected: '6765',
  },
  {
    name: 'fib35',
    setup: 'function fib(n) { if (n <= 1) { return n; } return fib(n - 1) + fib(n - 2); }',
    call: "var r = '' + fib(35);",
    directExpr: 'fib(35)',
    expected: '9227465',
  },
  {
    name: 'b1_4000',
    setup: 'function b1(n) { var s = 0; var i = 0; while (i < n) { s = s + (i * 3 + 1) % 7; i = i + 1; } return s; }',
    call: "var r = '' + b1(4000);",
    directExpr: 'b1(4000)',
    expected: '11996',
  },
  {
    name: 'id200k',
    setup: 'function id(x) { return x; } function run() { var s = 0; for (var i = 0; i < 200000; i = i + 1) { s = s + id(i); } return s; }',
    call: "var r = '' + run();",
    directExpr: 'run()',
    expected: '19999900000',
  },
  {
    name: 'new20k',
    setup: 'function Pair(x, y) { this.x = x; this.y = y; } function run() { var s = 0; for (var i = 0; i < 20000; i = i + 1) { var p = new Pair(i, i + 1); s = s + p.x + p.y; } return s; }',
    call: "var r = '' + run();",
    directExpr: 'run()',
    expected: '400000000',
  },
  {
    name: 'pair20k_mono',
    setup: 'function Pair(x, y) { this.x = x; this.y = y; } function runPair() { var s = 0; for (var i = 0; i < 20000; i = i + 1) { var p = new Pair(i, i + 1); s = s + p.x + p.y; } return s; }',
    call: "var r = '' + runPair();",
    directExpr: 'runPair()',
    expected: '400000000',
  },
  {
    name: 'poly4_20k',
    setup: 'function readX(o) { return o.x; } function runPoly() { var a = [ { x: 1 }, { a: 1, x: 2 }, { b: 1, c: 2, x: 3 }, { d: 1, e: 2, f: 3, x: 4 } ]; var s = 0; for (var i = 0; i < 20000; i = i + 1) { s = s + readX(a[i & 3]); } return s; }',
    call: "var r = '' + runPoly();",
    directExpr: 'runPoly()',
    expected: '50000',
  },
  {
    name: 'stepCalc_4x25',
    setup:
      'function stepCalc(seed, n) { ' +
      'var acc = 0; var arr = []; ' +
      'for (var i = 0; i < n; i++) { ' +
      'var v = (i * 3 + seed) % 17; ' +
      'if (v > 5) { acc += v * 2 - 1; } else { acc += v + 1; } ' +
      'arr.push(v); } ' +
      "var obj = { total: acc, tag: 'ok-' + String(arr.length) }; " +
      "return obj.tag + ':' + String(obj.total); }",
    call: "var res = ''; for (var k = 0; k < 4; k++) { res = stepCalc(k + 1, 25); } var r = res;",
    directExpr: "(() => { var res = ''; for (var k = 0; k < 4; k++) { res = stepCalc(k + 1, 25); } return res; })()",
    expected: null,
  },
];

function nowUs() {
  return Number(process.hrtime.bigint()) / 1000.0;
}

function median(arr) {
  const s = [...arr].sort((a, b) => a - b);
  return s[Math.floor(s.length / 2)];
}

function benchNodeWorkload(w, nReps) {
  const vmColdUs = [];
  const vmWarmUs = [];
  const dirUs = [];
  let vmOut = '';
  let dirOut = '';

  const fullCode = `${w.setup} ${w.call}`;
  const dirFn = new Function(`${w.setup} return function() { return '' + (${w.directExpr}); };`)();
  dirFn();

  for (let r = 0; r < nReps; r++) {
    const ctxCold = vm.createContext({});
    const t0 = nowUs();
    vm.runInContext(fullCode, ctxCold);
    vmColdUs.push(nowUs() - t0);
    vmOut = String(ctxCold.r);

    const ctxWarm = vm.createContext({});
    vm.runInContext(w.setup, ctxWarm);
    vm.runInContext(w.call, ctxWarm);
    const t1 = nowUs();
    vm.runInContext(w.call, ctxWarm);
    vmWarmUs.push(nowUs() - t1);

    const t2 = nowUs();
    dirOut = dirFn();
    dirUs.push(nowUs() - t2);
  }

  return {
    name: w.name,
    out: dirOut || vmOut,
    ok: w.expected === null || (vmOut === w.expected && dirOut === w.expected),
    vmCold: median(vmColdUs),
    vmWarm: median(vmWarmUs),
    directWarm: median(dirUs),
  };
}

function runSimpleBench(nReps) {
  const byKey = new Map();
  for (let r = 0; r < nReps; r++) {
    const res = spawnSync(simpleBin, ['run', benchFile], {
      env: { ...process.env, SIMPLE_LIB: simpleLib, SIMPLE_EXECUTION_MODE: 'interpret' },
      encoding: 'utf8',
      maxBuffer: 16 * 1024 * 1024,
    });
    if (res.status !== 0) {
      console.error(`Simple bench rep ${r + 1} exited with ${res.status}`);
      if (res.stderr) console.error(res.stderr.slice(-1000));
    }
    const lines = `${res.stdout || ''}\n${res.stderr || ''}`.split(/\r?\n/);
    for (const line of lines) {
      if (!line.startsWith('BENCH|')) continue;
      const parts = line.split('|');
      if (parts.length < 7) continue;
      const [_, lang, tier, name, phase, dtStr, out] = parts;
      const dt = Number(dtStr);
      if (!Number.isFinite(dt) || dt < 0) continue;
      const isBaseline = tier === 'bc_interp' || tier === 'ast_eval';
      const key = isBaseline ? `base|${lang}|${name}|${phase}` : `${lang}|${name}|${phase}`;
      if (!byKey.has(key)) byKey.set(key, { lang, tier, name, phase, dts: [], out, extra: parts.slice(7).join('|') });
      const rec = byKey.get(key);
      rec.tier = tier;
      rec.out = out;
      rec.dts.push(dt);
    }
  }
  return byKey;
}

const nodeResults = new Map();
for (const w of JS_WORKLOADS) {
  const r = benchNodeWorkload(w, Math.max(reps, 5));
  nodeResults.set(w.name, r);
  console.log(
    `NODE|v=${process.version}|${r.name}|ok=${r.ok}|vm_cold_us=${r.vmCold.toFixed(1)}|vm_warm_us=${r.vmWarm.toFixed(1)}|direct_warm_us=${r.directWarm.toFixed(1)}|out=${r.out}`,
  );
}

if (!nodeOnly) {
  const simpleMap = runSimpleBench(reps);
  console.log('\n=== MATCHED SIMPLE vs NODE.JS COMPARISON (median us, reps=' + reps + ') ===');
  for (const w of JS_WORKLOADS) {
    const nr = nodeResults.get(w.name);
    const sCold = simpleMap.get(`js|${w.name}|cold`);
    const sWarm = simpleMap.get(`js|${w.name}|warm`);
    const ssCold = simpleMap.get(`ss|${w.name}|cold`);
    const ssWarm = simpleMap.get(`ss|${w.name}|warm`);
    if (!sCold && !sWarm && !ssCold && !ssWarm) continue;
    const scMed = sCold ? median(sCold.dts) : null;
    const swMed = sWarm ? median(sWarm.dts) : null;
    const ssColdMed = ssCold ? median(ssCold.dts) : null;
    const ssWarmMed = ssWarm ? median(ssWarm.dts) : null;
    const ssVal = ssWarmMed !== null ? ssWarmMed : ssColdMed;
    const ratioVmWarm = swMed !== null ? (swMed / nr.vmWarm).toFixed(2) + 'x' : (scMed !== null ? (scMed / nr.vmCold).toFixed(2) + 'x(c)' : '-');
    const ratioDir = swMed !== null ? (swMed / nr.directWarm).toFixed(2) + 'x' : (scMed !== null ? (scMed / nr.directWarm).toFixed(2) + 'x(c)' : '-');
    console.log(
      `COMPARE|${w.name}|js_tier=${(sWarm || sCold)?.tier || '-'}|js_cold_us=${scMed ?? '-'}|js_warm_us=${swMed ?? '-'}|node_vm_cold_us=${nr.vmCold.toFixed(1)}|node_vm_warm_us=${nr.vmWarm.toFixed(1)}|node_direct_us=${nr.directWarm.toFixed(1)}|js_vs_node_vm=${ratioVmWarm}|js_vs_node_dir=${ratioDir}|ss_tier=${(ssWarm || ssCold)?.tier || '-'}|ss_us=${ssVal ?? '-'}`,
    );
  }
}
