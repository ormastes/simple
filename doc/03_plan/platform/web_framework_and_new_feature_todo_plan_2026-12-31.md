# Web Framework Support and New-Feature TODO Plan (2026-12-31)

- **Target:** `release/1.0.0`. Base `438339c7c6`.
- **Scope:** the 29 open TODOs that build something new. Bug fixes, performance, cleanup and verification TODOs are out of scope.
- **Main track:** the Simple browser runs React, Preact, jQuery, Vue and Alpine with their full public feature set (TODO 709).
- **Order:** P3, then P2, then P1. The web track starts at once and runs beside it, because most web TODOs share one foundation.
- **Status:** plan only. Nothing here is implemented by this document.

Binding designs: `doc/05_design/ui/web/simple_web_shared_execution.md` (D01 to D14), `doc/05_design/ui/web/simple_page_script_shared_execution.md`, `doc/05_design/lib/js_engine/js_engine_execution_perf_roadmap.md`. Wider conformance: `doc/03_plan/platform/chrome_modern_web_platform_compat_plan.md`.

## 1. Rules

1. **Fix the platform, not the library.** Implement the ECMAScript or DOM behavior a library needs. No check for a library name, version or exact source text (D14).
2. **Unmodified upstream builds.** Fixtures stay byte-identical to the npm package, with version and license in `test/fixtures/js/libs/LICENSES.md`.
3. **"Supported" means executed.** A feature counts only when a spec ran it and matched the value Chrome gives. Typeof checks and a successful load do not count.
4. **One DOM owner.** New DOM operations go through `script/dom_capability.spl` (S2, D08), not a fourth binding surface.
5. **No panic on page input.** An unsupported construct is a JavaScript error, never the end of the host process.
6. An in-development example moves to the sanity spec when it passes. It is never weakened or deleted.

## 2. Where it stands

| Library | Fixture | Works, by the TODO record | Not working or not tested |
|---|---|---|---|
| React | 18.3.1 | `React.createElement` | `ReactDOM` render untested |
| Preact | 10.29.8 | loads | render cannot find its mount node |
| jQuery | 3.8.0 | - | load fails reading `toString` |
| Vue | 3.5.46 (global build) | loads | mount untested |
| Alpine | 3.17.5 | - | load fails: `undefined is not a constructor`; needs `queueMicrotask` |
| Chart.js | 4.6.2 | `Chart.register` | `new Chart(canvas)` |

These rows come from TODO 709 and 710 and date from 2026-12-19 or earlier. They may predate DOM fixes that landed up to that date (TODO 714, PR #18639), so F0 measures them again before any fix.

Seen on 2026-12-31 (Rust seed of `be92862981`, sources of this base): the second BrowserSession that opens a page and runs a script in one process ends the process with `invalid pattern: match expression exhausted`. This happened in 7 of 7 runs, whichever API the script asked for. Cause not known: the engine was partly demoted to the seed interpreter, and the probe program itself has not been ruled out. This is the first F0 item.

## 3. Web track

### F0. Measure (first, blocks the rest)

- Find the cause of the second-session panic above, in the engine or in the probe program, and fix it.
- Run every `js/libs/*_in_development_spec.spl` and `web_platform/effects/gui_effects_in_development_spec.spl`; record result, time and memory.
- Add a platform probe spec: one example per API in section 3.2, expected values from Chrome.
- Make one library load cheap enough to iterate on. BrowserSession compiles 815 modules today (TODO 710 note).

Exit: a table of pass, fail and crash for each API and library, committed with its seed and source commits.

### 3.1 Foundation lanes

| Lane | Builds | Needed by |
|---|---|---|
| F1 Language | full `Proxy` and `Reflect` traps with receivers, `Symbol` protocols, generators, async functions, classes with private fields, `Function` and `AsyncFunction` constructors, `with`, regular expression flags and groups | Vue and Alpine reactivity and expressions; all minified builds |
| F2 DOM tree | node identity and own properties on nodes, fragments, comments, `createElementNS` and SVG, `<template>.content`, `cloneNode`, `insertBefore`, tree walker, `innerHTML` in every context, live attributes | all five |
| F3 Events | capture, target and bubble phases, options, delegation at the root, `CustomEvent`, `composedPath`, input, keyboard, mouse, pointer, focus and form events, controlled `value` and `checked` accessors | React synthetic events, `v-model`, `x-model`, jQuery `.on` |
| F4 Scheduling | `queueMicrotask`, `MessageChannel`, `requestAnimationFrame`, timers, `MutationObserver` with correct order | React scheduler, Vue `nextTick`, Alpine start |
| F5 Style and layout | `getComputedStyle`, real `getBoundingClientRect`, offsets, CSS variables from script, transitions, keyframes and their events (TODO 713, 715) | Vue and Alpine transitions, jQuery effects |
| F6 Host services | `fetch`, `XMLHttpRequest`, `AbortController`, `history`, storage, `FormData`, `matchMedia`, resize and intersection observers | jQuery AJAX, routers, plugins |
| F7 Canvas 2D | paths, text metrics, transforms, state stack, gradients, clipping (TODO 710) | Chart.js |
| F8 Modules and components | ES modules, import maps, dynamic import, custom elements, shadow DOM, slots | ES module builds, web components |

F1 to F4 run in parallel after F0. F5 to F8 follow their first consumer.

### 3.2 First platform probe list

Node identity, own properties on nodes, `createElementNS`, `createDocumentFragment`, `createComment`, `template.content`, `cloneNode`, `insertBefore`, `compareDocumentPosition`, event phases, `CustomEvent.detail`, `HTMLInputElement.prototype.value` descriptor, `MutationObserver.takeRecords`, `MessageChannel`, `queueMicrotask`, `requestAnimationFrame`, `getComputedStyle`, `Proxy` get, set, has, `ownKeys` and `deleteProperty`, `Proxy` over an array, `Reflect.get` with a receiver, `Symbol.iterator`, `Symbol.toPrimitive`, generators, async functions, private fields, `new Function`, `with`, named groups, lookbehind, sticky flag, tagged templates, canvas `getContext('2d')`, `XMLHttpRequest`, `customElements`, `attachShadow`.

### 3.3 Library feature gates

Each row is one spec group per library. All examples must match Chrome.

| Step | Library | Feature groups for "all features" |
|---|---|---|
| L1 | Preact | render and diff, keyed lists, hooks, context, refs, fragments, error boundaries, `hydrate`, compat layer |
| L2 | jQuery | selectors, traversal, manipulation, attributes and CSS, event delegation, Deferred, AJAX, effects and queue, forms, plugins |
| L3 | React | `createRoot`, all hooks, context, refs, portals, error boundaries, Suspense and `lazy`, transitions, synthetic events, controlled forms, SVG, hydration, StrictMode |
| L4 | Vue | runtime template compiler, all built-in directives and modifiers, `ref`, `reactive`, `computed` and `watch`, options and composition APIs, props, emits, slots, provide and inject, `Transition`, `TransitionGroup`, `KeepAlive`, `Teleport`, `Suspense`, async components, custom directives, plugins |
| L5 | Alpine | every core directive and magic, `Alpine.data`, `store` and `bind`, transitions, teleport, plugins |
| L6 | Chart.js (TODO 710) | every built-in chart type, scales, legend, tooltip, animation, resize |

After the groups pass, run the library's own upstream test suite where its license and runner allow it. Publish the counts and list every excluded test with a reason.

**Library completion gate:** all feature groups pass; an interactive sample page (input, list update, async load, navigation) renders like Chrome; repeated mount and unmount does not grow memory; no page input ends the process. Run on the seed for development; the TODO closes only on the producer its record requires.

**Later candidates, not in TODO 709:** Vue Router and Pinia, React Router and Redux, React 19, Svelte, Solid, Lit, Angular, htmx, Bootstrap. Each needs its own TODO and license check.

## 4. All 29 TODOs in order

### Wave P3

| TODO | Feature | Lane | First deliverable | Depends on |
|---|---|---|---|---|
| 710 | Chart.js on canvas | F7, L6 | bar chart example matches Chrome | F0, F2; 585 for the native run |
| 323 | Chromium-style compositor | web | one consumer for the layer tree and tile manager | F5 |
| 1422 | Theme catalog loading | UI | snapshot lookup and refusal of invalid packages | owner policy decision |
| 48 | Lambda parameter defaults | compiler | parser and lowering in seed and pure Simple | - |
| 1191 | `stream` slot in kernel launch | compiler | clear the Stage 2 HIR failure | rebuilt Stage 2 |
| 171 | Environment variants in the frontend | compiler | result-returning parse API | 725 (admitted Stage 4 CLI) |
| 1314 | Timed trash collection in the build cache | build | per-entry expiry with a 60-minute grace landed in PR #18768; next, the open CSG gaps that keep authoritative reader-pin deletion off | - |
| 990 | Hot swap state migration | loader | ABI-change hook and a thread stress spec | - |
| 1377 | QUIC and HTTP/3 | network | negotiated HTTP/3 exchange on one host | - |
| 973 | Secure host identity | library | keyring stores for Windows and macOS | those hosts for proof |
| 472 | Container backends | OS | Linux backend, then FreeBSD | 374; Linux Podman and FreeBSD bootstrap legs (former TODO 368, 319) |
| 188 | GPU proxy storage | GPU | storage slice on a real GPU | NVIDIA host, deployed pure-Simple binary |
| 335 | Live capture for domain evidence | testing | GUI capture adapter first | - |
| 0 | RISC-V feature detection | runtime | `rt_riscv_hwprobe` and QEMU check | - |

### Wave P2

| TODO | Feature | Lane | First deliverable | Depends on |
|---|---|---|---|---|
| **709** | **React, Preact, jQuery, Vue, Alpine** | **F1 to F6, L1 to L5** | **starts now, beside wave P3** | **F0** |
| 713 | GUI effects to match Chrome | F5 | transitions and keyframes from script | 715; 585 for the native run |
| 793 | Incident report server and GitHub worker | app | worker that drains `OutboxStoreV1` | - |
| 1213 | Interpret-cache writer | loader | one shipped command writes an admitted row | an admitted SMF that executes on the deployed binary |
| 1263 | Plugin host identity and rank | compiler | staging supplies identity; arena enforces the exit seal | - |
| 804 | Pure-Simple linker in phase 7 | linker | relink compared with lld | Phase 4 binary |
| 661 | Shared tiered JIT manager | JIT | `ProfileKey` counters | 583 |
| 665 | WASM linear memory in JIR | JIT | bounds-checked load and store | 588 |
| 584 | Native tier for JS and WASM | JIT | compile service with guard exits | 661 |
| 585 | JIT in the pure-Simple binary | JIT | sandbox externs and a non-JIT fallback | - |

### Wave P1

| TODO | Feature | Lane | First deliverable | Depends on |
|---|---|---|---|---|
| 1604 | Web/GUI waves 2 and 3 | UI | see `doc/03_plan/ui/web_gui_theme_carbon_plan_2026-12-26.md` | old branches, or owner approval to rewrite |
| 1605 | Theme, renderer and WM parity | UI | same plan, wave 4 | same |
| 361 | Signed local build evidence in CI | CI | protected collector with remote fallback | - |
| 366 | Two-worker parallel builds | build | worker transport | two Linux workers |
| 374 | FreeBSD jail containers | OS | create, run, exit and destroy with true exit codes | `ocijail` or `podman`, FreeBSD Simple binary |

P1 is last because the owner asked for P3 to P1. Its external inputs should be requested now, so that they are ready.

## 5. Lanes and landing

- At most nine agents at once, one worktree each; the bug lanes of 2026-12-31 have priority until they finish.
- First four lanes: F0; TODO 48; TODO 1314; TODO 793. After F0: F1 to F4, one agent each.
- F1 and F2 both change `js/engine` and `browser_session.spl`. Land small PRs and rebase daily.
- Each PR: a reproducer or feature spec, a prevention spec, local gates, an independent review, and the required check green on the head.
- Closing a TODO follows `doc/07_guide/infra/tracking/tracking_acceptance_policy.md`.

## 6. Owner decisions

1. 1604 and 1605: supply the old Windows disk, or approve the clean-room rewrite (Path B1).
2. 1422: the theme catalog policy.
3. Which later candidates in section 3.3 should get a TODO.
