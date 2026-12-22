// Motion runtime for Simple UI pages. Injected once per page by bridge.js;
// exports its factory when required from node.
//
// An effect is a pure function (state, t) -> { style, done }, t in ms since the
// effect started. t === Infinity asks for the final state (reduced motion).
// One requestAnimationFrame loop drives all effects and stops when idle.
(function (root) {
    'use strict';

    const CRITICAL_EPS = 1.0e-6;
    const REST = 1.0e-5;

    // Same definitions as SpringConfig in src/lib/common/animation/spring.spl.
    function springFromResponse(responseMs, dampingRatio) {
        const omega0 = (2 * Math.PI) / (Math.max(responseMs, 1) / 1000);
        return { stiffness: omega0 * omega0, damping: 2 * Math.max(dampingRatio, 0) * omega0, mass: 1 };
    }

    const SPRINGS = {
        default: { stiffness: 200, damping: 20, mass: 1 },
        smooth: { stiffness: 100, damping: 20, mass: 1 },
        bouncy: { stiffness: 300, damping: 10, mass: 1 },
        stiff: { stiffness: 500, damping: 30, mass: 1 },
        liquidCrisp: springFromResponse(110, 0.92),
        liquidMorph: springFromResponse(165, 0.90),
        liquidPress: springFromResponse(90, 0.94),
        aquaStudio: springFromResponse(180, 0.96),
        reducedMotion: springFromResponse(55, 1.0)
    };

    // Closed form of spring_step from (from, velocity) after t SECONDS.
    function springAt(config, from, to, velocity, t) {
        const atRest = { value: to, velocity: 0, done: true };
        const m = config.mass;
        const k = config.stiffness;
        if (m <= 0 || k <= 0 || !Number.isFinite(t)) return atRest;
        if (t <= 0) return { value: from, velocity, done: false };
        const y0 = from - to;
        const v0 = velocity;
        const omega0 = Math.sqrt(k / m);
        const zeta = Math.max(config.damping, 0) / (2 * m * omega0);
        let y;
        let v;
        if (zeta < 1 - CRITICAL_EPS) {
            const alpha = zeta * omega0;
            const omegaD = omega0 * Math.sqrt(1 - zeta * zeta);
            const env = Math.exp(-alpha * t);
            const b = (v0 + alpha * y0) / omegaD;
            const sin = Math.sin(omegaD * t);
            const cos = Math.cos(omegaD * t);
            y = env * (y0 * cos + b * sin);
            v = env * ((b * omegaD - alpha * y0) * cos - (y0 * omegaD + alpha * b) * sin);
        } else if (zeta <= 1 + CRITICAL_EPS) {
            const env = Math.exp(-omega0 * t);
            const c = v0 + omega0 * y0;
            y = env * (y0 + c * t);
            v = env * (v0 - omega0 * c * t);
        } else {
            const sq = Math.sqrt(zeta * zeta - 1);
            const r2 = -omega0 * (zeta + sq);
            const r1 = (omega0 * omega0) / r2;
            const c1 = (v0 - r2 * y0) / (2 * omega0 * sq);
            const c2 = y0 - c1;
            const e1 = Math.exp(r1 * t);
            const e2 = Math.exp(r2 * t);
            y = c1 * e1 + c2 * e2;
            v = c1 * r1 * e1 + c2 * r2 * e2;
        }
        if (Math.abs(y) < REST && Math.abs(v) < REST) return atRest;
        return { value: to + y, velocity: v, done: false };
    }

    // Example effect. state: {fromX, fromW, toX, toW, config?} in CSS px.
    function tabPillSlide(state, t) {
        const config = state.config || SPRINGS.liquidMorph;
        const x = springAt(config, state.fromX, state.toX, 0, t / 1000);
        const w = springAt(config, state.fromW, state.toW, 0, t / 1000);
        // Sub-pixel precision is enough to call a layout animation finished.
        const done = [[x, state.toX], [w, state.toW]].every(
            ([s, to]) => Math.abs(s.value - to) < 0.1 && Math.abs(s.velocity) < 1);
        return {
            style: {
                transform: `translateX(${done ? state.toX : x.value}px)`,
                width: `${done ? state.toW : w.value}px`
            },
            done
        };
    }

    function createMotionRuntime(env) {
        const effects = { 'tab-pill-slide': tabPillSlide };
        const active = [];
        const stateBeforeSeek = new Map();
        let frozenAt = null;
        let scheduled = false;

        const reduced = () => !!(env.matchMedia && env.matchMedia('(prefers-reduced-motion: reduce)').matches);
        const animations = () => (env.document && env.document.getAnimations ? env.document.getAnimations() : []);

        function paint(item, t) {
            const frame = effects[item.name](item.state, t);
            Object.assign(item.target.style, frame.style);
            return frame.done;
        }

        function schedule() {
            if (scheduled || frozenAt !== null || !active.some(item => !item.done)) return;
            scheduled = true;
            env.requestAnimationFrame(tick);
        }

        function tick() {
            scheduled = false;
            if (frozenAt !== null) return;
            const now = env.now();
            for (let i = active.length - 1; i >= 0; i--) {
                const item = active[i];
                if (item.target.isConnected === false || paint(item, now - item.startedAt)) {
                    active.splice(i, 1);
                }
            }
            schedule();
        }

        const api = {
            effects,
            springAt,
            springs: SPRINGS,
            register(name, effect) {
                effects[name] = effect;
            },
            // Starts (or retargets) effect `name` on `target`.
            start(name, target, state) {
                const old = active.findIndex(item => item.name === name && item.target === target);
                if (old >= 0) active.splice(old, 1);
                const item = { name, target, state, startedAt: env.now() };
                if (reduced()) {
                    paint(item, Infinity);
                    return;
                }
                active.push(item);
                paint(item, frozenAt === null ? 0 : frozenAt);
                schedule();
            },
            // Freezes every effect and document animation at local time ms.
            seek(ms) {
                frozenAt = Number(ms) || 0;
                for (const animation of animations()) {
                    if (!stateBeforeSeek.has(animation)) stateBeforeSeek.set(animation, animation.playState);
                    animation.pause();
                    animation.currentTime = frozenAt;
                }
                for (const item of active) paint(item, frozenAt);
            },
            resume() {
                if (frozenAt === null) return;
                const now = env.now();
                for (const item of active) item.startedAt = now - frozenAt;
                frozenAt = null;
                for (const [animation, state] of stateBeforeSeek) {
                    if (state === 'paused' || state === 'idle') continue;
                    // play() would rewind an animation that is past its end.
                    const timing = animation.effect && animation.effect.getComputedTiming();
                    if (state === 'finished' || (timing && animation.currentTime >= timing.endTime)) {
                        animation.finish();
                    } else {
                        animation.play();
                    }
                }
                stateBeforeSeek.clear();
                schedule();
            },
            get frozenAt() {
                return frozenAt;
            }
        };
        return api;
    }

    // Page wiring for the tab pill. It has no look of its own: a pill is only
    // created where the theme sets --simple-tab-pill-background on the strip.
    function bindTabPills(runtime, win) {
        const doc = win.document;
        const style = doc.createElement('style');
        style.textContent = ':where(.widget-tabs,.widget-tab-bar):where(:has(>.simple-tab-pill)){position:relative;isolation:isolate}'
            + '.simple-tab-pill{position:absolute;left:0;z-index:-1;pointer-events:none;border-radius:inherit;background:var(--simple-tab-pill-background)}';
        doc.head.appendChild(style);
        win.addEventListener('simple-render', () => {
            for (const strip of doc.querySelectorAll('.widget-tabs,.widget-tab-bar')) {
                let pill = strip.querySelector(':scope>.simple-tab-pill');
                const tab = strip.querySelector('.tab-item.active,.tab-bar-item-active');
                const enabled = win.getComputedStyle(strip).getPropertyValue('--simple-tab-pill-background').trim();
                if (!tab || !enabled) {
                    if (pill) pill.remove();
                    continue;
                }
                const fresh = !pill;
                if (fresh) {
                    pill = doc.createElement('span');
                    pill.className = 'simple-tab-pill';
                    pill.setAttribute('data-simple-owned', '');
                    strip.prepend(pill);
                }
                pill.style.top = `${tab.offsetTop}px`;
                pill.style.height = `${tab.offsetHeight}px`;
                const toX = tab.offsetLeft;
                const toW = tab.offsetWidth;
                const last = pill.__simpleTarget;
                if (last && last.x === toX && last.w === toW) continue;
                pill.__simpleTarget = { x: toX, w: toW };
                // Retarget from where the pill is on screen right now.
                const shown = fresh ? null : /translateX\((-?[\d.]+)px\)/.exec(pill.style.transform);
                runtime.start('tab-pill-slide', pill, {
                    fromX: shown ? Number(shown[1]) : toX,
                    fromW: shown ? parseFloat(pill.style.width) : toW,
                    toX,
                    toW
                });
            }
            // Animations created by this render must obey an active freeze.
            if (runtime.frozenAt !== null) runtime.seek(runtime.frozenAt);
        });
    }

    if (typeof module === 'object' && module.exports) {
        module.exports = { SPRINGS, springAt, springFromResponse, createMotionRuntime };
    } else if (!root.__simpleMotion) {
        root.__simpleMotion = createMotionRuntime({
            now: () => root.performance.now(),
            requestAnimationFrame: cb => root.requestAnimationFrame(cb),
            matchMedia: query => root.matchMedia(query),
            document: root.document
        });
        bindTabPills(root.__simpleMotion, root);
    }
})(typeof window !== 'undefined' ? window : globalThis);
