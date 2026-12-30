// Motion runtime for Simple UI pages. Injected once per page by bridge.js;
// exports its factory when required from node.
//
// An effect is a pure function (state, t) -> { style, done, carry? }, t in ms
// since the effect started. t === Infinity asks for the final state (reduced
// motion). One requestAnimationFrame loop drives all effects and stops when idle.
//
// Design: doc/05_design/theme_pro_four_config.md section 10. Effects draw only
// on elements this file creates (data-simple-owned) or through the Web
// Animations API, because a render rewrites the attributes of server nodes.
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

    // ---- Curve table (brief 10.2). The stop lists are the normative springs. ----
    const STOPS = {
        'spring-press': [0, 0.0495, 0.161, 0.2956, 0.4305, 0.5535, 0.6591, 0.746, 0.815, 0.8685, 0.9088, 0.9384, 0.9598, 0.9747, 0.985, 0.9918, 0.9962, 0.9989, 1.0004, 1.0012, 1.0015, 1.0015, 1.0014, 1.0012, 1],
        'spring-pop': [0, 0.046, 0.1572, 0.3007, 0.4525, 0.5967, 0.7237, 0.8287, 0.9107, 0.9708, 1.0119, 1.0372, 1.0502, 1.0543, 1.0522, 1.0464, 1.0387, 1.0305, 1.0226, 1.0156, 1.0098, 1.0052, 1.0018, 0.9995, 0.9981, 0.9973, 0.9971, 0.9971, 0.9974, 0.9979, 0.9983, 0.9987, 1],
        'spring-morph': [0, 0.0295, 0.1027, 0.2011, 0.3108, 0.4219, 0.528, 0.6247, 0.71, 0.7828, 0.8434, 0.8924, 0.931, 0.9606, 0.9824, 0.998, 1.0085, 1.015, 1.0185, 1.0199, 1.0196, 1.0184, 1.0166, 1.0144, 1.0122, 1.0101, 1.0081, 1.0063, 1.0048, 1.0035, 1.0024, 1.0016, 1],
        'spring-settle': [0, 0.0316, 0.1078, 0.2072, 0.3152, 0.4221, 0.5222, 0.6121, 0.6905, 0.7571, 0.8126, 0.858, 0.8944, 0.9231, 0.9454, 0.9624, 0.9751, 0.9844, 0.9911, 0.9958, 0.9989, 1.0009, 1.0021, 1.0027, 1.003, 1.0029, 1.0027, 1.0024, 1.0021, 1.0018, 1.0015, 1.0012, 1]
    };
    // Response (ms), damping ratio and fixed duration (ms) the lists were sampled from.
    const SPRING_SPECS = {
        'spring-press': { response: 150, damping: 0.90, duration: 200 },
        'spring-pop': { response: 240, damping: 0.68, duration: 400 },
        'spring-morph': { response: 340, damping: 0.78, duration: 450 },
        'spring-settle': { response: 440, damping: 0.88, duration: 610 }
    };
    const BEZIERS = {
        linear: [0, 0, 1, 1],
        'color-ease': [0.3, 0, 0.2, 1],
        'liquid-ease': [0.22, 1, 0.36, 1],
        'liquid-exit': [0.3, 0, 0.8, 0.9],
        'liquid-move': [0.5, 0, 0.2, 1],
        'glass-ease': [0.2, 0.8, 0.2, 1],
        'glass-exit': [0.35, 0, 0.75, 0.9],
        'glass-move': [0.45, 0, 0.15, 1]
    };

    function bezierAt(p, x1, y1, x2, y2) {
        if (p <= 0) return 0;
        if (p >= 1) return 1;
        const fx = s => ((1 - 3 * x2 + 3 * x1) * s + (3 * x2 - 6 * x1)) * s * s + 3 * x1 * s;
        const fy = s => ((1 - 3 * y2 + 3 * y1) * s + (3 * y2 - 6 * y1)) * s * s + 3 * y1 * s;
        let lo = 0;
        let hi = 1;
        for (let i = 0; i < 40; i++) {
            const mid = (lo + hi) / 2;
            if (fx(mid) < p) lo = mid; else hi = mid;
        }
        return fy((lo + hi) / 2);
    }

    // Progress of curve `name` at p in [0, 1]. Stop lists interpolate linearly.
    function curveAt(name, p) {
        if (!(p > 0)) return 0;
        if (p >= 1) return 1;
        const stops = STOPS[name];
        if (stops) {
            const f = p * (stops.length - 1);
            const i = Math.floor(f);
            return stops[i] + (stops[i + 1] - stops[i]) * (f - i);
        }
        const b = BEZIERS[name] || BEZIERS.linear;
        return bezierAt(p, b[0], b[1], b[2], b[3]);
    }

    function curveSlopeAt(name, p) {
        if (!(p > 0) || p >= 1) return 0;
        const stops = STOPS[name];
        if (stops) {
            const i = Math.min(stops.length - 2, Math.floor(p * (stops.length - 1)));
            return (stops[i + 1] - stops[i]) * (stops.length - 1);
        }
        const h = 1e-4;
        return (curveAt(name, Math.min(1, p + h)) - curveAt(name, Math.max(0, p - h))) / (Math.min(1, p + h) - Math.max(0, p - h));
    }

    // CSS easing text for the Web Animations API.
    function curveCss(name) {
        if (STOPS[name]) return `linear(${STOPS[name].join(', ')})`;
        const b = BEZIERS[name] || BEZIERS.linear;
        return `cubic-bezier(${b.join(', ')})`;
    }

    // Quantisation of driven values (brief 10.1): identical numbers for every engine.
    const half = (v, step) => (v < 0 ? -1 : 1) * Math.floor(Math.abs(v) / step + 0.5) * step;
    const quant = {
        px: v => half(v, 1),
        alpha: v => Number(half(v, 0.01).toFixed(2)),
        channel: v => Math.min(255, Math.max(0, half(v, 1))),
        scale: v => Number(half(v, 0.001).toFixed(3))
    };

    // One track, value(t) and velocity(t) in units and units/second.
    //   from rest (v0 == 0): the curve table, exactly `duration` long.
    //   retargeted (v0 != 0): the closed form of the same spring from (from, v0),
    //   so position and velocity are continuous across the retarget. Curves with
    //   no spring use a critically damped spring of matching length; its entry
    //   speed is limited so that it cannot overshoot.
    function trackAt(spec, from, to, v0, t) {
        if (!Number.isFinite(t)) return { value: to, velocity: 0, done: true };
        const duration = spec.duration;
        if (!v0) {
            if (t >= duration || from === to) return { value: to, velocity: 0, done: true };
            const p = Math.max(0, t) / duration;
            return {
                value: from + (to - from) * curveAt(spec.curve, p),
                velocity: (to - from) * curveSlopeAt(spec.curve, p) * 1000 / duration,
                done: false
            };
        }
        const sp = SPRING_SPECS[spec.curve];
        let config;
        let velocity = v0;
        if (sp) {
            config = springFromResponse(sp.response, sp.damping);
        } else {
            const omega = 9.233 / (duration / 1000);
            config = { stiffness: omega * omega, damping: 2 * omega, mass: 1 };
            const y0 = from - to;
            const limit = omega * Math.abs(y0);
            // On the target already, any entry speed would overshoot (limit is 0).
            if (y0 >= 0) velocity = Math.max(velocity, -limit);
            if (y0 <= 0) velocity = Math.min(velocity, limit);
        }
        const s = springAt(config, from, to, velocity, Math.max(0, t) / 1000);
        const settled = s.done || t >= duration * 3 || (Math.abs(s.value - to) < 0.05 && Math.abs(s.velocity) < 2);
        return settled ? { value: to, velocity: 0, done: true } : { value: s.value, velocity: s.velocity, done: false };
    }

    const PILL = {
        liquid: { lead: { curve: 'liquid-ease', duration: 150 }, trail: { curve: 'spring-press', duration: 200 } },
        glass: { lead: { curve: 'glass-move', duration: 160 }, trail: { curve: 'glass-move', duration: 160 } }
    };

    // Pill indicator (L12 / G12). state: {fromL, fromR, toL, toR, vL?, vR?, family?}
    // in CSS px and px/s. Liquid: the edge in the direction of travel leads and
    // the other follows, so the pill stretches; glass: both edges share a curve.
    function tabPillSlide(state, t) {
        const spec = PILL[state.family === 'glass' ? 'glass' : 'liquid'];
        const forward = (state.toL + state.toR) >= (state.fromL + state.fromR);
        const l = trackAt(forward ? spec.trail : spec.lead, state.fromL, state.toL, state.vL || 0, t);
        const r = trackAt(forward ? spec.lead : spec.trail, state.fromR, state.toR, state.vR || 0, t);
        const left = Math.min(l.value, r.value);
        const right = Math.max(l.value, r.value);
        return {
            style: { left: `${quant.px(left)}px`, width: `${Math.max(0, quant.px(right) - quant.px(left))}px` },
            done: l.done && r.done,
            carry: { l: l.value, r: r.value, vL: l.velocity, vR: r.velocity }
        };
    }

    // Toast lifetime bar (L18): scaleX 1 -> 0 from its left end over state.lifetime ms, linear.
    // A scale, not a width: the bar keeps the same inset at both ends of the toast, and a transform is cheap to animate.
    function toastTimer(state, t) {
        const life = state.lifetime || 5000;
        const p = Number.isFinite(t) ? Math.min(1, Math.max(0, t / life)) : 1;
        return { style: { transform: `scaleX(${quant.alpha(1 - p)})` }, done: p >= 1 };
    }

    // Scroll edge fade (10.5): a function of scroll position, not of time.
    function scrollFadeAt(scrollTop, scrollMax) {
        const clamp = v => Math.min(1, Math.max(0, v));
        return { top: quant.alpha(clamp(scrollTop / 16)), bottom: quant.alpha(clamp((scrollMax - scrollTop) / 16)) };
    }

    // Scrollbar thumb (10.5): opacity as a function of ms since the last scroll.
    function scrollThumbAt(sinceMs, reduced) {
        if (reduced || sinceMs <= 800) return 0.6;
        if (sinceMs >= 1020) return 0;
        return quant.alpha(0.6 * (1 - curveAt('color-ease', (sinceMs - 800) / 220)));
    }

    // Class-triggered effects (brief 10.3 / 10.4) as data: tracks of
    // [property, from, to, curve, duration, delay]. Used by driven mode and by
    // captures that need the expected value at a timestamp.
    const EFFECTS = {
        liquid: {
            'window-open': [['opacity', 1, 1, 'linear', 1], ['scale', 0.96, 1, 'spring-morph', 450], ['translateY', 8, 0, 'spring-morph', 450]],
            'window-close': [['opacity', 1, 0, 'liquid-exit', 160], ['scale', 1, 0.96, 'liquid-exit', 160]],
            'window-minimize': [['opacity', 1, 0, 'liquid-move', 360], ['scale', 1, 0.18, 'liquid-move', 360], ['translate', 0, 1, 'liquid-move', 360]],
            'window-restore': [['opacity', 0, 1, 'spring-settle', 610], ['scale', 0.18, 1, 'spring-settle', 610], ['translate', 1, 0, 'spring-settle', 610]],
            'snap-settle': [['scale', 1.012, 1, 'spring-pop', 400]],
            'press': [['scale', 1, 0.96, 'liquid-ease', 80]],
            'release': [['scale', 0.96, 1, 'spring-pop', 400]],
            'pulse-ring': [['ringSpread', 0, 10, 'color-ease', 300], ['ringAlpha', 0.40, 0, 'color-ease', 300]],
            'focus-ring': [['ringSpread', 4, 4, 'linear', 1], ['ringAlpha', 1, 1, 'linear', 1]],
            'check-in': [['opacity', 0, 1, 'spring-pop', 400], ['scale', 0.8, 1, 'spring-pop', 400]],
            'toast-in': [['opacity', 0, 1, 'spring-morph', 135], ['translateY', 10, 0, 'spring-morph', 450], ['scale', 0.98, 1, 'spring-morph', 450]],
            'toast-out': [['opacity', 1, 0, 'liquid-exit', 160], ['translateY', 0, 8, 'liquid-exit', 160]],
            'dialog-in': [['opacity', 1, 1, 'linear', 1], ['scale', 0.97, 1, 'spring-morph', 450], ['translateY', 6, 0, 'spring-morph', 450]],
            'dialog-out': [['opacity', 1, 0, 'liquid-exit', 160], ['scale', 1, 0.97, 'liquid-exit', 160]],
            'scrim-in': [['opacity', 0, 1, 'color-ease', 220]],
            'scrim-out': [['opacity', 1, 0, 'liquid-exit', 160]],
            'sheet-in': [['translateYPercent', 100, 0, 'spring-morph', 450]],
            'sheet-out': [['translateYPercent', 0, 100, 'liquid-exit', 220]],
            'popup-in': [['opacity', 1, 1, 'linear', 1], ['scale', 0.96, 1, 'spring-press', 200]],
            'popup-out': [['opacity', 1, 0, 'liquid-exit', 120]],
            'tooltip-in': [['opacity', 0, 1, 'liquid-ease', 120, 400], ['translateY', 4, 0, 'liquid-ease', 120, 400]],
            'row-in': [['opacity', 0, 1, 'liquid-ease', 220], ['translateY', 6, 0, 'liquid-ease', 220]],
            'error-message-in': [['opacity', 0, 1, 'liquid-ease', 220], ['translateY', -2, 0, 'liquid-ease', 220]],
            'badge-pop': [['scale', 1.25, 1, 'spring-pop', 400]],
            'dock-activate': [['scale', 0.92, 1, 'spring-pop', 400]],
            'hover-lift': [['translateY', 0, -1, 'liquid-ease', 120]],
            'dock-hover': [['translateY', 0, -2, 'liquid-ease', 120]],
            'drag-lift': [['scale', 1, 1.01, 'liquid-ease', 120]],
            'tree-expand': [['opacity', 0, 1, 'color-ease', 120]],
            'progress': [['widthPercent', 0, 1, 'liquid-ease', 220]]
        },
        glass: {
            'window-open': [['opacity', 1, 1, 'linear', 1], ['scale', 0.98, 1, 'glass-ease', 160], ['translateY', 6, 0, 'glass-ease', 160]],
            'window-close': [['opacity', 1, 0, 'glass-exit', 90]],
            'window-minimize': [['opacity', 1, 0, 'glass-move', 240], ['scale', 1, 0.2, 'glass-move', 240], ['translate', 0, 1, 'glass-move', 240]],
            'window-restore': [['opacity', 0, 1, 'glass-move', 240], ['scale', 0.2, 1, 'glass-move', 240], ['translate', 1, 0, 'glass-move', 240]],
            'focus-ring': [['ringAlpha', 1, 1, 'linear', 1]],
            'check-in': [['opacity', 0, 1, 'color-ease', 90]],
            'toast-in': [['opacity', 0, 1, 'glass-ease', 160], ['translateY', 8, 0, 'glass-ease', 160]],
            'toast-out': [['opacity', 1, 0, 'glass-exit', 90]],
            'dialog-in': [['opacity', 1, 1, 'linear', 1], ['scale', 0.98, 1, 'glass-ease', 160]],
            'dialog-out': [['opacity', 1, 0, 'glass-exit', 90]],
            'scrim-in': [['opacity', 0, 1, 'color-ease', 160]],
            'scrim-out': [['opacity', 1, 0, 'glass-exit', 90]],
            'sheet-in': [['translateYPercent', 100, 0, 'glass-ease', 240]],
            'sheet-out': [['translateYPercent', 0, 100, 'glass-exit', 160]],
            'popup-in': [['opacity', 0, 1, 'glass-ease', 90], ['translateY', -4, 0, 'glass-ease', 90]],
            'popup-out': [['opacity', 1, 0, 'glass-exit', 90]],
            'tooltip-in': [['opacity', 0, 1, 'glass-ease', 90, 400]],
            'row-in': [['opacity', 0, 1, 'glass-ease', 160], ['translateY', 4, 0, 'glass-ease', 160]],
            'error-message-in': [['opacity', 0, 1, 'glass-ease', 160], ['translateY', -2, 0, 'glass-ease', 160]],
            'tree-expand': [['opacity', 0, 1, 'color-ease', 90]],
            'progress': [['widthPercent', 0, 1, 'glass-ease', 160]]
        }
    };
    const QUANT_OF = { opacity: quant.alpha, ringAlpha: quant.alpha, scale: quant.scale };

    // Quantised value of every track of an effect at t ms after its trigger.
    // mode 'reduced': geometry is final at once, opacity fades 80 ms linear;
    // mode 'off': everything is final at once (brief 10.8).
    function effectAt(family, name, t, mode) {
        const tracks = (EFFECTS[family] || {})[name];
        if (!tracks) return null;
        const out = {};
        let end = 0;
        for (const [prop, from, to, curve, duration, delay] of tracks) {
            const isOpacity = prop === 'opacity' || prop === 'ringAlpha';
            let value;
            let stop;
            if (mode === 'off' || (mode === 'reduced' && !isOpacity)) {
                value = to;
                stop = 0;
            } else if (mode === 'reduced') {
                value = from + (to - from) * Math.min(1, Math.max(0, t / 80));
                stop = 80;
            } else {
                const local = t - (delay || 0);
                value = local >= duration ? to : from + (to - from) * curveAt(curve, Math.max(0, local) / duration);
                stop = (delay || 0) + duration;
            }
            out[prop] = (QUANT_OF[prop] || quant.px)(value);
            end = Math.max(end, stop);
        }
        return { values: out, done: !Number.isFinite(t) || t >= end, end };
    }

    // Stagger delay of row `index` (1-based) in a mounting list (L24 / G24).
    function staggerDelay(family, index) {
        return Math.min(Math.max(index, 1) - 1, 10) * (family === 'glass' ? 16 : 24);
    }

    // Keyframe for the tracks of an effect that map to CSS on the element itself.
    // `base` is the transform the theme already gives the element.
    function drivenKeyframe(values, base) {
        const frame = {};
        if ('opacity' in values) frame.opacity = values.opacity;
        const parts = [];
        if ('translateY' in values) parts.push(`translateY(${values.translateY}px)`);
        if ('translateYPercent' in values) parts.push(`translateY(${values.translateYPercent}%)`);
        if ('scale' in values) parts.push(`scale(${values.scale})`);
        if (parts.length) frame.transform = (base ? [base, ...parts] : parts).join(' ');
        return frame;
    }

    function createMotionRuntime(env) {
        const effects = { 'tab-pill-slide': tabPillSlide, 'toast-timer': toastTimer };
        const active = [];
        const stateBeforeSeek = new Map();
        let frozenAt = null;
        let scheduled = false;

        const rootEl = () => (env.document && env.document.documentElement) || null;
        const rootAttr = name => { const el = rootEl(); return (el && el.getAttribute && el.getAttribute(name)) || ''; };
        const mediaReduced = () => !!(env.matchMedia && env.matchMedia('(prefers-reduced-motion: reduce)').matches);
        // 'standard' | 'reduced' | 'off', from the root attribute, then the media query.
        const motionMode = () => {
            const attr = rootAttr('data-wm-motion');
            if (attr === 'off' || attr === 'reduced') return attr;
            return mediaReduced() ? 'reduced' : 'standard';
        };
        const reduced = () => motionMode() !== 'standard';
        const family = () => (/^glass(_|$)/.test(rootAttr('data-wm-theme')) ? 'glass' : 'liquid');
        const driver = () => (rootAttr('data-wm-motion-driver') === 'js' ? 'js' : 'css');
        const fx = () => (rootAttr('data-wm-fx') === 'full' ? 'full' : 'parity');
        const animations = () => (env.document && env.document.getAnimations ? env.document.getAnimations() : []);

        // Value of an item at t ms: { style, done, carry? }.
        function frameAt(item, t) {
            if (!item.holder) return effects[item.name](item.state, t);
            const effect = api.effectAt(item.name, t);
            // The root switched to a family without this effect: nothing to draw.
            if (!effect) return { style: {}, done: true };
            return { style: drivenKeyframe(effect.values, item.state.base), done: effect.done, carry: effect.values };
        }

        // The only place that writes values: a frame tick, start() and seek() all
        // evaluate the effect at their own t, so none of them can show a sample
        // taken at another time.
        function paint(item, t) {
            const frame = frameAt(item, t);
            if (item.holder) {
                const text = JSON.stringify(frame.style);
                if (item.shown !== text) item.holder.effect.setKeyframes([frame.style, frame.style]);
                item.shown = text;
            } else {
                Object.assign(item.target.style, frame.style);
            }
            return frame.done;
        }

        function dropDisconnected() {
            for (let i = active.length - 1; i >= 0; i--) if (active[i].target.isConnected === false) active.splice(i, 1);
        }

        function remove(match) {
            const at = active.findIndex(match);
            if (at < 0) return;
            const [item] = active.splice(at, 1);
            if (item.holder) item.holder.cancel();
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
            dropDisconnected();
            for (let i = active.length - 1; i >= 0; i--) {
                const item = active[i];
                if (item.done || !paint(item, now - item.startedAt)) continue;
                // A driven effect stays listed so that it can be sought after its end.
                if (item.holder) item.done = true; else active.splice(i, 1);
            }
            schedule();
        }

        const api = {
            effects,
            springAt,
            springs: SPRINGS,
            curveAt,
            trackAt,
            effectAt: (name, t) => effectAt(family(), name, t, motionMode()),
            get motion() { return motionMode(); },
            get family() { return family(); },
            get driver() { return driver(); },
            get fx() { return fx(); },
            register(name, effect) {
                effects[name] = effect;
            },
            // What a running effect carries right now (position and velocity),
            // for a retarget that must not lose momentum. null when at rest.
            current(name, target) {
                const item = active.find(it => it.name === name && it.target === target);
                if (!item || (item.done && frozenAt === null)) return null;
                const t = frozenAt === null ? env.now() - item.startedAt : frozenAt;
                return frameAt(item, t).carry || null;
            },
            // Starts (or retargets) effect `name` on `target`.
            start(name, target, state) {
                dropDisconnected();
                remove(item => item.name === name && item.target === target);
                const item = { name, target, state, startedAt: env.now() };
                if (reduced()) {
                    paint(item, Infinity);
                    return;
                }
                // Done at once (start and target are the same): nothing is in motion.
                if (paint(item, frozenAt === null ? 0 : frozenAt) && frozenAt === null) return;
                active.push(item);
                schedule();
            },
            // Plays table effect `name` on `target` (driven mode), one at a time per
            // element. A paused animation holds the current value, because a render
            // rewrites the inline style of server nodes. It has no timing of its own:
            // paint() replaces its keyframes, so its currentTime never matters.
            play(name, target, base) {
                if (!target.animate || !api.effectAt(name, 0)) return false;
                dropDisconnected();
                remove(item => item.holder && item.target === target);
                const holder = target.animate([{}, {}], { duration: 1, fill: 'both' });
                holder.pause();
                const item = { name, target, state: { base: base || '' }, startedAt: env.now(), holder };
                active.push(item);
                item.done = paint(item, frozenAt === null ? 0 : frozenAt) && frozenAt === null;
                schedule();
                return true;
            },
            // Freezes every effect and document animation at local time ms.
            seek(ms) {
                frozenAt = Number(ms) || 0;
                dropDisconnected();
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
                for (const item of active) {
                    if (item.done) paint(item, Infinity); else item.startedAt = now - frozenAt;
                }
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

    // ---- Page wiring ----

    const PILL_STRIPS = '.widget-tabs,.widget-tab-bar,.widget-segmented-control,.widget-selection-pill,.widget-workspace-tabs';
    const PILL_ACTIVE = ':scope>.tab-item.active,:scope>.tab-bar-item-active,:scope>.segment-item.active,:scope>.segment-active,:scope>.pill-item.active,:scope>.ws-tab.active';

    // Calls onResize(owner) when `owner` or one of its children changes size, for
    // layout changes that come without a render. The observer goes with its owner:
    // removing a visible element is itself reported as a size change; one that was
    // hidden reports nothing and goes with the next render (prune).
    function watchSizes(win, onResize) {
        const watched = new Map(); // owner -> { elements, observer }
        const drop = owner => {
            if (!watched.has(owner)) return;
            watched.get(owner).observer.disconnect();
            watched.delete(owner);
        };
        return {
            drop,
            prune() { for (const owner of [...watched.keys()]) if (!owner.isConnected) drop(owner); },
            watch(owner) {
                if (!win.ResizeObserver) return;
                const elements = [owner, ...owner.children].filter(el => el === owner || !el.hasAttribute('data-simple-owned'));
                const old = watched.get(owner);
                if (old && old.elements.length === elements.length && old.elements.every((el, i) => el === elements[i])) return;
                drop(owner);
                const observer = new win.ResizeObserver(() => { if (owner.isConnected) onResize(owner); else drop(owner); });
                watched.set(owner, { elements, observer });
                for (const el of elements) observer.observe(el);
            }
        };
    }

    // The pill has no look of its own: it is only created where the theme sets
    // --simple-tab-pill-background on the strip, and the family file styles it.
    function bindTabPills(runtime, win) {
        const doc = win.document;
        const style = doc.createElement('style');
        style.setAttribute('data-simple-owned', '');
        style.textContent = `:where(${PILL_STRIPS}):where(:has(>.simple-tab-pill)){position:relative;isolation:isolate}`
            + '.simple-tab-pill{position:absolute;left:0;z-index:-1;pointer-events:none;border-radius:inherit;background-color:var(--simple-tab-pill-background)}';
        doc.head.appendChild(style);
        // resized: the layout moved, not the selection. A pill at rest jumps with it.
        const place = (strip, resized) => {
            let pill = strip.querySelector(':scope>.simple-tab-pill');
            const tab = strip.querySelector(PILL_ACTIVE);
            const enabled = win.getComputedStyle(strip).getPropertyValue('--simple-tab-pill-background').trim();
            if (!tab || !enabled) {
                if (pill) pill.remove();
                strip.removeAttribute('data-ui-pill');
                sizes.drop(strip);
                return;
            }
            // Hidden: there is no geometry, and showing it is a resize again.
            if (resized && !strip.offsetWidth) return;
            const fresh = !pill;
            if (fresh) {
                pill = doc.createElement('span');
                pill.className = 'simple-tab-pill';
                pill.setAttribute('data-simple-owned', '');
                strip.prepend(pill);
            }
            // The render rewrote the strip's attributes: mark it again.
            strip.setAttribute('data-ui-pill', 'on');
            pill.style.top = `${tab.offsetTop}px`;
            pill.style.height = `${tab.offsetHeight}px`;
            sizes.watch(strip);
            const toL = tab.offsetLeft;
            const toR = tab.offsetLeft + tab.offsetWidth;
            const last = pill.__simpleTarget;
            if (last && last.l === toL && last.r === toR) return;
            // Retarget from where the pill is right now, keeping its speed.
            const moving = fresh ? null : runtime.current('tab-pill-slide', pill);
            const rest = last && !resized ? last : { l: toL, r: toR };
            const from = moving || { l: rest.l, r: rest.r, vL: 0, vR: 0 };
            pill.__simpleTarget = { l: toL, r: toR };
            runtime.start('tab-pill-slide', pill, {
                fromL: from.l, fromR: from.r, toL, toR, vL: from.vL, vR: from.vR, family: runtime.family
            });
        };
        const sizes = watchSizes(win, strip => place(strip, true));
        win.addEventListener('simple-render', () => {
            sizes.prune();
            for (const strip of doc.querySelectorAll(PILL_STRIPS)) place(strip, false);
            // Animations created by this render must obey an active freeze.
            if (runtime.frozenAt !== null) runtime.seek(runtime.frozenAt);
        });
    }

    // Mirrors pointer and keyboard state into data-ui-* attributes, the hooks the
    // in-house renderer matches instead of :hover / :active / :focus-visible.
    function bindStateMirror(runtime, win) {
        const doc = win.document;
        const INTERACTIVE = 'button,input,select,textarea,[data-action],[role="button"],[tabindex],.menu-item,.tree-label,.widget-card';
        const held = { hover: null, pressed: null, focus: null };
        let keyboard = false;
        const set = (slot, attr, el) => {
            if (held[slot] === el) return;
            if (held[slot] && held[slot].removeAttribute) held[slot].removeAttribute(attr);
            held[slot] = el;
            if (el) el.setAttribute(attr, 'true');
        };
        const pick = target => (target && target.closest ? target.closest(INTERACTIVE) : null);
        doc.addEventListener('pointerover', ev => set('hover', 'data-ui-hover', pick(ev.target)), true);
        doc.addEventListener('pointerleave', () => set('hover', 'data-ui-hover', null), true);
        doc.addEventListener('pointerdown', ev => { keyboard = false; set('pressed', 'data-ui-pressed', pick(ev.target)); }, true);
        doc.addEventListener('pointerup', () => set('pressed', 'data-ui-pressed', null), true);
        doc.addEventListener('pointercancel', () => set('pressed', 'data-ui-pressed', null), true);
        doc.addEventListener('keydown', ev => { if (ev.key === 'Tab' || ev.key.indexOf('Arrow') === 0) keyboard = true; }, true);
        doc.addEventListener('focusin', ev => set('focus', 'data-ui-focus-visible', keyboard ? pick(ev.target) : null), true);
        doc.addEventListener('focusout', () => set('focus', 'data-ui-focus-visible', null), true);
        // A render rewrites attributes of server nodes: put the marks back.
        win.addEventListener('simple-render', () => {
            for (const [slot, attr] of [['hover', 'data-ui-hover'], ['pressed', 'data-ui-pressed'], ['focus', 'data-ui-focus-visible']]) {
                const el = held[slot];
                if (!el) continue;
                if (el.isConnected === false) held[slot] = null; else el.setAttribute(attr, 'true');
            }
        });
    }

    // Scroll edge fades: two owned overlays per scroll container whose opacity
    // is a function of the scroll position.
    function bindScrollFades(runtime, win) {
        const doc = win.document;
        const SCROLLERS = '.widget-scroll,.widget-list';
        const update = el => {
            const top = el.querySelector(':scope>.simple-scroll-fade.top');
            const bottom = el.querySelector(':scope>.simple-scroll-fade.bottom');
            if (!top || !bottom) return;
            const fade = scrollFadeAt(el.scrollTop, Math.max(0, el.scrollHeight - el.clientHeight));
            top.style.opacity = String(fade.top);
            bottom.style.opacity = String(fade.bottom);
        };
        const make = cls => {
            const el = doc.createElement('span');
            el.className = 'simple-scroll-fade ' + cls;
            // The theme positions it sticky, which leaves a span inline and without size.
            el.style.display = 'block';
            el.setAttribute('data-simple-owned', '');
            el.setAttribute('aria-hidden', 'true');
            return el;
        };
        doc.addEventListener('scroll', ev => { if (ev.target && ev.target.matches && ev.target.matches(SCROLLERS)) update(ev.target); }, true);
        const refresh = el => {
            sizes.watch(el);
            // Fades that exist are updated also when the content no longer overflows.
            if (el.scrollHeight > el.clientHeight && !el.querySelector(':scope>.simple-scroll-fade.top')) {
                el.prepend(make('top'));
                el.append(make('bottom'));
            }
            update(el);
        };
        const sizes = watchSizes(win, refresh);
        win.addEventListener('simple-render', () => {
            sizes.prune();
            for (const el of doc.querySelectorAll(SCROLLERS)) refresh(el);
        });
    }

    // Toast lifetime bar: an owned 2 px bar whose width is a function of the
    // time since the toast was mounted, or since its message changed: a server may
    // reuse the element (same id) for the next toast.
    function bindToastTimers(runtime, win) {
        const doc = win.document;
        win.addEventListener('simple-render', () => {
            for (const toast of doc.querySelectorAll('.widget-toast')) {
                const message = toast.textContent;
                let bar = toast.querySelector(':scope>.simple-toast-timer');
                if (bar && bar.__simpleMessage === message) continue;
                if (!bar) {
                    bar = doc.createElement('span');
                    bar.className = 'simple-toast-timer';
                    bar.setAttribute('data-simple-owned', '');
                    toast.append(bar);
                }
                bar.__simpleMessage = message;
                runtime.start('toast-timer', bar, { lifetime: 5000 });
            }
        });
    }

    // Driven mode (data-wm-motion-driver="js"): a class-triggered effect is played
    // by the runtime from effectAt, so its values are the quantised ones every
    // engine is given.
    function bindDriven(runtime, win) {
        const doc = win.document;
        const WINDOW_CLASSES = { opening: 'window-open', closing: 'window-close', 'snap-committed': 'snap-settle' };
        const MOUNTS = [['.widget-dialog', 'dialog-in', 'translate(-50%, -50%)'], ['.widget-toast', 'toast-in', ''], ['.widget-sheet-modal', 'sheet-in', ''],
            ['.widget-context-menu,.widget-command-palette,.widget-dropdown-popup', 'popup-in', ''], ['.widget-dialog-overlay', 'scrim-in', '']];
        const played = new WeakMap();
        const play = (el, name, base) => {
            if (played.get(el) !== name && runtime.play(name, el, base)) played.set(el, name);
        };
        win.addEventListener('simple-render', () => {
            if (runtime.driver !== 'js') return;
            for (const [selector, name, base] of MOUNTS) for (const el of doc.querySelectorAll(selector)) play(el, name, base);
        });
        if (!win.MutationObserver) return;
        new win.MutationObserver(records => {
            if (runtime.driver !== 'js') return;
            for (const r of records) {
                const el = r.target;
                if (!el.classList || !el.classList.contains('wm-window')) continue;
                let hit = false;
                for (const cls of Object.keys(WINDOW_CLASSES)) if (el.classList.contains(cls)) { play(el, WINDOW_CLASSES[cls], ''); hit = true; }
                if (!hit) played.delete(el);
            }
        }).observe(doc.documentElement, { attributes: true, attributeFilter: ['class'], subtree: true });
    }

    if (typeof module === 'object' && module.exports) {
        module.exports = {
            SPRINGS, STOPS, SPRING_SPECS, BEZIERS, EFFECTS, springAt, springFromResponse, curveAt, curveSlopeAt, curveCss, trackAt, quant,
            effectAt, staggerDelay, scrollFadeAt, scrollThumbAt, tabPillSlide, toastTimer, createMotionRuntime,
            bindTabPills, bindStateMirror, bindScrollFades, bindToastTimers, bindDriven
        };
    } else if (!root.__simpleMotion) {
        root.__simpleMotion = createMotionRuntime({
            now: () => root.performance.now(),
            requestAnimationFrame: cb => root.requestAnimationFrame(cb),
            matchMedia: query => root.matchMedia(query),
            document: root.document
        });
        bindTabPills(root.__simpleMotion, root);
        bindStateMirror(root.__simpleMotion, root);
        bindScrollFades(root.__simpleMotion, root);
        bindToastTimers(root.__simpleMotion, root);
        bindDriven(root.__simpleMotion, root);
    }
})(typeof window !== 'undefined' ? window : globalThis);
