// Minimal Electron shell for Simple UI
//
// Launches a BrowserWindow and bridges IPC between the Simple process
// (stdin/stdout JSON) and the Electron renderer (BrowserWindow).
//
// Usage:
//   electron bridge.js [--port PORT]
//   electron bridge.js [--simple-bin ../../bin/simple --entry examples/ui/hello.ui.sdn]
//   electron bridge.js ../../bin/simple examples/ui/hello.ui.sdn
//   electron bridge.js --simple-app build/ui_electron.exe --entry examples/ui/hello.ui.sdn
//     (src/app/ui.electron/app.spl built with native-build; nothing is interpreted)

let electron;
try {
    electron = require('electron');
} catch (e) {
    electron = null;
}
const { app, BrowserWindow, ipcMain, dialog, Notification, nativeTheme } = electron || {};
if (app && app.commandLine && typeof app.commandLine.appendSwitch === 'function') {
    app.commandLine.appendSwitch('force-color-profile', 'srgb');
}
const fs = require('fs');
const { spawn } = require('child_process');
const path = require('path');
const {
    commonInputEnvelope,
    cssColorToHex,
    neutralColors,
    parseRootAttrs,
    renderEnvelopeMetadata,
    renderEnvelopeScript,
    simpleDomInstallScript
} = require('./bridge_envelopes.js');

let mainWindow = null;
let simpleProcess = null;
let mdiProofInputFrames = [];
let firstRenderShown = false;
let captureQuitScheduled = false;
let titleBarOverlayEnabled = false;

function motionRuntimeScript() {
    return fs.readFileSync(path.join(__dirname, 'motion_runtime.js'), 'utf8') + '\ntrue;';
}

// The font files the themes name (--font-main, --font-code), shipped in assets/.
const BUNDLED_FONTS = [
    { family: 'Nunito', file: 'nunito/Nunito[wght].ttf', weight: '200 1000', stretch: '100%' },
    { family: 'Noto Sans Mono', file: 'notosansmono/NotoSansMono[wdth,wght].ttf', weight: '100 900', stretch: '62.5% 100%' }
];

// Folders that may hold assets/: the checkout, or the resources folder of a
// packaged app (inside or next to app.asar; Electron's fs reads both).
function assetRoots() {
    const resources = process.resourcesPath || '';
    return [repoRoot, resources && path.join(resources, 'app.asar'), resources].filter(Boolean);
}

function bundledFonts(roots = assetRoots()) {
    const fonts = [];
    const missing = [];
    for (const font of BUNDLED_FONTS) {
        const file = roots.map(dir => path.join(dir, 'assets/fonts/google-fonts/ofl', font.file)).find(name => fs.existsSync(name));
        if (file) fonts.push(Object.assign({}, font, { data: fs.readFileSync(file).toString('base64') }));
        else missing.push(font.family);
    }
    return { fonts, missing };
}

// The bytes are handed to the page as FontFace objects. A URL would not work
// everywhere: the page's origin is opaque (data:) or a server whose policy allows
// only its own sources.
function bundledFontsScript() {
    const { fonts, missing } = bundledFonts();
    if (missing.length) process.stderr.write(`[simple-electron] bundled fonts not found: ${missing.join(', ')}\n`);
    return `(${function (list) {
        if (window.__simpleFonts) return window.__simpleFonts;
        window.__simpleFonts = Promise.all(list.map(function (font) {
            const bytes = Uint8Array.from(atob(font.data), function (c) { return c.charCodeAt(0); });
            const face = new FontFace(font.family, bytes, { weight: font.weight, stretch: font.stretch });
            document.fonts.add(face);
            return face.load();
        })).then(function () { return true; });
        return window.__simpleFonts;
    }})(${JSON.stringify(fonts)})`;
}

// Paint the native window with the colours the rendered theme resolved to.
// Sits in the render chain, so a native failure must not stop what follows.
function applyWindowColors(win, colors, overlay = titleBarOverlayEnabled) {
    if (!win || !colors) return;
    const neutral = neutralColors(isDarkTheme(colors));
    const background = cssColorToHex(colors.background) || neutral.background;
    const symbolColor = cssColorToHex(colors.foreground) || neutral.foreground;
    try {
        if (typeof win.setBackgroundColor === 'function') {
            win.setBackgroundColor(background);
        }
        if (overlay && typeof win.setTitleBarOverlay === 'function') {
            win.setTitleBarOverlay({ color: background, symbolColor, height: 28 });
        }
    } catch (err) {
        process.stderr.write(`[simple-electron] window colours: ${err}\n`);
    }
}

// Light text means a dark theme. The OS scheme is only the last resort.
function isDarkTheme(colors) {
    const channels = String(colors.foreground || '').match(/[\d.]+/g);
    if (!channels || channels.length < 3) return !!colors.dark;
    return 0.299 * channels[0] + 0.587 * channels[1] + 0.114 * channels[2] > 127;
}

function formatElectronWindowTitle(rawTitle) {
    const trimmed = typeof rawTitle === 'string' ? rawTitle.trim() : '';
    if (!trimmed) {
        return 'Simple Browser — [Chrome Base / Electron]';
    }
    if (trimmed.includes('Chrome') || trimmed.includes('Electron')) {
        return trimmed;
    }
    return `${trimmed} — [Chrome Base / Electron]`;
}

function handleSimpleMessageLine(line, win = mainWindow) {
    try {
        const msg = JSON.parse(line);
        if (msg.type === 'render' && win) {
            if (!firstRenderShown) {
                firstRenderShown = true;
                if (process.platform === 'darwin' && app && app.dock && typeof app.dock.show === 'function') {
                    app.dock.show();
                }
                if (typeof win.show === 'function') {
                    win.show();
                }
                if (typeof win.focus === 'function') {
                    win.focus();
                }
            }
            const rendered = win.webContents
                .executeJavaScript(renderEnvelopeScript(msg))
                .then(colors => applyWindowColors(win, colors))
                .then(() => win.webContents.executeJavaScript(electronWmInitScript()));
            if (process.env.SIMPLE_ELECTRON_PROOF_PATH) {
                Promise.resolve(rendered)
                    .then(() => win.webContents.executeJavaScript('window.__SIMPLE_WEB_RENDER_ENVELOPE__'))
                    .then(envelope => {
                        fs.writeFileSync(process.env.SIMPLE_ELECTRON_PROOF_PATH, JSON.stringify(envelope));
                        if (app) {
                            app.quit();
                        }
                    })
                    .catch(err => {
                        fs.writeFileSync(process.env.SIMPLE_ELECTRON_PROOF_PATH, JSON.stringify({ error: String(err) }));
                        if (app) {
                            app.quit();
                        }
                    });
            }
            if (process.env.SIMPLE_ELECTRON_CAPTURE_AND_QUIT_PATH && !captureQuitScheduled) {
                captureQuitScheduled = true;
                const capturePath = process.env.SIMPLE_ELECTRON_CAPTURE_AND_QUIT_PATH;
                Promise.resolve(rendered)
                    .then(() => new Promise(resolve => setTimeout(resolve, 350)))
                    .then(() => win.webContents.capturePage())
                    .then(image => {
                        fs.mkdirSync(path.dirname(capturePath), { recursive: true });
                        fs.writeFileSync(capturePath, image.toPNG());
                    })
                    .catch(() => {})
                    .finally(() => {
                        if (simpleProcess) {
                            try {
                                simpleProcess.kill();
                            } catch (_) {}
                            simpleProcess = null;
                        }
                        if (app) {
                            app.quit();
                        }
                    });
            }
            return { handled: true, kind: 'render', envelope: renderEnvelopeMetadata(msg) };
        } else if ((msg.type === 'openWindow' || msg.type === 'renderWindow' || msg.type === 'closeWindow') && win) {
            win.webContents.executeJavaScript(electronWmMessageScript(msg))
                .then(() => maybeWriteMdiProof(win))
                .catch(() => {});
            return { handled: true, kind: msg.type };
        } else if (msg.type === 'dialog' && win) {
            dialog.showMessageBox(win, {
                type: msg.dialogType || 'info',
                title: msg.title || '',
                message: msg.message || ''
            });
            return { handled: true, kind: 'dialog' };
        } else if (msg.type === 'notification') {
            new Notification({ title: msg.title, body: msg.body }).show();
            return { handled: true, kind: 'notification' };
        } else if ((msg.type === 'windowControl' || msg.type === 'window_control') && win) {
            switch (msg.action) {
                case 'minimize': win.minimize(); break;
                case 'maximize': win.isMaximized() ? win.unmaximize() : win.maximize(); break;
                case 'close': win.close(); break;
            }
            return { handled: true, kind: 'windowControl' };
        }
    } catch (e) {
        return { handled: false, kind: 'parse_error' };
    }
    return { handled: false, kind: 'unknown' };
}

// Parse the comma-separated extension list the Simple side sends for
// open/save dialogs (e.g. "spl,txt") into Electron's `filters` shape.
// Empty input means "no filter" (all files).
function parseDialogFilters(filters) {
    const extensions = String(filters || '').split(',').map(s => s.trim()).filter(Boolean);
    if (extensions.length === 0) {
        return [];
    }
    return [{ name: 'Files', extensions }];
}

// Invoke the real Electron file dialog (open or save) and normalize the
// result to { canceled, paths } — `paths` is newline-joined selected
// path(s), empty when the user cancels. Never returns success without
// actually calling dialog.showOpenDialog/showSaveDialog.
function runFileDialog(win, dialogType, filters) {
    const filterSpec = parseDialogFilters(filters);
    if (dialogType === 'save') {
        return dialog.showSaveDialog(win, { filters: filterSpec }).then(result => ({
            canceled: !!result.canceled,
            paths: result.canceled || !result.filePath ? '' : result.filePath
        }));
    }
    return dialog.showOpenDialog(win, { properties: ['openFile'], filters: filterSpec }).then(result => ({
        canceled: !!result.canceled,
        paths: result.canceled ? '' : (result.filePaths || []).join('\n')
    }));
}

function bitmapEvidence(bitmap) {
    let checksum = 0;
    let nonTransparent = 0;
    const distinct = new Set();
    for (let index = 0; index + 3 < bitmap.length; index += 4) {
        const b = bitmap[index];
        const g = bitmap[index + 1];
        const r = bitmap[index + 2];
        const a = bitmap[index + 3];
        checksum = (checksum + ((r + 1) * 3) + ((g + 1) * 5) + ((b + 1) * 7) + ((a + 1) * 11) + index) >>> 0;
        if (a !== 0) {
            nonTransparent += 1;
        }
        if (distinct.size < 4096) {
            distinct.add(`${r},${g},${b},${a}`);
        }
    }
    return {
        checksum,
        nonTransparent,
        distinctColorCount: distinct.size
    };
}

function attachElectronLiveSmokeScreenshot(win, envelope) {
    const screenshotPath = process.env.SIMPLE_ELECTRON_SCREENSHOT_PATH || '';
    if (!screenshotPath || !win || !win.webContents) {
        return Promise.resolve(Object.assign({}, envelope, {
            screenshot_path: '',
            screenshot_error: 'missing-screenshot-path'
        }));
    }
    const resolvedScreenshotPath = path.resolve(screenshotPath);
    return win.webContents.capturePage().then(image => {
        const png = image.toPNG();
        const bitmap = image.toBitmap();
        const size = image.getSize();
        const pixels = bitmapEvidence(bitmap);
        fs.mkdirSync(path.dirname(resolvedScreenshotPath), { recursive: true });
        fs.writeFileSync(resolvedScreenshotPath, png);
        return Object.assign({}, envelope, {
            screenshot_path: resolvedScreenshotPath,
            screenshot_width: size.width,
            screenshot_height: size.height,
            screenshot_png_size_bytes: png.length,
            screenshot_bitmap_byte_count: bitmap.length,
            screenshot_pixel_checksum: pixels.checksum,
            screenshot_nontransparent_pixel_count: pixels.nonTransparent,
            screenshot_distinct_color_count: pixels.distinctColorCount,
            screenshot_error: ''
        });
    }).catch(err => Object.assign({}, envelope, {
        screenshot_path: resolvedScreenshotPath,
        screenshot_error: String(err && err.message ? err.message : err)
    }));
}

function parseCliArgs(argv) {
    const options = {
        port: 3000,
        simpleBin: process.env.SIMPLE_BIN || '',
        simpleApp: process.env.SIMPLE_UI_APP || '',
        entry: process.env.SIMPLE_ENTRY || '',
        url: process.env.SIMPLE_ELECTRON_URL || ''
    };
    const positional = [];
    for (let i = 0; i < argv.length; i++) {
        const arg = argv[i];
        if (arg === '--port' && i + 1 < argv.length) {
            options.port = parseInt(argv[++i], 10);
        } else if (arg === '--simple-bin' && i + 1 < argv.length) {
            options.simpleBin = argv[++i];
        } else if (arg === '--simple-app' && i + 1 < argv.length) {
            options.simpleApp = argv[++i];
        } else if (arg === '--entry' && i + 1 < argv.length) {
            options.entry = argv[++i];
        } else if (arg === '--url' && i + 1 < argv.length) {
            options.url = argv[++i];
        } else if (!arg.startsWith('--')) {
            positional.push(arg);
        }
    }
    if (!options.simpleBin && !options.simpleApp && positional.length > 0) {
        options.simpleBin = positional[0];
    }
    if (!options.entry && positional.length > 1) {
        options.entry = positional[1];
    }
    return options;
}

const options = parseCliArgs(process.argv.slice(2));
const repoRoot = path.resolve(__dirname, '../../..');

function electronAppEntryPath() {
    return path.join(repoRoot, 'src/app/ui.electron/app.spl');
}

function resolveInputPath(input) {
    if (!input || path.isAbsolute(input)) {
        return input;
    }
    const cwdPath = path.resolve(process.cwd(), input);
    if (fs.existsSync(cwdPath)) {
        return cwdPath;
    }
    const repoPath = path.resolve(repoRoot, input);
    if (fs.existsSync(repoPath)) {
        return repoPath;
    }
    return input;
}

function simpleProcessArgs(entry) {
    const resolvedEntry = resolveInputPath(entry);
    if (resolvedEntry.endsWith('.spl')) {
        return ['run', resolvedEntry];
    }
    return ['run', electronAppEntryPath(), resolvedEntry];
}

function startSimpleProcess({ simpleBin, simpleApp, entry }) {
    if (!(simpleBin || simpleApp) || !entry) {
        return null;
    }
    // A native UI program takes only the page; `simple` runs app.spl for it.
    const args = simpleApp ? [resolveInputPath(entry)] : simpleProcessArgs(entry);
    const child = spawn(resolveInputPath(simpleApp || simpleBin), args, {
        cwd: repoRoot,
        stdio: ['pipe', 'pipe', 'pipe'],
        env: {
            ...process.env,
            SIMPLE_UI_BACKEND: 'electron',
            SIMPLE_EXECUTION_MODE: process.env.SIMPLE_EXECUTION_MODE || 'interpret',
            SIMPLE_TIMEOUT_SECONDS: process.env.SIMPLE_TIMEOUT_SECONDS || '600'
        }
    });
    simpleProcess = child;
    child.stdout.setEncoding('utf8');
    let buffered = '';
    child.stdout.on('data', chunk => {
        buffered += chunk;
        const lines = buffered.split(/\r?\n/);
        buffered = lines.pop() || '';
        for (const line of lines) {
            if (line.trim()) {
                handleSimpleMessage(line);
            }
        }
    });
    child.stderr.setEncoding('utf8');
    child.stderr.on('data', chunk => {
        process.stderr.write(`[simple-electron] ${chunk}`);
    });
    // Input can still be on its way when the program ends; an unhandled write
    // error would stop the window behind Electron's error box.
    child.stdin.on('error', () => {});
    child.on('exit', code => {
        if (simpleProcess === child) simpleProcess = null;
        if (code) process.stderr.write(`[simple-electron] the UI program ended with exit code ${code}\n`);
        if (mainWindow) {
            mainWindow.webContents.executeJavaScript(`
                window.__SIMPLE_ELECTRON_EXIT_CODE__ = ${Number(code || 0)};
            `).catch(() => {});
        }
    });
    return child;
}

function initialShellHtml() {
    return 'data:text/html;charset=utf-8,' + encodeURIComponent(
        '<!doctype html><html><head><meta charset="utf-8"><title>Simple Electron</title></head><body><div id="app"></div></body></html>'
    );
}

function electronWmInitScript() {
    return simpleDomInstallScript() + `
        (function() {
            if (!document.getElementById('simple-electron-wm-style')) {
                var style = document.createElement('style');
                style.id = 'simple-electron-wm-style';
                style.textContent = '#wm-desktop{position:fixed;inset:0;overflow:hidden;isolation:isolate;pointer-events:none}#wm-desktop .wm-window{position:absolute;display:flex;flex-direction:column;overflow:hidden;pointer-events:auto}#wm-desktop .wm-body{flex:1;min-height:0;overflow:auto}:where(#wm-desktop .wm-titlebar){height:var(--ui-titlebar-height,46px);color:var(--ui-titlebar-text,var(--wm-fg,var(--ui-fg,inherit)));background:var(--ui-titlebar-background,var(--wm-surface-hover,var(--app-surface-hover,rgba(127,127,127,.14))));border-bottom:1px solid var(--ui-titlebar-border,var(--app-border,rgba(127,127,127,.28)))}#wm-desktop .wm-titlebar{display:flex;align-items:center;gap:8px;padding:0 18px;user-select:none;cursor:grab}#wm-desktop .wm-titlebar:active{cursor:grabbing}#wm-desktop .wm-title{font:600 13px/1 var(--ui-font-label,system-ui,sans-serif);color:inherit;flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}#wm-desktop .wm-titlebar-widgets{display:flex;align-items:center;gap:6px;margin-left:auto}#wm-desktop .wm-titlebar-widgets [data-simple-titlebar-widget]{min-height:24px}';
                document.head.appendChild(style);
            }
            var desktop = document.getElementById('wm-desktop');
            if (!desktop) {
                desktop = document.createElement('div');
                desktop.id = 'wm-desktop';
                document.body.appendChild(desktop);
            }
            if (!window.__SIMPLE_ELECTRON_WM__) {
                window.__SIMPLE_ELECTRON_WM__ = {
                    windows: {},
                    z: 20,
                    drag: null,
                    dragEventsBound: false,
                    lastEvent: null,
                    elementId: function(el) {
                        if (!el) return '';
                        return el.getAttribute('data-target-id') || el.getAttribute('data-widget-id') || el.getAttribute('data-id') || el.id || el.name || '';
                    },
                    sendWindowEvent: function(id, eventType, fields) {
                        var payload = Object.assign({
                            type: 'input',
                            target: 'electron',
                            surface_id: id,
                            event_type: eventType,
                            target_id: '',
                            key: '',
                            value: '',
                            x: 0,
                            y: 0,
                            dx: 0,
                            dy: 0,
                            button: ''
                        }, fields || {});
                        if (window.simpleElectron && window.simpleElectron.sendInput) {
                            window.simpleElectron.sendInput(payload);
                        }
                    },
                    sendWindowAction: function(id, action) {
                        this.lastEvent = { kind: 'action', windowId: id, action: action };
                        this.sendWindowEvent(id, 'action', { value: action });
                    },
                    sendWindowKey: function(id, key) {
                        this.lastEvent = { kind: 'key', windowId: id, key: key };
                        this.sendWindowEvent(id, 'key', { key: key });
                    },
                    sendWindowInput: function(id, targetId, value) {
                        this.lastEvent = { kind: 'input', windowId: id, targetId: targetId, value: value };
                        this.sendWindowEvent(id, 'input', { target_id: targetId, value: value });
                    },
                    sendWindowMouse: function(id, kind, ev) {
                        var rect = this.windows[id] && this.windows[id].body ? this.windows[id].body.getBoundingClientRect() : { left: 0, top: 0 };
                        this.lastEvent = { kind: kind, windowId: id };
                        this.sendWindowEvent(id, kind, {
                            x: ev.clientX - rect.left,
                            y: ev.clientY - rect.top,
                            button: ev.button === 2 ? 'right' : (ev.button === 1 ? 'middle' : 'left')
                        });
                    },
                    mountTitlebarWidgets: function(existing) {
                        if (!existing || !existing.titlebar || !existing.body) return;
                        var slot = existing.titlebar.querySelector('.wm-titlebar-widgets');
                        var source = Array.from(existing.body.querySelectorAll('[data-simple-titlebar-widget]'));
                        if (!source.length) {
                            if (slot) slot.remove();
                            return;
                        }
                        if (!slot) {
                            slot = document.createElement('div');
                            slot.className = 'wm-titlebar-widgets';
                            existing.titlebar.appendChild(slot);
                        }
                        // Patched like the body, so a focused title input survives.
                        window.__simpleDom.morphHtml(slot, source.map(function(widget) {
                            var clone = widget.cloneNode(true);
                            clone.removeAttribute('id');
                            return clone.outerHTML;
                        }).join(''));
                    },
                    bindGlobalDragEvents: function() {
                        var self = this;
                        if (self.dragEventsBound) return;
                        self.dragEventsBound = true;
                        document.addEventListener('pointermove', function(ev) {
                            self.moveDrag(ev, ev.pointerId, false);
                        });
                        document.addEventListener('pointerup', function(ev) {
                            self.finishDrag(ev, ev.pointerId, false);
                        });
                        document.addEventListener('pointercancel', function(ev) {
                            self.cancelDrag(ev.pointerId, false);
                        });
                        document.addEventListener('mousemove', function(ev) {
                            self.moveDrag(ev, 'mouse', true);
                        });
                        document.addEventListener('mouseup', function(ev) {
                            self.finishDrag(ev, 'mouse', true);
                        });
                    },
                    isDragControl: function(ev) {
                        if (ev.target && ev.target.closest && ev.target.closest('button')) return true;
                        return false;
                    },
                    beginDrag: function(id, win, ev, pointerId, isMouse) {
                        if (this.isDragControl(ev)) return false;
                        this.focus(id);
                        var rect = win.getBoundingClientRect();
                        var styleLeft = parseInt(win.style.left || '', 10);
                        var styleTop = parseInt(win.style.top || '', 10);
                        this.drag = {
                            id: id,
                            win: win,
                            pointerId: pointerId,
                            mouse: !!isMouse,
                            startX: ev.clientX,
                            startY: ev.clientY,
                            left: isNaN(styleLeft) ? rect.left : styleLeft,
                            top: isNaN(styleTop) ? rect.top : styleTop
                        };
                        ev.preventDefault();
                        return true;
                    },
                    moveDrag: function(ev, pointerId, isMouse) {
                        var drag = this.drag;
                        if (!drag || drag.pointerId !== pointerId || drag.mouse !== !!isMouse) return;
                        var nextLeft = Math.max(0, drag.left + ev.clientX - drag.startX);
                        var nextTop = Math.max(0, drag.top + ev.clientY - drag.startY);
                        drag.win.style.left = nextLeft + 'px';
                        drag.win.style.top = nextTop + 'px';
                        ev.preventDefault();
                    },
                    finishDrag: function(ev, pointerId, isMouse) {
                        var drag = this.drag;
                        if (!drag || drag.pointerId !== pointerId || drag.mouse !== !!isMouse) return;
                        this.drag = null;
                        this.notifyMove(drag.id, drag.win);
                    },
                    cancelDrag: function(pointerId, isMouse) {
                        if (this.drag && this.drag.pointerId === pointerId && this.drag.mouse === !!isMouse) this.drag = null;
                    },
                    bindDrag: function(id, win, titlebar) {
                        var self = this;
                        self.bindGlobalDragEvents();
                        titlebar.addEventListener('pointerdown', function(ev) {
                            if (!self.beginDrag(id, win, ev, ev.pointerId, false)) return;
                            try { titlebar.setPointerCapture(ev.pointerId); } catch (_) {}
                        });
                        titlebar.addEventListener('pointermove', function(ev) {
                            self.moveDrag(ev, ev.pointerId, false);
                        });
                        titlebar.addEventListener('pointerup', function(ev) {
                            try { titlebar.releasePointerCapture(ev.pointerId); } catch (_) {}
                            self.finishDrag(ev, ev.pointerId, false);
                        });
                        titlebar.addEventListener('pointercancel', function(ev) {
                            self.cancelDrag(ev.pointerId, false);
                        });
                        titlebar.addEventListener('mousedown', function(ev) {
                            if (ev.button !== 0) return;
                            self.beginDrag(id, win, ev, 'mouse', true);
                        });
                        titlebar.addEventListener('mousemove', function(ev) {
                            self.moveDrag(ev, 'mouse', true);
                        });
                        titlebar.addEventListener('mouseup', function(ev) {
                            self.finishDrag(ev, 'mouse', true);
                        });
                    },
                    focus: function(id) {
                        var existing = this.windows[id];
                        if (!existing) return;
                        existing.win.style.zIndex = String(++this.z);
                        if (!existing.minimized) return;
                        existing.minimized = false;
                        window.__simpleLifecycle.mark(existing.win, 'restoring', { target: this.dockTarget(id) });
                    },
                    // The item of the window's program in the page's dock, or else the dock.
                    dockTarget: function(id) {
                        var dock = document.getElementById('dock');
                        return dock && dock.querySelector('[data-action="app_' + CSS.escape(id) + '"]') || dock;
                    },
                    minimizeWindow: function(id) {
                        var existing = this.windows[id];
                        if (!existing || existing.minimized) return;
                        existing.minimized = true;
                        window.__simpleLifecycle.mark(existing.win, 'minimizing', { target: this.dockTarget(id) });
                    },
                    // Gone for every message at once; the element goes with the end of its exit.
                    closeWindow: function(id) {
                        var existing = this.windows[id];
                        if (!existing) return;
                        delete this.windows[id];
                        if (this.drag && this.drag.win === existing.win) this.drag = null;
                        window.__simpleLifecycle.mark(existing.win, 'closing');
                    },
                    notifyMove: function(id, win) {
                        var left = parseInt(win.style.left || '0', 10) || 0;
                        var top = parseInt(win.style.top || '0', 10) || 0;
                        this.lastEvent = { kind: 'action', windowId: id, action: 'wm_move:' + id + ':' + left + ':' + top };
                        if (window.simpleElectron && window.simpleElectron.sendInput) {
                            window.simpleElectron.sendInput({
                                type: 'input',
                                target: 'electron',
                                surface_id: id,
                                event_type: 'action',
                                target_id: '',
                                key: '',
                                value: 'wm_move:' + id + ':' + left + ':' + top,
                                x: left,
                                y: top,
                                dx: 0,
                                dy: 0,
                                button: ''
                            });
                        }
                    },
                    bindWindowEvents: function(id, win, body) {
                        var self = this;
                        body.tabIndex = 0;
                        win.addEventListener('pointerdown', function() {
                            self.focus(id);
                        });
                        body.addEventListener('pointerdown', function(ev) {
                            self.focus(id);
                            body.focus();
                            self.sendWindowMouse(id, 'mouse_down', ev);
                        });
                        body.addEventListener('pointerup', function(ev) {
                            self.sendWindowMouse(id, 'mouse_up', ev);
                        });
                        body.addEventListener('pointermove', function(ev) {
                            self.sendWindowMouse(id, 'mouse_move', ev);
                        });
                        win.addEventListener('click', function(ev) {
                            var actionEl = ev.target && ev.target.closest ? ev.target.closest('[data-action]') : null;
                            if (!actionEl || !win.contains(actionEl)) return;
                            var action = actionEl.getAttribute('data-action') || '';
                            if (!action) return;
                            if (action === 'close') {
                                self.closeWindow(id);
                            } else if (action === 'minimize') {
                                self.minimizeWindow(id);
                            } else if (action === 'maximize') {
                                win.style.left = '0px';
                                win.style.top = '0px';
                                win.style.width = '100vw';
                                win.style.height = '100vh';
                            }
                            self.sendWindowAction(id, action);
                            ev.preventDefault();
                        });
                        win.addEventListener('keydown', function(ev) {
                            var key = ev.key || '';
                            if (key.length === 1 || ['Enter','Escape','Backspace','Tab','ArrowUp','ArrowDown','ArrowLeft','ArrowRight'].indexOf(key) >= 0) {
                                self.sendWindowKey(id, key);
                            }
                        });
                        win.addEventListener('input', function(ev) {
                            var target = ev.target;
                            var editable = target && ((target.matches && target.matches('input,textarea,select')) || target.isContentEditable);
                            if (!editable) return;
                            self.sendWindowInput(id, self.elementId(target), target.isContentEditable ? target.textContent : target.value);
                        });
                    },
                    _applyElectronWindowEnvelope: function(msg, body) {
                        if (typeof msg.root_attrs === 'string') {
                            window.__simpleDom.applyRootAttrs(msg.rootAttrMap || {});
                        }
                        // renderWindow usually omits css: keep the window's style.
                        if (typeof msg.css !== 'string') return;
                        var css = msg.css.trim();
                        var style = body.querySelector('style[data-simple-window-css]');
                        if (!css) {
                            if (style) style.remove();
                            return;
                        }
                        if (!style) {
                            style = document.createElement('style');
                            style.setAttribute('data-simple-window-css', '1');
                            style.setAttribute('data-simple-owned', '');
                            body.prepend(style);
                        }
                        if (style.textContent !== css) style.textContent = css;
                    },
                    renderBody: function(id, msg) {
                        var self = this;
                        var existing = self.windows[id];
                        self._applyElectronWindowEnvelope(msg, existing.body);
                        window.__simpleDom.render(existing.body, msg.html || '', {
                            target: 'electron', surface_id: id, width: Number(msg.width || 0), height: Number(msg.height || 0)
                        }, function() { self.mountTitlebarWidgets(existing); });
                    },
                    receiveElectronMessage: function(msg) {
                        if (!msg || !msg.type) return;
                        if (msg.type === 'openWindow') {
                            var id = String(msg.windowId || '');
                            if (!id) return;
                            var existing = this.windows[id];
                            if (!existing) {
                                var win = document.createElement('div');
                                win.className = 'wm-window';
                                win.dataset.surfaceId = id;
                                win.style.left = (Number(msg.x) || 80) + 'px';
                                win.style.top = (Number(msg.y) || 80) + 'px';
                                win.style.width = (Number(msg.width) || 720) + 'px';
                                win.style.height = (Number(msg.height) || 480) + 'px';
                                var titlebar = document.createElement('div');
                                titlebar.className = 'wm-titlebar';
                                var lights = document.createElement('div');
                                lights.className = 'wm-traffic-lights';
                                ['close', 'minimize', 'maximize'].forEach(function(action) {
                                    var btn = document.createElement('button');
                                    btn.dataset.action = action;
                                    lights.appendChild(btn);
                                });
                                var title = document.createElement('div');
                                title.className = 'wm-title';
                                title.textContent = msg.title || id;
                                var body = document.createElement('div');
                                body.className = 'wm-body';
                                titlebar.appendChild(lights);
                                titlebar.appendChild(title);
                                win.appendChild(titlebar);
                                win.appendChild(body);
                                desktop.appendChild(win);
                                existing = this.windows[id] = { win: win, body: body, title: title, titlebar: titlebar };
                                this.bindDrag(id, win, titlebar);
                                this.bindWindowEvents(id, win, body);
                            } else {
                                existing.title.textContent = msg.title || id;
                            }
                            // Shown first: pills and fades measure the laid-out window.
                            this.focus(id);
                            this.renderBody(id, msg);
                        } else if (msg.type === 'renderWindow' && this.windows[msg.windowId]) {
                            this.renderBody(String(msg.windowId), msg);
                        } else if (msg.type === 'closeWindow' && this.windows[msg.windowId]) {
                            this.closeWindow(String(msg.windowId));
                        }
                    }
                };
            }
        })();
    `;
}

function electronWmMessageScript(msg) {
    const payload = typeof msg.root_attrs === 'string'
        ? Object.assign({}, msg, { rootAttrMap: parseRootAttrs(msg.root_attrs) })
        : msg;
    return electronWmInitScript() + `
        window.__SIMPLE_ELECTRON_WM__.receiveElectronMessage(${JSON.stringify(payload)});
        ({
            count: Object.keys(window.__SIMPLE_ELECTRON_WM__.windows || {}).length,
            text: document.body.innerText,
            html: document.body.innerHTML
        });
    `;
}

function maybeWriteMdiProof(win) {
    if (!process.env.SIMPLE_ELECTRON_MDI_PROOF_PATH || !win) {
        return;
    }
    mdiProofInputFrames = [];
    win.webContents.executeJavaScript(`
            (function() {
                var wm = window.__SIMPLE_ELECTRON_WM__;
                var dragMoved = false;
                var bodyClickRouted = false;
                var bodyInputRouted = false;
                var bodyKeyRouted = false;
                var trafficMinimizeRouted = false;
                var trafficMaximizeRouted = false;
                var trafficCloseRouted = false;
                var appActionControlFound = false;
                var appInputControlFound = false;
                var dragBefore = null;
                var dragAfter = null;
                var taskbarItems = Array.from(document.querySelectorAll('#dock .tab-bar-item'));
                var taskbarIcons = Array.from(document.querySelectorAll('#dock .tab-bar-icon'));
                var taskbarIconsVisible = taskbarIcons.length >= 4 && taskbarIcons.every(function(icon) {
                    var rect = icon.getBoundingClientRect();
                    var style = window.getComputedStyle(icon);
                    return rect.width >= 18 && rect.height >= 18 && style.display !== 'none' && style.visibility !== 'hidden' && style.opacity !== '0';
                });
                var taskbarLabelsVisible = taskbarItems.length >= 4 && taskbarItems.every(function(item) {
                    var label = item.querySelector('.tab-bar-label');
                    if (!label) return false;
                    var rect = label.getBoundingClientRect();
                    var style = window.getComputedStyle(label);
                    return rect.width >= 20 && rect.height >= 10 && style.display !== 'none' && style.visibility !== 'hidden' && style.opacity !== '0';
                });
                if (wm && wm.windows && wm.windows.terminal) {
                    var terminal = wm.windows.terminal.win;
                    var body = wm.windows.terminal.body;
                    var titlebar = terminal.querySelector('.wm-titlebar');
                    dragBefore = { left: parseInt(terminal.style.left || '0', 10) || 0, top: parseInt(terminal.style.top || '0', 10) || 0 };
                if (titlebar && typeof PointerEvent === 'function') {
                    titlebar.dispatchEvent(new PointerEvent('pointerdown', { pointerId: 37, pointerType: 'mouse', isPrimary: true, button: 0, buttons: 1, clientX: dragBefore.left + 12, clientY: dragBefore.top + 12, bubbles: true }));
                    titlebar.dispatchEvent(new PointerEvent('pointermove', { pointerId: 37, pointerType: 'mouse', isPrimary: true, button: 0, buttons: 1, clientX: dragBefore.left + 72, clientY: dragBefore.top + 42, bubbles: true }));
                    document.dispatchEvent(new PointerEvent('pointerup', { pointerId: 37, pointerType: 'mouse', isPrimary: true, button: 0, buttons: 0, clientX: dragBefore.left + 72, clientY: dragBefore.top + 42, bubbles: true }));
                    }
                    dragAfter = { left: parseInt(terminal.style.left || '0', 10) || 0, top: parseInt(terminal.style.top || '0', 10) || 0 };
                    dragMoved = dragAfter.left > dragBefore.left && dragAfter.top > dragBefore.top;
                    if (titlebar && !dragMoved) {
                        titlebar.dispatchEvent(new MouseEvent('mousedown', { button: 0, buttons: 1, clientX: dragBefore.left + 12, clientY: dragBefore.top + 12, bubbles: true }));
                        titlebar.dispatchEvent(new MouseEvent('mousemove', { button: 0, buttons: 1, clientX: dragBefore.left + 72, clientY: dragBefore.top + 42, bubbles: true }));
                        document.dispatchEvent(new MouseEvent('mouseup', { button: 0, buttons: 0, clientX: dragBefore.left + 72, clientY: dragBefore.top + 42, bubbles: true }));
                        dragAfter = { left: parseInt(terminal.style.left || '0', 10) || 0, top: parseInt(terminal.style.top || '0', 10) || 0 };
                        dragMoved = dragAfter.left > dragBefore.left && dragAfter.top > dragBefore.top;
                    }
                    if (body) {
                        var appButton = body.querySelector('[data-action]');
                        appActionControlFound = !!appButton;
                        if (appButton) {
                            var actionName = appButton.getAttribute('data-action') || '';
                            if (typeof PointerEvent === 'function') {
                                appButton.dispatchEvent(new PointerEvent('pointerdown', { pointerId: 41, pointerType: 'mouse', isPrimary: true, button: 0, buttons: 1, clientX: 20, clientY: 20, bubbles: true }));
                                appButton.dispatchEvent(new PointerEvent('pointerup', { pointerId: 41, pointerType: 'mouse', isPrimary: true, button: 0, buttons: 0, clientX: 20, clientY: 20, bubbles: true }));
                            }
                            appButton.dispatchEvent(new MouseEvent('click', { bubbles: true }));
                            bodyClickRouted = !!(wm.lastEvent && wm.lastEvent.kind === 'action' && wm.lastEvent.windowId === 'terminal' && wm.lastEvent.action === actionName);
                        }

                        var appInput = body.querySelector('input[data-target-id]:not([data-simple-titlebar-widget]), textarea[data-target-id]:not([data-simple-titlebar-widget]), select[data-target-id]:not([data-simple-titlebar-widget]), [contenteditable][data-target-id]:not([data-simple-titlebar-widget])');
                        appInputControlFound = !!appInput;
                        if (appInput) {
                            var targetId = appInput.getAttribute('data-target-id') || appInput.id || '';
                            if (appInput.isContentEditable) {
                                appInput.textContent = 'ok';
                            } else {
                                appInput.value = 'ok';
                            }
                            appInput.dispatchEvent(new Event('input', { bubbles: true }));
                            bodyInputRouted = !!(wm.lastEvent && wm.lastEvent.kind === 'input' && wm.lastEvent.windowId === 'terminal' && wm.lastEvent.targetId === targetId && wm.lastEvent.value === 'ok');
                        }
                        body.dispatchEvent(new KeyboardEvent('keydown', { key: 'Enter', bubbles: true }));
                        bodyKeyRouted = !!(wm.lastEvent && wm.lastEvent.kind === 'key' && wm.lastEvent.windowId === 'terminal' && wm.lastEvent.key === 'Enter');
                    }
                    var minimizeButton = terminal.querySelector('.wm-traffic-lights [data-action="minimize"]');
                    var maximizeButton = terminal.querySelector('.wm-traffic-lights [data-action="maximize"]');
                    if (minimizeButton) {
                        minimizeButton.dispatchEvent(new MouseEvent('click', { bubbles: true, cancelable: true }));
                        trafficMinimizeRouted = !!(wm.lastEvent && wm.lastEvent.kind === 'action' && wm.lastEvent.windowId === 'terminal' && wm.lastEvent.action === 'minimize');
                    }
                    if (maximizeButton) {
                        maximizeButton.dispatchEvent(new MouseEvent('click', { bubbles: true, cancelable: true }));
                        trafficMaximizeRouted = !!(wm.lastEvent && wm.lastEvent.kind === 'action' && wm.lastEvent.windowId === 'terminal' && wm.lastEvent.action === 'maximize');
                    }
                    wm.receiveElectronMessage({
                        type: 'openWindow',
                        windowId: 'bridge-proof-close',
                        title: 'Bridge Close Proof',
                        appId: 'proof',
                        x: 24,
                        y: 24,
                        width: 180,
                        height: 120,
                        html: '<button data-action="proof_body_action">Proof</button>'
                    });
                    var closeWin = wm.windows['bridge-proof-close'] && wm.windows['bridge-proof-close'].win;
                    var closeButton = closeWin ? closeWin.querySelector('.wm-traffic-lights [data-action="close"]') : null;
                    if (closeButton) {
                        closeButton.dispatchEvent(new MouseEvent('click', { bubbles: true, cancelable: true }));
                        trafficCloseRouted = !!(wm.lastEvent && wm.lastEvent.kind === 'action' && wm.lastEvent.windowId === 'bridge-proof-close' && wm.lastEvent.action === 'close' && !wm.windows['bridge-proof-close']);
                    }
                }
                return {
            count: window.__SIMPLE_ELECTRON_WM__ ? Object.keys(window.__SIMPLE_ELECTRON_WM__.windows || {}).length : 0,
            text: document.body.innerText,
            hasDesktop: !!document.getElementById('wm-desktop'),
            imageCount: document.querySelectorAll('img.simple-picture').length,
            hasDragRuntime: !!(window.__SIMPLE_ELECTRON_WM__ && window.__SIMPLE_ELECTRON_WM__.bindDrag),
            hasDragEvents: !!(window.__SIMPLE_ELECTRON_WM__ && window.__SIMPLE_ELECTRON_WM__.notifyMove),
            dragMoved: dragMoved,
            hasWindowEventRuntime: !!(wm && wm.bindWindowEvents && wm.sendWindowAction && wm.sendWindowInput && wm.sendWindowMouse),
            appActionControlFound: appActionControlFound,
            appInputControlFound: appInputControlFound,
            bodyClickRouted: bodyClickRouted,
            bodyInputRouted: bodyInputRouted,
            bodyKeyRouted: bodyKeyRouted,
            trafficMinimizeRouted: trafficMinimizeRouted,
            trafficMaximizeRouted: trafficMaximizeRouted,
            trafficCloseRouted: trafficCloseRouted,
            taskbarItemCount: taskbarItems.length,
            taskbarIconCount: taskbarIcons.length,
            taskbarIconsVisible: taskbarIconsVisible,
            taskbarLabelsVisible: taskbarLabelsVisible,
            dragBefore: dragBefore,
            dragAfter: dragAfter,
            htmlRenderable: document.body.innerHTML.indexOf('simple-app-window') >= 0 && document.body.innerHTML.indexOf('<pre class="simple-app-pre">') >= 0
            };
        })();
    `).then(proof => {
        const screenshotPath = process.env.SIMPLE_ELECTRON_MDI_SCREENSHOT_PATH || '';
        const finish = () => {
            proof.bridgeInputFrames = mdiProofInputFrames.slice();
            proof.bridgeIpcFrameCount = proof.bridgeInputFrames.length;
            proof.bridgeBodyActionFrameRouted = proof.bridgeInputFrames.some(frame => frame && frame.surface_id === 'terminal' && frame.event_type === 'action' && frame.value === 'mdi_terminal_action');
            proof.bridgeBodyInputFrameRouted = proof.bridgeInputFrames.some(frame => frame && frame.surface_id === 'terminal' && frame.event_type === 'input' && frame.target_id === 'mdi_terminal_input' && frame.value === 'ok');
            proof.bridgeBodyKeyFrameRouted = proof.bridgeInputFrames.some(frame => frame && frame.surface_id === 'terminal' && frame.event_type === 'key' && frame.key === 'Enter');
            proof.bridgeMouseDownFrameRouted = proof.bridgeInputFrames.some(frame => frame && frame.surface_id === 'terminal' && frame.event_type === 'mouse_down');
            proof.bridgeMouseUpFrameRouted = proof.bridgeInputFrames.some(frame => frame && frame.surface_id === 'terminal' && frame.event_type === 'mouse_up');
            proof.bridgeMinimizeFrameRouted = proof.bridgeInputFrames.some(frame => frame && frame.surface_id === 'terminal' && frame.event_type === 'action' && frame.value === 'minimize');
            proof.bridgeMaximizeFrameRouted = proof.bridgeInputFrames.some(frame => frame && frame.surface_id === 'terminal' && frame.event_type === 'action' && frame.value === 'maximize');
            proof.bridgeCloseFrameRouted = proof.bridgeInputFrames.some(frame => frame && frame.surface_id === 'bridge-proof-close' && frame.event_type === 'action' && frame.value === 'close');
            fs.writeFileSync(process.env.SIMPLE_ELECTRON_MDI_PROOF_PATH, JSON.stringify(proof));
            if (proof.count >= 4 && app) {
                app.quit();
            }
        };
        if (screenshotPath) {
            win.webContents.capturePage().then(image => {
                fs.mkdirSync(path.dirname(screenshotPath), { recursive: true });
                fs.writeFileSync(screenshotPath, image.toPNG());
                proof.screenshotPath = screenshotPath;
                setTimeout(finish, 50);
            }).catch(err => {
                proof.screenshotError = String(err);
                setTimeout(finish, 50);
            });
        } else {
            setTimeout(finish, 50);
        }
    }).catch(err => {
        fs.writeFileSync(process.env.SIMPLE_ELECTRON_MDI_PROOF_PATH, JSON.stringify({ error: String(err) }));
    });
}

function shellUrl() {
    if (options.url) {
        return options.url;
    }
    if ((options.simpleBin || options.simpleApp) && options.entry) {
        return initialShellHtml();
    }
    return `http://localhost:${options.port}`;
}

if (app) app.whenReady().then(() => {
    const platform = process.platform;

    const hideTitle = process.env.SIMPLE_ELECTRON_HIDE_TITLEBAR === '1';
    const lockedTitle = formatElectronWindowTitle(process.env.SIMPLE_ELECTRON_TITLE || 'Simple UI');
    const initialColors = neutralColors(!!(nativeTheme && nativeTheme.shouldUseDarkColors));
    titleBarOverlayEnabled = hideTitle && platform !== 'darwin';
    const winOptions = {
        width: Number(process.env.SIMPLE_ELECTRON_WIDTH) || 960,
        height: Number(process.env.SIMPLE_ELECTRON_HEIGHT) || 640,
        useContentSize: true,
        show: true,
        titleBarStyle: hideTitle ? (platform === 'darwin' ? 'hiddenInset' : 'hidden') : 'default',
        titleBarOverlay: titleBarOverlayEnabled
            ? { color: initialColors.background, symbolColor: initialColors.foreground, height: 28 }
            : undefined,
        backgroundColor: initialColors.background,
        webPreferences: {
            nodeIntegration: false,
            contextIsolation: true,
            preload: path.join(__dirname, 'preload.js')
        },
        title: lockedTitle
    };

    // Platform-specific material support
    if (platform === 'darwin') {
        winOptions.vibrancy = 'sidebar';
    }
    if (platform === 'win32') {
        winOptions.backgroundMaterial = 'mica';
    }

    mainWindow = new BrowserWindow(winOptions);

    // Lock the window title to our backend label: a loaded page's <title>
    // (document.title) otherwise overrides it, hiding which backend rendered.
    mainWindow.on('page-title-updated', (e) => { e.preventDefault(); });
    mainWindow.setTitle(lockedTitle);
    mainWindow.webContents.on('did-finish-load', () => mainWindow.setTitle(lockedTitle));
    if (platform === 'darwin' && app.dock && typeof app.dock.show === 'function') {
        app.dock.show();
    }
    mainWindow.show();
    mainWindow.focus();

    // Optional zoom (e.g. 0.25 = 4x smaller fonts) for the web-render comparison.
    const zoomFactor = Number(process.env.SIMPLE_ELECTRON_ZOOM);
    if (zoomFactor > 0) {
        mainWindow.webContents.on('did-finish-load', () => {
            mainWindow.webContents.setZoomFactor(zoomFactor);
        });
    }

    // Once per loaded page; both ignore a second injection.
    mainWindow.webContents.on('did-finish-load', () => {
        mainWindow.webContents.executeJavaScript(bundledFontsScript()).catch(err => {
            process.stderr.write(`[simple-electron] fonts: ${err}\n`);
        });
        mainWindow.webContents.executeJavaScript(motionRuntimeScript()).catch(err => {
            process.stderr.write(`[simple-electron] motion runtime: ${err}\n`);
        });
    });

    mainWindow.loadURL(shellUrl());
    mainWindow.webContents.once('did-finish-load', () => {
        startSimpleProcess(options);
    });

    // Forward window events to Simple process
    mainWindow.on('resize', () => {
        const [width, height] = mainWindow.getContentSize();
        sendToSimple(commonInputEnvelope('resize', { x: width, y: height }));
    });

    mainWindow.on('closed', () => {
        mainWindow = null;
        sendToSimple(commonInputEnvelope('quit'));
        if (simpleProcess) {
            simpleProcess.kill();
            simpleProcess = null;
        }
    });
});

// IPC handlers for native features
if (ipcMain) ipcMain.handle('show-dialog', async (event, options) => {
    const result = await dialog.showMessageBox(mainWindow, options);
    return result;
});

if (ipcMain) ipcMain.handle('show-open-dialog', async (event, options) => {
    const result = await dialog.showOpenDialog(mainWindow, options);
    return result;
});

if (ipcMain) ipcMain.handle('show-save-dialog', async (event, options) => {
    const result = await dialog.showSaveDialog(mainWindow, options);
    return result;
});

if (ipcMain) ipcMain.handle('show-notification', async (event, { title, body }) => {
    new Notification({ title, body }).show();
});

if (ipcMain) ipcMain.on('simple-input', (event, envelope) => {
    if (process.env.SIMPLE_ELECTRON_MDI_PROOF_PATH) {
        mdiProofInputFrames.push(envelope);
    }
    sendToSimple(envelope);
});

// Stdin/stdout IPC with Simple process
function sendToSimple(msg) {
    if (simpleProcess && simpleProcess.stdin.writable) {
        simpleProcess.stdin.write(JSON.stringify(msg) + '\n');
    }
}

// Handle messages from Simple process (stdout)
function handleSimpleMessage(line) {
    handleSimpleMessageLine(line, mainWindow);
}

if (app) app.on('window-all-closed', () => {
    app.quit();
});

module.exports = {
    applyWindowColors,
    bundledFonts,
    bundledFontsScript,
    commonInputEnvelope,
    electronWmInitScript,
    formatElectronWindowTitle,
    handleSimpleMessageLine,
    parseCliArgs,
    renderEnvelopeMetadata,
    renderEnvelopeScript,
    simpleProcessArgs
};
