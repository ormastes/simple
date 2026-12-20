// Electron launcher for Pure-Simple Web Browser (JS + SimpleScript + AgentScript).
//
// Usage:
//   Interactive window:
//     electron tools/electron-shell/pure_simple_js_browser_app.js [--captures <dir>] [--workspace <dir>] [--simple-bin <path>] [--simple-lib <dir>] [--overlay-root <dir>]
//   Offscreen quick boot smoke check:
//     electron tools/electron-shell/pure_simple_js_browser_app.js --smoke [--captures <dir>]
//   Full interactive smoke check (click, <select>, wheel, drag, SimpleScript, Triple-Engine, eval_agent, A2UI Caret):
//     electron tools/electron-shell/pure_simple_js_browser_app.js --smoke-interactive [--captures <dir>] [--simple-bin <path>]

const { app, BrowserWindow, ipcMain } = require("electron");
const fs = require("fs");
const os = require("os");
const path = require("path");
const { spawn } = require("child_process");

app.commandLine.appendSwitch("force-color-profile", "srgb");

function hasFlag(flag) {
  return process.argv.includes(flag);
}

function argValue(flag, fallback) {
  const idx = process.argv.indexOf(flag);
  if (idx >= 0 && idx + 1 < process.argv.length) {
    return process.argv[idx + 1];
  }
  return fallback;
}

function loadJsonSafe(p, fallback) {
  try {
    return JSON.parse(fs.readFileSync(p, "utf8"));
  } catch (_) {
    return fallback;
  }
}

function resolveCapturesDir() {
  const explicit = argValue("--captures", process.env.SIMPLE_BROWSER_CAPTURES_DIR || "");
  if (explicit) {
    return path.resolve(explicit);
  }
  const repoBuildDir = path.resolve(__dirname, "../../build/html_layout_compare");
  if (fs.existsSync(path.join(repoBuildDir, "all_suites_manifest.json"))) {
    return repoBuildDir;
  }
  const brainRoot = path.join(os.homedir(), ".gemini/antigravity-cli/brain");
  if (fs.existsSync(brainRoot)) {
    try {
      for (const entry of fs.readdirSync(brainRoot)) {
        const candidate = path.join(brainRoot, entry, "scratch/html_layout_compare");
        if (fs.existsSync(path.join(candidate, "all_suites_manifest.json"))) {
          return candidate;
        }
      }
    } catch (_err) {
      // Ignore unreadable brain directories.
    }
  }
  return repoBuildDir;
}

function resolveSimpleRunner(capturesDir, workspaceDir) {
  const explicitBin = argValue("--simple-bin", process.env.SIMPLE_BIN || "");
  const explicitLib = argValue("--simple-lib", process.env.SIMPLE_LIB || "");
  const explicitRoot = argValue("--overlay-root", "");
  const explicitDaemon = argValue("--daemon-spl", "");

  let bin = explicitBin;
  if (!bin) {
    const candidates = [
      path.join(workspaceDir, "bin/simple"),
      path.join(workspaceDir, "bin/release/aarch64-apple-darwin-macho/simple"),
      path.join(workspaceDir, "bin/release/darwin-aarch64/simple"),
      path.join(workspaceDir, "src/compiler_rust/target/bootstrap/simple"),
      path.resolve(capturesDir, "../browser_demo/SimpleWebBrowser.app/Contents/MacOS/SimpleWebBrowser"),
    ];
    for (const cand of candidates) {
      if (fs.existsSync(cand)) {
        bin = cand;
        break;
      }
    }
  }

  let simpleLib = explicitLib;
  if (!simpleLib) {
    const libCandidates = [
      path.join(capturesDir, "_work_overlay_root/src"),
      path.resolve(capturesDir, "../_overlay_src"),
      path.join(workspaceDir, "src"),
    ];
    for (const cand of libCandidates) {
      if (fs.existsSync(cand)) {
        simpleLib = cand;
        break;
      }
    }
  }

  let overlayRoot = explicitRoot;
  if (!overlayRoot) {
    const rootCandidates = [
      path.join(capturesDir, "_overlay_root"),
      path.resolve(capturesDir, "../_overlay_root"),
    ];
    for (const cand of rootCandidates) {
      if (fs.existsSync(cand)) {
        overlayRoot = cand;
        break;
      }
    }
    if (!overlayRoot) {
      overlayRoot = workspaceDir;
    }
  }

  let daemonSpl = explicitDaemon ? path.resolve(explicitDaemon) : "";
  if (!daemonSpl) {
    const daemonCandidates = [
      path.join(__dirname, "pure_simple_browser_daemon.spl"),
      path.join(overlayRoot, "pure_simple_browser_daemon.spl"),
      path.join(capturesDir, "pure_simple_browser_daemon.spl"),
    ];
    for (const cand of daemonCandidates) {
      if (fs.existsSync(cand)) {
        daemonSpl = cand;
        break;
      }
    }
  }

  return { bin, simpleLib, overlayRoot, daemonSpl };
}

const IS_SMOKE = hasFlag("--smoke") || hasFlag("--headless");
const IS_SMOKE_INTERACTIVE = hasFlag("--smoke-interactive");
const IS_OFFSCREEN = IS_SMOKE || IS_SMOKE_INTERACTIVE;
const WORKSPACE_DIR = path.resolve(argValue("--workspace", path.resolve(__dirname, "../..")));
const CAPTURES_DIR = resolveCapturesDir();
const IPC_DIR = path.resolve(argValue("--ipc-dir", path.join(CAPTURES_DIR, "ipc_browser")));
const REQ_PATH = path.join(IPC_DIR, "req.json");
const RESP_PATH = path.join(IPC_DIR, "resp.json");
const READY_PATH = path.join(IPC_DIR, "ready.json");
const FRAME_PATH = path.join(IPC_DIR, "frame.png");
const LIVE_PNG_OUT = argValue("--live-png", "");
const RUNNER = resolveSimpleRunner(CAPTURES_DIR, WORKSPACE_DIR);

if (IS_OFFSCREEN && app.dock) {
  app.dock.hide();
}

let daemonProc = null;
let reqSeq = 0;
let queueChain = Promise.resolve();

function startDaemon() {
  if (!RUNNER.bin || !RUNNER.daemonSpl) {
    throw new Error(`Missing runner binary (${RUNNER.bin}) or daemon (${RUNNER.daemonSpl})`);
  }
  fs.mkdirSync(CAPTURES_DIR, { recursive: true });
  fs.mkdirSync(IPC_DIR, { recursive: true });
  try { fs.unlinkSync(READY_PATH); } catch (_) {}
  try { fs.unlinkSync(RESP_PATH); } catch (_) {}
  try { fs.unlinkSync(REQ_PATH); } catch (_) {}

  const env = Object.assign({}, process.env, {
    SIMPLE_BROWSER_CAPTURES_DIR: CAPTURES_DIR,
    SIMPLE_BROWSER_IPC_DIR: IPC_DIR,
  });
  let launchDaemonSpl = RUNNER.daemonSpl;
  if (RUNNER.simpleLib) {
    env.SIMPLE_LIB = RUNNER.simpleLib;
    const repoSrc = path.join(WORKSPACE_DIR, "src");
    if (path.resolve(RUNNER.simpleLib) !== path.resolve(repoSrc)) {
      const stagedDaemon = path.join(IPC_DIR, "pure_simple_browser_daemon.spl");
      fs.copyFileSync(RUNNER.daemonSpl, stagedDaemon);
      launchDaemonSpl = stagedDaemon;
    }
  }
  daemonProc = spawn(RUNNER.bin, [launchDaemonSpl, "--mode=interpreter", "--memory-limit=2G"], {
    cwd: RUNNER.overlayRoot,
    env,
    stdio: ["ignore", "pipe", "pipe"],
  });
  const outStream = fs.createWriteStream(path.join(IPC_DIR, "daemon.log"));
  daemonProc.stdout.pipe(outStream);
  daemonProc.stderr.pipe(outStream);
  daemonProc.on("exit", () => { daemonProc = null; });
}

function stopDaemon() {
  if (daemonProc) {
    try {
      reqSeq += 1;
      const tmp = REQ_PATH + ".tmp";
      fs.writeFileSync(tmp, JSON.stringify({ seq: reqSeq, cmd: "quit" }), "utf8");
      fs.renameSync(tmp, REQ_PATH);
    } catch (_) {}
    const proc = daemonProc;
    daemonProc = null;
    setTimeout(() => {
      try { proc.kill("SIGTERM"); } catch (_) {}
    }, 250);
  }
}

function waitForReady(timeoutMs = 90000) {
  const t0 = Date.now();
  return new Promise((resolve, reject) => {
    const tick = () => {
      const ready = loadJsonSafe(READY_PATH, null);
      if (ready && ready.ready) {
        const resp = loadJsonSafe(RESP_PATH, {});
        resolve(resp);
        return;
      }
      if (!daemonProc) {
        reject(new Error("Daemon exited before ready"));
        return;
      }
      if (Date.now() - t0 > timeoutMs) {
        reject(new Error("Timeout waiting for pure_simple_browser_daemon ready.json"));
        return;
      }
      setTimeout(tick, 100);
    };
    tick();
  });
}

function sendDaemonCmd(payload, timeoutMs = 45000) {
  queueChain = queueChain.then(async () => {
    await waitForReady(90000);
    reqSeq += 1;
    const seq = reqSeq;
    const outPayload = Object.assign({}, payload, { seq });
    if (outPayload.cmd === "load_html" && typeof outPayload.html === "string") {
      const htmlTmp = path.join(IPC_DIR, "req_html.txt.tmp");
      const htmlPath = path.join(IPC_DIR, "req_html.txt");
      fs.writeFileSync(htmlTmp, outPayload.html, "utf8");
      fs.renameSync(htmlTmp, htmlPath);
      delete outPayload.html;
      outPayload.html_file = "req_html.txt";
    }
    const tmp = REQ_PATH + ".tmp";
    fs.writeFileSync(tmp, JSON.stringify(outPayload), "utf8");
    fs.renameSync(tmp, REQ_PATH);
    const t0 = Date.now();
    return new Promise((resolve, reject) => {
      const poll = () => {
        const resp = loadJsonSafe(RESP_PATH, null);
        if (resp && resp.seq === seq) {
          resolve(resp);
          return;
        }
        if (Date.now() - t0 > timeoutMs) {
          reject(new Error(`Timeout waiting for daemon seq ${seq} (${payload.cmd})`));
          return;
        }
        setTimeout(poll, 40);
      };
      poll();
    });
  });
  return queueChain;
}

ipcMain.handle("get-initial-state", async () => {
  const bootResp = await waitForReady(90000);
  const msManifest = loadJsonSafe(path.join(CAPTURES_DIR, "multi_script/multi_script_manifest.json"), []);
  const evManifest = loadJsonSafe(path.join(CAPTURES_DIR, "sys_events/sys_events_manifest.json"), { scenarios: [] });
  const suiteManifest = loadJsonSafe(path.join(CAPTURES_DIR, "all_suites_manifest.json"), {});
  const srcHtml = fs.existsSync(path.join(CAPTURES_DIR, "live_js_input.html"))
    ? fs.readFileSync(path.join(CAPTURES_DIR, "live_js_input.html"), "utf8")
    : "";
  const cleanCap = CAPTURES_DIR.replace(/\/+$/, "");
  return {
    bootResp,
    framePath: FRAME_PATH,
    capturesBaseUrl: "file://" + encodeURI(cleanCap) + "/",
    msManifest,
    evManifest: evManifest.scenarios || evManifest,
    famousPages: suiteManifest.famous || [],
    liquidPages: suiteManifest.liquid || [],
    fallbackHtml: srcHtml,
  };
});

ipcMain.handle("daemon-cmd", async (_ev, payload) => {
  return sendDaemonCmd(payload);
});

app.whenReady().then(() => {
  startDaemon();
  const win = new BrowserWindow({
    width: 1360,
    height: 860,
    title: "Pure-Simple Web Browser — Live JS + SimpleScript + AgentScript",
    backgroundColor: "#060912",
    show: !IS_OFFSCREEN,
    webPreferences: {
      preload: path.join(__dirname, "pure_simple_js_browser_preload.js"),
      contextIsolation: true,
      nodeIntegration: false,
      backgroundThrottling: false,
    },
  });
  win.loadFile(path.join(__dirname, "pure_simple_js_browser.html"));

  win.webContents.once("did-finish-load", async () => {
    if (!IS_OFFSCREEN) {
      console.log(`[pure-simple-js-browser] ready (captures=${CAPTURES_DIR})`);
      return;
    }
    try {
      await waitForReady(90000);
      if (IS_SMOKE && !IS_SMOKE_INTERACTIVE) {
        const booted = await win.webContents.executeJavaScript(`(async () => {
          if (window.__browserBootPromise) await window.__browserBootPromise;
          const img = document.getElementById("live-frame");
          return {
            bootOk: true,
            liveImgOk: !!(img && img.complete && img.naturalWidth > 0),
          };
        })()`);
        if (!booted || !booted.bootOk || !booted.liveImgOk) {
          console.error("[pure-simple-js-browser] smoke FAIL", JSON.stringify(booted));
          stopDaemon();
          win.destroy();
          app.exit(1);
          return;
        }
        console.log("[pure-simple-js-browser] smoke PASS", JSON.stringify(booted));
        stopDaemon();
        win.destroy();
        app.quit();
        return;
      }

      const res = await win.webContents.executeJavaScript(`(async () => {
        if (window.__browserBootPromise) await window.__browserBootPromise;
        const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
        await sleep(300);

        const checkImg = (img) => img && img.complete && img.naturalWidth > 0;
        const liveImgOk = checkImg(document.getElementById("live-frame"));

        // 1. Real button click inside viewport via IPC bridge
        const rClick = await window.__testSendViewportClick(80, 90);
        // 2. Select click + select_value emerald
        const rSelClick = await window.__testSendViewportClick(100, 194);
        const rSel = await window.__testSelectValue(rSelClick.select_id || "mode-select", "emerald");
        // 3. Wheel scroll over scroll container
        const rWheel = await window.__testWheel(350, 115, 0, 48);
        // 4. Drag floating window titlebar
        const rDrag = await window.__testDrag(340, 206, 170, 170);

        // 5. Switch to ms01..ms04 tabs and verify 0 broken images
        const brokenImages = [];
        for (const tabBtn of Array.from(document.querySelectorAll(".tab"))) {
          if (tabBtn.dataset.t && tabBtn.dataset.t.startsWith("ms_")) {
            tabBtn.click();
            await sleep(200);
            for (const im of Array.from(document.querySelectorAll("#viewport img"))) {
              if (!checkImg(im)) {
                brokenImages.push({ tab: tabBtn.dataset.t, src: im.getAttribute("src") });
              }
            }
          }
        }
        // Switch back to live and test SimpleScript + AgentScript + Triple-Engine + A2UI Caret presets
        document.querySelector('[data-t="live"]').click();
        await sleep(150);
        const rSSLoad = await window.__testLoadPreset("playground_ss");
        const rSSClick = await window.__testSendViewportClick(80, 90);
        const rTripleLoad = await window.__testLoadPreset("playground_triple");
        const rAgentEval = await window.__testEvalAgent('set_text #btn-status "agent-eval-ok"\\nlog "agent:live-eval"');
        const rA2uiCaret = await window.__testLoadPreset("a2ui_caret");

        return {
          liveImgOk,
          brokenImages,
          clickLogs: rClick.logs,
          clickHit: rClick.hit_id,
          selCount: (rSelClick.select_options || []).length,
          selLogs: rSel.logs,
          wheelScroll: rWheel.scroll_tops,
          wheelLogs: rWheel.logs,
          dragLogs: rDrag.logs,
          dragExecMs: rDrag.exec_ms,
          dragMs: rDrag.render_ms,
          ssClickLogs: rSSClick.logs,
          ssOk: rSSLoad.ok && rSSClick.ok,
          tripleLogs: rTripleLoad.logs,
          tripleReceipts: rTripleLoad.agent_receipts,
          agentEvalLogs: rAgentEval.logs,
          agentEvalReceipts: rAgentEval.agent_receipts,
          a2uiCaretOk: rA2uiCaret.ok && (rA2uiCaret.logs || []).includes("a2ui:caret-surface-ready"),
        };
      })()`);

      console.log("[pure-simple-js-browser] interactive-smoke result:", JSON.stringify(res));
      const ok =
        res &&
        res.liveImgOk &&
        res.brokenImages.length === 0 &&
        res.clickLogs.includes("click:1") &&
        res.selCount === 3 &&
        res.selLogs.includes("change:emerald") &&
        Array.isArray(res.wheelScroll) &&
        res.wheelScroll.length > 0 &&
        res.wheelScroll[0] > 0 &&
        res.dragLogs.some((l) => l.startsWith("up:")) &&
        res.ssOk &&
        res.ssClickLogs.includes("click:1") &&
        Array.isArray(res.tripleLogs) &&
        res.tripleLogs.includes("triple:js") &&
        res.tripleLogs.includes("triple:ss") &&
        res.tripleLogs.includes("triple:agent") &&
        Array.isArray(res.agentEvalLogs) &&
        res.agentEvalLogs.includes("agent:live-eval") &&
        res.a2uiCaretOk;
      if (!ok) {
        console.error("[pure-simple-js-browser] interactive-smoke FAIL");
        stopDaemon();
        win.destroy();
        app.exit(1);
        return;
      }
      if (fs.existsSync(FRAME_PATH)) {
        fs.copyFileSync(FRAME_PATH, path.join(CAPTURES_DIR, "pure_simple_js_browser_live.png"));
        if (LIVE_PNG_OUT) {
          fs.copyFileSync(FRAME_PATH, path.resolve(LIVE_PNG_OUT));
        }
      }
      console.log("[pure-simple-js-browser] interactive-smoke PASS");
      stopDaemon();
      win.destroy();
      app.quit();
    } catch (err) {
      console.error("[pure-simple-js-browser] interactive-smoke ERROR:", err);
      stopDaemon();
      win.destroy();
      app.exit(1);
    }
  });
});

app.on("before-quit", stopDaemon);
app.on("window-all-closed", () => {
  stopDaemon();
  app.quit();
});
