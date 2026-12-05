//! In-process Simple Embedded Runtime Bridge for Tauri 2 (Desktop & Mobile).
//!
//! Routes physical mobile (`cfg!(mobile)`) and explicit in-process desktop runs
//! (`SIMPLE_TAURI_RUNTIME_MODE=in_process`) through an in-process session
//! bridge instead of spawning a child simple subprocess.
//!
//! Subprocess mode remains available when explicitly selected on desktop or
//! simulator development (`SIMPLE_TAURI_RUNTIME_MODE=subprocess` or default desktop).
//!
//! Exposes versioned C ABI (`EMBEDDED_RUNTIME_ABI_VERSION = 1`) extern hooks
//! alongside safe Rust methods and incremental DOM/UI patch envelope emission.

use std::collections::HashMap;
use std::ffi::{c_char, CStr};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

use serde::{Deserialize, Serialize};

/// Frozen versioned C ABI matching `common.ui.embedded_runtime.EMBEDDED_RUNTIME_ABI_VERSION`.
pub const EMBEDDED_RUNTIME_ABI_VERSION: u32 = 1;

static NEXT_SESSION_ID: AtomicU64 = AtomicU64::new(1);
static C_ABI_REGISTRY: OnceLock<Mutex<HashMap<u64, EmbeddedRuntimeBridge>>> = OnceLock::new();

fn c_abi_registry() -> &'static Mutex<HashMap<u64, EmbeddedRuntimeBridge>> {
    C_ABI_REGISTRY.get_or_init(|| Mutex::new(HashMap::new()))
}

// ---------------------------------------------------------------------------
// Execution Mode Routing
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RuntimeExecutionMode {
    InProcess,
    Subprocess,
}

/// Resolve runtime execution mode cleanly from target platform + env override.
///
/// - `SIMPLE_TAURI_RUNTIME_MODE=in_process` (or `in-process`) forces `InProcess`.
/// - `SIMPLE_TAURI_RUNTIME_MODE=subprocess` preserves `Subprocess` when
///   explicitly selected (desktop or simulator dev).
/// - Otherwise mobile (`cfg!(mobile)`) defaults to `InProcess` and desktop
///   defaults to `Subprocess`.
pub fn resolve_runtime_mode(is_mobile: bool, env_mode: Option<&str>) -> RuntimeExecutionMode {
    if let Some(raw) = env_mode {
        let normalized = raw.trim().to_ascii_lowercase();
        match normalized.as_str() {
            "in_process" | "in-process" | "embedded" => return RuntimeExecutionMode::InProcess,
            "subprocess" => return RuntimeExecutionMode::Subprocess,
            _ => {}
        }
    }
    if is_mobile {
        RuntimeExecutionMode::InProcess
    } else {
        RuntimeExecutionMode::Subprocess
    }
}

/// Return `true` when this Tauri shell launch should run in-process via `EmbeddedRuntimeBridge`.
pub fn should_use_in_process_runtime() -> bool {
    let env_mode = std::env::var("SIMPLE_TAURI_RUNTIME_MODE").ok();
    resolve_runtime_mode(cfg!(mobile), env_mode.as_deref()) == RuntimeExecutionMode::InProcess
}

// ---------------------------------------------------------------------------
// Lifecycle, Config & Incremental DOM Patch Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EmbeddedLifecycleState {
    Uninitialized,
    Active,
    Suspended,
    ShutDown,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EmbeddedSessionConfig {
    pub app_id: String,
    pub entry_module: String,
    pub platform: String,
    pub gui_backend: String,
    pub width: u32,
    pub height: u32,
    pub scale_permille: u32,
    pub initial_state: String,
}

impl Default for EmbeddedSessionConfig {
    fn default() -> Self {
        Self {
            app_id: "com.simple.ui".to_string(),
            entry_module: "src/app/ui.tauri/tauri_entry.spl".to_string(),
            platform: if cfg!(target_os = "ios") {
                "ios".to_string()
            } else if cfg!(target_os = "android") {
                "android".to_string()
            } else {
                "desktop".to_string()
            },
            gui_backend: "tauri-webview".to_string(),
            width: 390,
            height: 844,
            scale_permille: 3000,
            initial_state: String::new(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EmbeddedStateSnapshot {
    pub abi_version: u32,
    pub app_id: String,
    pub revision: u64,
    pub payload: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DomPatchOp {
    SetText,
    SetAttr,
    RemoveAttr,
    ReplaceHtml,
    FullDocument,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DomPatchEntry {
    pub op: DomPatchOp,
    pub selector: String,
    pub attr_name: String,
    pub value: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DomPatchEnvelope {
    pub abi_version: u32,
    pub session_id: u64,
    pub revision: u64,
    pub surface_id: String,
    pub is_full_replace: bool,
    pub patches: Vec<DomPatchEntry>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EmbeddedEventResult {
    pub handled: bool,
    pub dirty: bool,
    pub revision: u64,
    pub next_state: String,
    pub action_name: String,
    pub patch_envelope: Option<DomPatchEnvelope>,
}

// ---------------------------------------------------------------------------
// In-Process Runtime Bridge
// ---------------------------------------------------------------------------

#[derive(Debug)]
pub struct EmbeddedRuntimeBridge {
    config: EmbeddedSessionConfig,
    session_id: u64,
    lifecycle: EmbeddedLifecycleState,
    revision: u64,
    state_payload: String,
    last_rendered_html: String,
    snapshot_token: String,
    dirty: bool,
}

impl EmbeddedRuntimeBridge {
    /// Initialize a new active in-process bridge session pinned to `EMBEDDED_RUNTIME_ABI_VERSION`.
    pub fn new(mut config: EmbeddedSessionConfig) -> Self {
        if config.width == 0 {
            config.width = 1;
        }
        if config.height == 0 {
            config.height = 1;
        }
        if config.scale_permille == 0 {
            config.scale_permille = 1000;
        }
        let session_id = NEXT_SESSION_ID.fetch_add(1, Ordering::SeqCst);
        let initial_state = config.initial_state.clone();
        Self {
            config,
            session_id,
            lifecycle: EmbeddedLifecycleState::Active,
            revision: 0,
            state_payload: initial_state,
            last_rendered_html: String::new(),
            snapshot_token: String::new(),
            dirty: false,
        }
    }

    pub fn from_entry(
        app_id: &str,
        entry_module: Option<&str>,
        initial_state: Option<&str>,
    ) -> Self {
        let mut cfg = EmbeddedSessionConfig::default();
        if !app_id.trim().is_empty() {
            cfg.app_id = app_id.to_string();
        }
        if let Some(entry) = entry_module {
            if !entry.trim().is_empty() {
                cfg.entry_module = entry.to_string();
            }
        }
        if let Some(state) = initial_state {
            cfg.initial_state = state.to_string();
        }
        Self::new(cfg)
    }

    pub fn abi_version(&self) -> u32 {
        EMBEDDED_RUNTIME_ABI_VERSION
    }

    pub fn session_id(&self) -> u64 {
        self.session_id
    }

    pub fn lifecycle_state(&self) -> EmbeddedLifecycleState {
        self.lifecycle
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    pub fn config(&self) -> &EmbeddedSessionConfig {
        &self.config
    }

    pub fn is_dirty(&self) -> bool {
        self.dirty
    }

    /// Generate the initial WebView HTML document for in-process startup.
    pub fn initial_render_html(&mut self, base_shell_html: &str) -> String {
        let doc = if !self.config.initial_state.trim().is_empty()
            && self.config.initial_state.contains('<')
        {
            self.config.initial_state.clone()
        } else {
            base_shell_html.to_string()
        };
        self.last_rendered_html = doc.clone();
        self.dirty = false;
        doc
    }

    /// Dispatch a UI event in-process and emit a minimal incremental DOM patch envelope.
    pub fn dispatch_event(
        &mut self,
        event_kind: &str,
        target_id: &str,
        payload: &str,
        x: f64,
        y: f64,
    ) -> EmbeddedEventResult {
        if self.lifecycle != EmbeddedLifecycleState::Active || event_kind.trim().is_empty() {
            return EmbeddedEventResult {
                handled: false,
                dirty: false,
                revision: self.revision,
                next_state: self.state_payload.clone(),
                action_name: match self.lifecycle {
                    EmbeddedLifecycleState::Suspended => "session-suspended".to_string(),
                    EmbeddedLifecycleState::ShutDown => "session-shut-down".to_string(),
                    _ => "event-ignored".to_string(),
                },
                patch_envelope: None,
            };
        }

        self.revision += 1;
        self.dirty = true;
        let action_name = if payload.is_empty() {
            event_kind.to_string()
        } else {
            format!("{}:{}", event_kind, payload)
        };
        self.state_payload = format!(
            "{}:{}={}@{:.0},{:.0}#{}",
            event_kind, target_id, payload, x, y, self.revision
        );

        let selector = if target_id.trim().is_empty() {
            "#app".to_string()
        } else if target_id.starts_with('#')
            || target_id.starts_with('.')
            || target_id.starts_with('[')
        {
            target_id.to_string()
        } else {
            format!(r#"[data-target-id="{}"]"#, escape_attr_value(target_id))
        };

        let mut patches = vec![DomPatchEntry {
            op: DomPatchOp::SetAttr,
            selector: "#app".to_string(),
            attr_name: "data-embedded-revision".to_string(),
            value: self.revision.to_string(),
        }];
        if !target_id.trim().is_empty() && !payload.is_empty() {
            patches.push(DomPatchEntry {
                op: DomPatchOp::SetAttr,
                selector,
                attr_name: "data-last-action".to_string(),
                value: action_name.clone(),
            });
        }

        let envelope = DomPatchEnvelope {
            abi_version: EMBEDDED_RUNTIME_ABI_VERSION,
            session_id: self.session_id,
            revision: self.revision,
            surface_id: "main".to_string(),
            is_full_replace: false,
            patches,
        };

        EmbeddedEventResult {
            handled: true,
            dirty: true,
            revision: self.revision,
            next_state: self.state_payload.clone(),
            action_name,
            patch_envelope: Some(envelope),
        }
    }

    /// Compute an incremental DOM patch envelope (avoiding full HTML rebuild on targeted updates).
    pub fn render_snapshot(
        &mut self,
        surface_id: &str,
        next_html: &str,
        dirty_selector: Option<&str>,
        dirty_text: Option<&str>,
    ) -> DomPatchEnvelope {
        if self.last_rendered_html == next_html && dirty_selector.is_none() {
            self.dirty = false;
            return DomPatchEnvelope {
                abi_version: EMBEDDED_RUNTIME_ABI_VERSION,
                session_id: self.session_id,
                revision: self.revision,
                surface_id: surface_id.to_string(),
                is_full_replace: false,
                patches: Vec::new(),
            };
        }

        if !self.last_rendered_html.is_empty() {
            if let (Some(sel), Some(txt)) = (dirty_selector, dirty_text) {
                if !sel.trim().is_empty() {
                    self.last_rendered_html = next_html.to_string();
                    self.dirty = false;
                    return DomPatchEnvelope {
                        abi_version: EMBEDDED_RUNTIME_ABI_VERSION,
                        session_id: self.session_id,
                        revision: self.revision,
                        surface_id: surface_id.to_string(),
                        is_full_replace: false,
                        patches: vec![DomPatchEntry {
                            op: DomPatchOp::SetText,
                            selector: sel.to_string(),
                            attr_name: String::new(),
                            value: txt.to_string(),
                        }],
                    };
                }
            }
        }

        self.last_rendered_html = next_html.to_string();
        self.dirty = false;
        DomPatchEnvelope {
            abi_version: EMBEDDED_RUNTIME_ABI_VERSION,
            session_id: self.session_id,
            revision: self.revision,
            surface_id: surface_id.to_string(),
            is_full_replace: true,
            patches: vec![DomPatchEntry {
                op: DomPatchOp::FullDocument,
                selector: "#app".to_string(),
                attr_name: String::new(),
                value: next_html.to_string(),
            }],
        }
    }

    /// Suspend the in-process runtime session and return a state snapshot token.
    pub fn suspend(&mut self) -> String {
        if self.lifecycle == EmbeddedLifecycleState::ShutDown {
            return String::new();
        }
        self.lifecycle = EmbeddedLifecycleState::Suspended;
        self.snapshot_token = format!("snap-v1-{}-{}", self.session_id, self.revision);
        self.snapshot_token.clone()
    }

    /// Resume a suspended session and mark the frame dirty for redraw.
    pub fn resume(&mut self) -> bool {
        if self.lifecycle != EmbeddedLifecycleState::Suspended {
            return false;
        }
        self.lifecycle = EmbeddedLifecycleState::Active;
        self.dirty = true;
        true
    }

    /// Capture a versioned state snapshot for host persistence.
    pub fn save_state(&self) -> EmbeddedStateSnapshot {
        EmbeddedStateSnapshot {
            abi_version: EMBEDDED_RUNTIME_ABI_VERSION,
            app_id: self.config.app_id.clone(),
            revision: self.revision,
            payload: self.state_payload.clone(),
        }
    }

    /// Shut down the in-process session and release transient HTML state.
    pub fn shutdown(&mut self) {
        self.lifecycle = EmbeddedLifecycleState::ShutDown;
        self.last_rendered_html.clear();
        self.dirty = false;
    }

    /// Build minimal JavaScript that applies `DomPatchEnvelope` inside the WebView.
    pub fn dom_patch_eval_script(envelope: &DomPatchEnvelope) -> String {
        let json = serde_json::to_string(envelope).unwrap_or_else(|_| "{}".to_string());
        format!(
            r#"(function(env){{
                window.__SIMPLE_LAST_DOM_PATCH__ = env;
                if (!env || !Array.isArray(env.patches)) return;
                for (var i = 0; i < env.patches.length; i++) {{
                    var p = env.patches[i];
                    var el = p.selector ? document.querySelector(p.selector) : document.getElementById('app');
                    if (!el && p.op === 'full_document') el = document.getElementById('app');
                    if (!el) continue;
                    if (p.op === 'set_text') {{
                        el.textContent = p.value || '';
                    }} else if (p.op === 'set_attr') {{
                        if (p.attr_name) el.setAttribute(p.attr_name, p.value || '');
                    }} else if (p.op === 'remove_attr') {{
                        if (p.attr_name) el.removeAttribute(p.attr_name);
                    }} else if (p.op === 'replace_html' || p.op === 'full_document') {{
                        el.innerHTML = p.value || '';
                    }}
                }}
            }})({});"#,
            json
        )
    }
}

fn escape_attr_value(raw: &str) -> String {
    raw.replace('\\', "\\\\").replace('"', "\\\"")
}

// ---------------------------------------------------------------------------
// Versioned C ABI Extern Hooks (`EMBEDDED_RUNTIME_ABI_VERSION = 1`)
// ---------------------------------------------------------------------------

fn c_str_opt(ptr: *const c_char) -> Option<String> {
    if ptr.is_null() {
        return None;
    }
    // SAFETY: Caller passed a non-null C string pointer for the duration of the FFI call.
    let cstr = unsafe { CStr::from_ptr(ptr) };
    Some(cstr.to_string_lossy().into_owned())
}

#[no_mangle]
pub extern "C" fn simple_tauri_embedded_abi_version() -> u32 {
    EMBEDDED_RUNTIME_ABI_VERSION
}

#[no_mangle]
pub extern "C" fn simple_tauri_embedded_init(
    app_id_ptr: *const c_char,
    entry_ptr: *const c_char,
    width: u32,
    height: u32,
) -> u64 {
    let Some(app_id) = c_str_opt(app_id_ptr) else {
        return 0;
    };
    if app_id.trim().is_empty() {
        return 0;
    }
    let entry_module = c_str_opt(entry_ptr).unwrap_or_default();
    let mut cfg = EmbeddedSessionConfig::default();
    cfg.app_id = app_id;
    if !entry_module.trim().is_empty() {
        cfg.entry_module = entry_module;
    }
    cfg.width = if width > 0 { width } else { 1 };
    cfg.height = if height > 0 { height } else { 1 };

    let bridge = EmbeddedRuntimeBridge::new(cfg);
    let id = bridge.session_id();
    if let Ok(mut guard) = c_abi_registry().lock() {
        guard.insert(id, bridge);
        id
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn simple_tauri_embedded_dispatch(
    session_id: u64,
    kind_ptr: *const c_char,
    target_ptr: *const c_char,
    payload_ptr: *const c_char,
) -> i32 {
    let Some(kind) = c_str_opt(kind_ptr) else {
        return -1;
    };
    let target = c_str_opt(target_ptr).unwrap_or_default();
    let payload = c_str_opt(payload_ptr).unwrap_or_default();
    let Ok(mut guard) = c_abi_registry().lock() else {
        return -1;
    };
    let Some(bridge) = guard.get_mut(&session_id) else {
        return -1;
    };
    let res = bridge.dispatch_event(&kind, &target, &payload, 0.0, 0.0);
    if res.handled {
        0
    } else {
        -1
    }
}

#[no_mangle]
pub extern "C" fn simple_tauri_embedded_suspend(session_id: u64) -> i32 {
    let Ok(mut guard) = c_abi_registry().lock() else {
        return -1;
    };
    let Some(bridge) = guard.get_mut(&session_id) else {
        return -1;
    };
    if bridge.suspend().is_empty() {
        -1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn simple_tauri_embedded_resume(session_id: u64) -> i32 {
    let Ok(mut guard) = c_abi_registry().lock() else {
        return -1;
    };
    let Some(bridge) = guard.get_mut(&session_id) else {
        return -1;
    };
    if bridge.resume() {
        0
    } else {
        -1
    }
}

#[no_mangle]
pub extern "C" fn simple_tauri_embedded_revision(session_id: u64) -> u64 {
    let Ok(guard) = c_abi_registry().lock() else {
        return 0;
    };
    guard.get(&session_id).map(|b| b.revision()).unwrap_or(0)
}

#[no_mangle]
pub extern "C" fn simple_tauri_embedded_shutdown(session_id: u64) -> i32 {
    let Ok(mut guard) = c_abi_registry().lock() else {
        return -1;
    };
    if let Some(mut bridge) = guard.remove(&session_id) {
        bridge.shutdown();
        0
    } else {
        -1
    }
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::CString;

    #[test]
    fn runtime_mode_routes_mobile_in_process_and_preserves_explicit_subprocess() {
        assert_eq!(
            resolve_runtime_mode(true, None),
            RuntimeExecutionMode::InProcess
        );
        assert_eq!(
            resolve_runtime_mode(false, None),
            RuntimeExecutionMode::Subprocess
        );
        assert_eq!(
            resolve_runtime_mode(false, Some("in_process")),
            RuntimeExecutionMode::InProcess
        );
        assert_eq!(
            resolve_runtime_mode(false, Some("in-process")),
            RuntimeExecutionMode::InProcess
        );
        assert_eq!(
            resolve_runtime_mode(true, Some("subprocess")),
            RuntimeExecutionMode::Subprocess
        );
        assert_eq!(
            resolve_runtime_mode(false, Some("subprocess")),
            RuntimeExecutionMode::Subprocess
        );
    }

    #[test]
    fn bridge_lifecycle_and_incremental_dom_patch_round_trip() {
        let mut bridge = EmbeddedRuntimeBridge::from_entry(
            "com.simple.mobile",
            Some("src/app/ui.tauri/tauri_entry.spl"),
            None,
        );
        assert_eq!(bridge.abi_version(), 1);
        assert_eq!(bridge.lifecycle_state(), EmbeddedLifecycleState::Active);

        let first = bridge.render_snapshot("main", "<div>hello</div>", None, None);
        assert!(first.is_full_replace);
        assert_eq!(first.patches.len(), 1);
        assert_eq!(first.patches[0].op, DomPatchOp::FullDocument);

        let unchanged = bridge.render_snapshot("main", "<div>hello</div>", None, None);
        assert!(!unchanged.is_full_replace);
        assert!(unchanged.patches.is_empty());

        let ev = bridge.dispatch_event("action", "btn_inc", "increment", 12.0, 34.0);
        assert!(ev.handled);
        assert!(ev.dirty);
        assert_eq!(ev.revision, 1);
        let ev_patch = ev.patch_envelope.expect("event should emit patch");
        assert!(!ev_patch.is_full_replace);

        let incremental = bridge.render_snapshot(
            "main",
            "<div>count: 1</div>",
            Some("#counter"),
            Some("count: 1"),
        );
        assert!(!incremental.is_full_replace);
        assert_eq!(incremental.patches.len(), 1);
        assert_eq!(incremental.patches[0].op, DomPatchOp::SetText);
        assert_eq!(incremental.patches[0].selector, "#counter");
        assert_eq!(incremental.patches[0].value, "count: 1");

        let js = EmbeddedRuntimeBridge::dom_patch_eval_script(&incremental);
        assert!(js.contains("set_text"));
        assert!(js.contains("el.textContent"));

        let token = bridge.suspend();
        assert!(token.starts_with("snap-v1-"));
        assert_eq!(bridge.lifecycle_state(), EmbeddedLifecycleState::Suspended);
        let blocked = bridge.dispatch_event("tap", "btn_inc", "", 0.0, 0.0);
        assert!(!blocked.handled);

        assert!(bridge.resume());
        assert_eq!(bridge.lifecycle_state(), EmbeddedLifecycleState::Active);
        assert!(bridge.is_dirty());

        let snap = bridge.save_state();
        assert_eq!(snap.abi_version, 1);
        assert_eq!(snap.app_id, "com.simple.mobile");
        assert_eq!(snap.revision, 1);

        bridge.shutdown();
        assert_eq!(bridge.lifecycle_state(), EmbeddedLifecycleState::ShutDown);
    }

    #[test]
    fn c_abi_extern_hooks_handle_valid_and_null_inputs() {
        assert_eq!(simple_tauri_embedded_abi_version(), 1);
        assert_eq!(
            simple_tauri_embedded_init(std::ptr::null(), std::ptr::null(), 390, 844),
            0
        );

        let app_id = CString::new("com.simple.cabi").unwrap();
        let entry = CString::new("src/main.spl").unwrap();
        let sid = simple_tauri_embedded_init(app_id.as_ptr(), entry.as_ptr(), 390, 844);
        assert!(sid > 0);

        let kind = CString::new("tap").unwrap();
        let target = CString::new("btn").unwrap();
        let payload = CString::new("ok").unwrap();
        assert_eq!(
            simple_tauri_embedded_dispatch(sid, kind.as_ptr(), target.as_ptr(), payload.as_ptr()),
            0
        );
        assert_eq!(simple_tauri_embedded_revision(sid), 1);
        assert_eq!(simple_tauri_embedded_suspend(sid), 0);
        assert_eq!(
            simple_tauri_embedded_dispatch(sid, kind.as_ptr(), target.as_ptr(), payload.as_ptr()),
            -1
        );
        assert_eq!(simple_tauri_embedded_resume(sid), 0);
        assert_eq!(simple_tauri_embedded_shutdown(sid), 0);
        assert_eq!(simple_tauri_embedded_shutdown(sid), -1);
    }
}
