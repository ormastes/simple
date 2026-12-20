use std::collections::HashMap;
use std::num::NonZeroU32;
use std::sync::Arc;
use std::thread;
use winit::dpi::PhysicalSize;
use winit::event::{Event, WindowEvent};
use winit::event_loop::{EventLoop, EventLoopProxy};
use winit::keyboard::PhysicalKey;
use winit::window::{Fullscreen, Window, WindowLevel};
use softbuffer::{Context, Surface};
#[cfg(all(target_os = "linux", not(target_family = "wasm")))]
use winit::platform::wayland::EventLoopBuilderExtWayland;
#[cfg(all(target_os = "linux", not(target_family = "wasm")))]
use winit::platform::x11::EventLoopBuilderExtX11;
#[cfg(target_os = "windows")]
use winit::platform::windows::EventLoopBuilderExtWindows;
#[cfg(target_os = "macos")]
#[allow(deprecated)] // reason: winit API deprecated upstream; migration tracked, not blocking this release
use winit::platform::pump_events::EventLoopExtPumpEvents;
#[cfg(target_os = "macos")]
use winit::platform::macos::{ActivationPolicy, EventLoopBuilderExtMacOS};
#[cfg(target_os = "macos")]
use std::cell::RefCell;

use crate::error::CompileError;
use super::super::common::error_utils::runtime_error;

use super::{
    EventLoopHandle, RuntimeCommand, RuntimeEvent, ThreadState, UserEvent, WindowConfig, WindowRuntimeState,
    WindowState, WINDOW_OWNERS, WINDOW_STATES, NEXT_EVENT_ID, EVENTS,
};
use super::winit_sffi_input::{keycode_to_simple, mouse_button_to_simple};

/// macOS pump state — stored in thread_local since EventLoop is !Send on macOS.
#[cfg(target_os = "macos")]
pub(super) struct MacOSPumpState {
    pub(super) event_loop: EventLoop<UserEvent>,
    pub(super) state: ThreadState,
    pub(super) event_loop_id: i64,
    pub(super) proxy: EventLoopProxy<UserEvent>,
    pub(super) command_rx: crossbeam::channel::Receiver<RuntimeCommand>,
}

#[cfg(target_os = "macos")]
thread_local! {
    pub(super) static MACOS_PUMP: RefCell<Option<MacOSPumpState>> = const { RefCell::new(None) };
}

/// macOS: pump pending events (called from dispatch on poll_events).
#[cfg(target_os = "macos")]
pub(super) fn macos_pump(event_loop_id: i64) {
    MACOS_PUMP.with(|cell| {
        let mut borrow = cell.borrow_mut();
        if let Some(ps) = borrow.as_mut() {
            if ps.event_loop_id != event_loop_id {
                return;
            }
            // Forward pending commands to event loop via proxy
            while let Ok(cmd) = ps.command_rx.try_recv() {
                let _ = ps.proxy.send_event(UserEvent::Command(cmd));
            }
            #[allow(deprecated)] // reason: winit API deprecated upstream; migration tracked, not blocking this release
            let _ = ps
                .event_loop
                .pump_events(Some(std::time::Duration::from_millis(1)), |event, target| match event {
                    Event::UserEvent(UserEvent::Command(command)) => {
                        handle_command(command, ps.event_loop_id, &mut ps.state, target)
                    }
                    Event::WindowEvent { window_id, event } => {
                        handle_window_event(window_id, event, &mut ps.state)
                    }
                    _ => {}
                });
        }
    });
}

pub(super) fn forward_commands(
    command_rx: crossbeam::channel::Receiver<RuntimeCommand>,
    proxy: EventLoopProxy<UserEvent>,
) {
    while let Ok(command) = command_rx.recv() {
        let should_exit = matches!(command, RuntimeCommand::Exit);
        if proxy.send_event(UserEvent::Command(command)).is_err() {
            break;
        }
        if should_exit {
            break;
        }
    }
}

pub(super) fn handle_command(
    command: RuntimeCommand,
    event_loop_id: i64,
    state: &mut ThreadState,
    target: &winit::event_loop::ActiveEventLoop,
) {
    match command {
        RuntimeCommand::CreateWindow { config, response } => {
            let mut attrs = Window::default_attributes()
                .with_title(config.title.clone())
                .with_inner_size(PhysicalSize::new(config.width, config.height))
                .with_resizable(config.resizable)
                .with_decorations(config.decorations)
                .with_transparent(config.transparent)
                .with_visible(config.visible)
                .with_maximized(config.maximized)
                .with_window_level(if config.always_on_top {
                    WindowLevel::AlwaysOnTop
                } else {
                    WindowLevel::Normal
                });
            if config.fullscreen {
                attrs = attrs.with_fullscreen(Some(Fullscreen::Borderless(None)));
            }

            let result = target
                .create_window(attrs)
                .map_err(|err| format!("failed to create window: {err:?}"))
                .and_then(|window| {
                    let window = Arc::new(window);
                    window.set_visible(true);
                    window.focus_window();
                    window.set_ime_allowed(true);
                    if let (Some(w), Some(h)) = (config.min_width, config.min_height) {
                        window.set_min_inner_size(Some(PhysicalSize::new(w, h)));
                    }
                    if let (Some(w), Some(h)) = (config.max_width, config.max_height) {
                        window.set_max_inner_size(Some(PhysicalSize::new(w, h)));
                    }

                    let context = Context::new(window.clone())
                        .map_err(|err| format!("failed to create surface context: {err:?}"))?;
                    let mut surface = Surface::new(&context, window.clone())
                        .map_err(|err| format!("failed to create surface: {err:?}"))?;
                    let nz_width = NonZeroU32::new(config.width.max(1)).unwrap();
                    let nz_height = NonZeroU32::new(config.height.max(1)).unwrap();
                    surface
                        .resize(nz_width, nz_height)
                        .map_err(|err| format!("failed to resize surface: {err:?}"))?;

                    let window_id = state.next_window_id;
                    state.next_window_id += 1;
                    let mut runtime_state = WindowRuntimeState::from_config(event_loop_id, &config);
                    runtime_state.scale_factor = window.scale_factor();
                    if let Ok(pos) = window.outer_position() {
                        runtime_state.x = pos.x;
                        runtime_state.y = pos.y;
                    }
                    WINDOW_OWNERS.lock().insert(window_id, event_loop_id);
                    WINDOW_STATES.lock().insert(window_id, runtime_state);

                    state.windows.insert(
                        window_id,
                        WindowState {
                            window,
                            _context: context,
                            surface,
                            width: config.width,
                            height: config.height,
                            committed_width: 0,
                            committed_height: 0,
                            committed_pixels: Vec::new(),
                        },
                    );
                    Ok(window_id)
                });
            let _ = response.send(result);
        }
        RuntimeCommand::DestroyWindow { window_id } => {
            state.windows.remove(&window_id);
            WINDOW_OWNERS.lock().remove(&window_id);
            WINDOW_STATES.lock().remove(&window_id);
            if state.windows.is_empty() {
                target.exit();
            }
        }
        RuntimeCommand::Present {
            window_id,
            width,
            height,
            pixels,
            response,
        } => {
            let result = if let Some(window_state) = state.windows.get_mut(&window_id) {
                let res = present_surface_pixels(
                    window_id,
                    &window_state.window,
                    &mut window_state.surface,
                    &mut window_state.width,
                    &mut window_state.height,
                    width,
                    height,
                    &pixels,
                );
                if res.is_ok() {
                    window_state.committed_width = width;
                    window_state.committed_height = height;
                    window_state.committed_pixels = pixels;
                }
                res
            } else {
                Err(format!("invalid window handle: {window_id}"))
            };
            let _ = response.send(result);
        }
        RuntimeCommand::RequestRedraw { window_id } => {
            if let Some(window_state) = state.windows.get(&window_id) {
                window_state.window.request_redraw();
            }
        }
        RuntimeCommand::SetFullscreen {
            window_id,
            fullscreen,
            response,
        } => {
            let result = if let Some(window_state) = state.windows.get(&window_id) {
                // Window mutations must run on the event-loop/main thread (macOS).
                if fullscreen {
                    window_state.window.set_fullscreen(Some(Fullscreen::Borderless(None)));
                } else {
                    window_state.window.set_fullscreen(None);
                }
                // Report the (best-effort) size after the transition; on macOS the
                // resize may still be settling, so the authoritative width/height is
                // also refreshed from Present/Resized handling. Update the persisted
                // fullscreen flag immediately so is_fullscreen() reflects the request.
                let size = window_state.window.inner_size();
                if let Some(runtime) = WINDOW_STATES.lock().get_mut(&window_id) {
                    runtime.fullscreen = fullscreen;
                    runtime.width = size.width.max(1);
                    runtime.height = size.height.max(1);
                }
                Ok((size.width.max(1), size.height.max(1)))
            } else {
                Err(format!("invalid window handle: {window_id}"))
            };
            let _ = response.send(result);
        }
        RuntimeCommand::Exit => {
            state.windows.clear();
            target.exit();
        }
    }
}

pub(super) fn blit_committed_pixels(
    dst: &mut [u32],
    dst_w: u32,
    dst_h: u32,
    src: &[u32],
    src_w: u32,
    src_h: u32,
) -> bool {
    let (dw, dh, sw, sh) = (dst_w as usize, dst_h as usize, src_w as usize, src_h as usize);
    if dw == 0 || dh == 0 || sw == 0 || sh == 0 {
        return false;
    }
    let Some(dst_len) = dw.checked_mul(dh) else {
        return false;
    };
    let Some(src_len) = sw.checked_mul(sh) else {
        return false;
    };
    if dst.len() != dst_len || src.len() != src_len {
        return false;
    }
    if dw == sw && dh == sh {
        dst.copy_from_slice(src);
        return true;
    }
    for dy in 0..dh {
        let sy = dy * sh / dh;
        for dx in 0..dw {
            let sx = dx * sw / dw;
            dst[dy * dw + dx] = src[sy * sw + sx];
        }
    }
    true
}

fn present_surface_pixels(
    window_id: i64,
    window: &Window,
    surface: &mut Surface<Arc<Window>, Arc<Window>>,
    cur_width: &mut u32,
    cur_height: &mut u32,
    width: u32,
    height: u32,
    pixels: &[u32],
) -> Result<(), String> {
    let win_size = window.inner_size();
    let surf_w = win_size.width.max(1);
    let surf_h = win_size.height.max(1);
    let nz_sw = NonZeroU32::new(surf_w).unwrap();
    let nz_sh = NonZeroU32::new(surf_h).unwrap();
    if *cur_width != surf_w || *cur_height != surf_h {
        surface
            .resize(nz_sw, nz_sh)
            .map_err(|err| format!("failed to resize surface: {err:?}"))?;
        *cur_width = surf_w;
        *cur_height = surf_h;
        if let Some(runtime) = WINDOW_STATES.lock().get_mut(&window_id) {
            runtime.width = surf_w;
            runtime.height = surf_h;
        }
    }

    let mut buffer = surface
        .buffer_mut()
        .map_err(|err| format!("failed to map backbuffer: {err:?}"))?;

    let _ = blit_committed_pixels(&mut buffer, surf_w, surf_h, pixels, width.max(1), height.max(1));
    buffer
        .present()
        .map_err(|err| format!("failed to present buffer: {err:?}"))
}

pub(super) fn handle_window_event(
    window_id: winit::window::WindowId,
    event: WindowEvent,
    state: &mut ThreadState,
) {
    let mapped_id = state
        .windows
        .iter()
        .find(|(_, ws)| ws.window.id() == window_id)
        .map(|(id, _)| *id);

    let Some(runtime_window_id) = mapped_id else {
        return;
    };

    let event_value = match event {
        WindowEvent::RedrawRequested => {
            if let Some(window_state) = state.windows.get_mut(&runtime_window_id) {
                if !window_state.committed_pixels.is_empty()
                    && window_state.committed_width > 0
                    && window_state.committed_height > 0
                {
                    let _ = present_surface_pixels(
                        runtime_window_id,
                        &window_state.window,
                        &mut window_state.surface,
                        &mut window_state.width,
                        &mut window_state.height,
                        window_state.committed_width,
                        window_state.committed_height,
                        &window_state.committed_pixels,
                    );
                }
            }
            None
        }
        WindowEvent::CloseRequested => Some(RuntimeEvent::CloseRequested {
            window_id: runtime_window_id,
        }),
        WindowEvent::Resized(size) => {
            if let Some(runtime) = WINDOW_STATES.lock().get_mut(&runtime_window_id) {
                runtime.width = size.width;
                runtime.height = size.height;
            }
            Some(RuntimeEvent::WindowResized {
                window_id: runtime_window_id,
                width: size.width as i64,
                height: size.height as i64,
            })
        }
        WindowEvent::Moved(position) => {
            if let Some(runtime) = WINDOW_STATES.lock().get_mut(&runtime_window_id) {
                runtime.x = position.x;
                runtime.y = position.y;
            }
            Some(RuntimeEvent::WindowMoved {
                window_id: runtime_window_id,
                x: position.x as i64,
                y: position.y as i64,
            })
        }
        WindowEvent::Focused(focused) => {
            if let Some(runtime) = WINDOW_STATES.lock().get_mut(&runtime_window_id) {
                runtime.focused = focused;
                if !focused {
                    runtime.modifiers = 0;
                }
            }
            Some(RuntimeEvent::WindowFocused {
                window_id: runtime_window_id,
                focused,
            })
        }
        WindowEvent::ModifiersChanged(mods) => {
            let st = mods.state();
            let mask: i64 = (if st.shift_key() { 1 } else { 0 })
                | (if st.control_key() { 2 } else { 0 })
                | (if st.alt_key() { 4 } else { 0 })
                | (if st.super_key() { 8 } else { 0 });
            if let Some(runtime) = WINDOW_STATES.lock().get_mut(&runtime_window_id) {
                runtime.modifiers = mask;
            }
            None
        }
        WindowEvent::ScaleFactorChanged { scale_factor, .. } => {
            if let Some(runtime) = WINDOW_STATES.lock().get_mut(&runtime_window_id) {
                runtime.scale_factor = scale_factor;
            }
            Some(RuntimeEvent::WindowScaleFactorChanged {
                window_id: runtime_window_id,
                scale_factor,
            })
        }
        WindowEvent::KeyboardInput { event, .. } => {
            let pressed = event.state == winit::event::ElementState::Pressed;
            let modifiers = WINDOW_STATES
                .lock()
                .get(&runtime_window_id)
                .map(|r| r.modifiers)
                .unwrap_or(0);
            let committed_text = event
                .text
                .as_ref()
                .map(|s| s.to_string())
                .filter(|s| !s.is_empty() && !s.chars().any(|c| c < ' ' || c == '\x7f'));
            if let PhysicalKey::Code(code) = event.physical_key {
                if let Some(keycode) = keycode_to_simple(code) {
                    let _ = state.event_tx.send(RuntimeEvent::KeyboardInput {
                        window_id: runtime_window_id,
                        scancode: keycode,
                        keycode,
                        pressed,
                        modifiers,
                        text: committed_text.clone(),
                    });
                }
            }
            if pressed {
                if let Some(text_val) = committed_text {
                    let _ = state.event_tx.send(RuntimeEvent::TextInput {
                        window_id: runtime_window_id,
                        text: text_val,
                        modifiers,
                    });
                }
            }
            None
        }
        WindowEvent::Ime(ime) => {
            let modifiers = WINDOW_STATES
                .lock()
                .get(&runtime_window_id)
                .map(|r| r.modifiers)
                .unwrap_or(0);
            match ime {
                winit::event::Ime::Commit(s) if !s.is_empty() => Some(RuntimeEvent::TextInput {
                    window_id: runtime_window_id,
                    text: s,
                    modifiers,
                }),
                winit::event::Ime::Preedit(s, cursor) => {
                    let (cursor_start, cursor_end) = match cursor {
                        Some((start, end)) => (start as i64, end as i64),
                        None => (-1, -1),
                    };
                    Some(RuntimeEvent::ImePreedit {
                        window_id: runtime_window_id,
                        text: s,
                        cursor_start,
                        cursor_end,
                    })
                }
                _ => None,
            }
        }
        WindowEvent::CursorMoved { position, .. } => {
            if let Some(runtime) = WINDOW_STATES.lock().get_mut(&runtime_window_id) {
                runtime.cursor_x = position.x as i32;
                runtime.cursor_y = position.y as i32;
            }
            Some(RuntimeEvent::MouseMoved {
                window_id: runtime_window_id,
                x: position.x,
                y: position.y,
            })
        }
        WindowEvent::MouseInput {
            state: button_state,
            button,
            ..
        } => Some(RuntimeEvent::MouseButton {
            window_id: runtime_window_id,
            button: mouse_button_to_simple(button),
            pressed: button_state == winit::event::ElementState::Pressed,
        }),
        WindowEvent::MouseWheel { delta, .. } => {
            let (x, y) = match delta {
                winit::event::MouseScrollDelta::LineDelta(dx, dy) => (dx as f64, dy as f64),
                winit::event::MouseScrollDelta::PixelDelta(pos) => (pos.x, pos.y),
            };
            Some(RuntimeEvent::MouseWheel {
                window_id: runtime_window_id,
                x,
                y,
            })
        }
        _ => None,
    };

    if let Some(event_value) = event_value {
        let _ = state.event_tx.send(event_value);
    }
}

pub(super) fn event_to_handle(event: RuntimeEvent) -> i64 {
    use std::sync::atomic::Ordering;
    let handle = NEXT_EVENT_ID.fetch_add(1, Ordering::SeqCst);
    EVENTS.lock().insert(handle, event);
    handle
}

pub(super) fn event_window_id(event: &RuntimeEvent) -> i64 {
    match event {
        RuntimeEvent::WindowResized { window_id, .. }
        | RuntimeEvent::WindowMoved { window_id, .. }
        | RuntimeEvent::CloseRequested { window_id }
        | RuntimeEvent::WindowFocused { window_id, .. }
        | RuntimeEvent::WindowScaleFactorChanged { window_id, .. }
        | RuntimeEvent::KeyboardInput { window_id, .. }
        | RuntimeEvent::TextInput { window_id, .. }
        | RuntimeEvent::ImePreedit { window_id, .. }
        | RuntimeEvent::MouseButton { window_id, .. }
        | RuntimeEvent::MouseMoved { window_id, .. }
        | RuntimeEvent::MouseWheel { window_id, .. } => *window_id,
    }
}

pub(super) fn start_event_loop_thread(event_loop_id: i64) -> Result<EventLoopHandle, CompileError> {
    let (command_tx, command_rx) = crossbeam::channel::unbounded::<RuntimeCommand>();
    let (event_tx, event_rx) = crossbeam::channel::unbounded::<RuntimeEvent>();

    // macOS: create EventLoop on current thread (must be main thread via SIMPLE_GUI=1)
    // and use pump_events for non-blocking polling.
    #[cfg(target_os = "macos")]
    {
        let mut builder = EventLoop::<UserEvent>::with_user_event();
        builder
            .with_activation_policy(ActivationPolicy::Regular)
            .with_activate_ignoring_other_apps(true);
        let event_loop = builder
            .build()
            .map_err(|err| runtime_error(format!("failed to create event loop: {err:?}")))?;

        let proxy = event_loop.create_proxy();
        // macOS: NO forward_commands thread — macos_pump handles forwarding inline

        MACOS_PUMP.with(|cell| {
            *cell.borrow_mut() = Some(MacOSPumpState {
                event_loop,
                state: ThreadState {
                    next_window_id: 1,
                    windows: HashMap::new(),
                    event_tx,
                },
                event_loop_id,
                proxy,
                command_rx,
            });
        });

        // macOS: pump the freshly-built event loop several times BEFORE any window
        // is created so that applicationDidFinishLaunching fires (dispatching
        // NewEvents(Init) + Resumed). winit only delivers these once the loop is
        // pumped; creating a window before the app finishes launching makes macOS
        // create it but never display it. The MACOS_PUMP borrow_mut taken inside
        // the `.with` closure above has already dropped, so macos_pump can borrow.
        for _ in 0..20 {
            macos_pump(event_loop_id);
            std::thread::sleep(std::time::Duration::from_millis(5));
        }

        return Ok(EventLoopHandle { command_tx, event_rx });
    }

    // Linux/Windows: spawn EventLoop on dedicated thread (original path)
    #[cfg(not(target_os = "macos"))]
    {
        let (ready_tx, ready_rx) = crossbeam::channel::bounded::<Result<(), String>>(1);

        thread::Builder::new()
            .name(format!("simple-winit-{event_loop_id}"))
            .spawn(move || {
                let mut builder = EventLoop::<UserEvent>::with_user_event();
                #[cfg(all(target_os = "linux", not(target_family = "wasm")))]
                {
                    EventLoopBuilderExtWayland::with_any_thread(&mut builder, true);
                    EventLoopBuilderExtX11::with_any_thread(&mut builder, true);
                }
                #[cfg(target_os = "windows")]
                {
                    EventLoopBuilderExtWindows::with_any_thread(&mut builder, true);
                }
                let event_loop = match builder.build() {
                    Ok(loop_handle) => loop_handle,
                    Err(err) => {
                        let _ = ready_tx.send(Err(format!("failed to create event loop: {err:?}")));
                        return;
                    }
                };

                let proxy = event_loop.create_proxy();
                let _ = ready_tx.send(Ok(()));

                thread::spawn(move || forward_commands(command_rx, proxy));

                let mut state = ThreadState {
                    next_window_id: 1,
                    windows: HashMap::new(),
                    event_tx,
                };

                let _ = event_loop.run(move |event, target| match event {
                    Event::UserEvent(UserEvent::Command(command)) => {
                        handle_command(command, event_loop_id, &mut state, target)
                    }
                    Event::WindowEvent { window_id, event } => {
                        handle_window_event(window_id, event, &mut state)
                    }
                    Event::AboutToWait => {}
                    _ => {}
                });
            })
            .map_err(|err| runtime_error(format!("failed to spawn event loop thread: {err}")))?;

        match ready_rx.recv() {
            Ok(Ok(())) => Ok(EventLoopHandle { command_tx, event_rx }),
            Ok(Err(err)) => Err(runtime_error(err)),
            Err(err) => Err(runtime_error(format!("failed to initialize event loop: {err}"))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::blit_committed_pixels;

    #[test]
    fn redraw_blit_replays_committed_pixels_and_scales_cleanly() {
        let src = [0xFF102030u32, 0xFF405060, 0xFF708090, 0xFFA0B0C0];
        let mut same = [0u32; 4];
        assert!(blit_committed_pixels(&mut same, 2, 2, &src, 2, 2));
        assert_eq!(same, src);

        let mut scaled = [0u32; 16];
        assert!(blit_committed_pixels(&mut scaled, 4, 4, &src, 2, 2));
        assert_eq!(scaled[0], 0xFF102030);
        assert_eq!(scaled[3], 0xFF405060);
        assert_eq!(scaled[12], 0xFF708090);
        assert_eq!(scaled[15], 0xFFA0B0C0);

        let mut bad = [0u32; 3];
        assert!(!blit_committed_pixels(&mut bad, 2, 2, &src, 2, 2));
    }
}
