use std::sync::atomic::Ordering;

use crate::error::CompileError;
use crate::value::Value;

use super::{
    get_i64, get_bool, get_string, get_pixels, int_value, bool_value, tuple_value, unsupported_window_mutation,
    parse_window_config, set_last_error, StagingBuffer, WindowConfig, NEXT_EVENT_LOOP_ID, EVENT_LOOPS, STAGING_BUFFERS,
    WINDOW_STATES, WINDOW_OWNERS, RuntimeCommand,
};
use super::winit_sffi_thread::{start_event_loop_thread, event_to_handle};

#[cfg(target_os = "macos")]
use super::winit_sffi_thread::{macos_pump, MACOS_PUMP};

/// Shared present path: routes an ARGB pixel buffer to the owning event-loop
/// thread and waits for the presentation result. Used by both
/// `rt_winit_window_present_rgba` (direct pixels) and
/// `rt_winit_window_present_staged` (per-window staging buffer).
fn present_pixels(window_id: i64, width: u32, height: u32, pixels: Vec<u32>) -> Result<bool, CompileError> {
    let Some(el_id) = WINDOW_OWNERS.lock().get(&window_id).copied() else {
        set_last_error(format!("invalid window handle: {window_id}"));
        return Ok(false);
    };
    let (response_tx, response_rx) = crossbeam::channel::bounded(1);
    {
        if let Some(handle) = EVENT_LOOPS.lock().get(&el_id) {
            handle
                .command_tx
                .send(RuntimeCommand::Present {
                    window_id,
                    width,
                    height,
                    pixels,
                    response: response_tx,
                })
                .map_err(|err| super::runtime_error(format!("failed to send present request: {err}")))?;
        }
    } // Release lock before pumping

    // macOS: pump to process present on main thread
    #[cfg(target_os = "macos")]
    for _ in 0..50 {
        macos_pump(el_id);
        if let Ok(result) = response_rx.try_recv() {
            return match result {
                Ok(()) => Ok(true),
                Err(err) => {
                    set_last_error(err);
                    Ok(false)
                }
            };
        }
        std::thread::sleep(std::time::Duration::from_millis(2));
    }

    match response_rx.recv_timeout(std::time::Duration::from_secs(2)) {
        Ok(Ok(())) => Ok(true),
        Ok(Err(err)) => {
            set_last_error(err);
            Ok(false)
        }
        Err(err) => Err(super::runtime_error(format!(
            "failed to receive present response: {err}"
        ))),
    }
}

pub(super) fn dispatch_window(name: &str, args: &[Value]) -> Result<Value, CompileError> {
    match name {
        "rt_winit_event_loop_new" => {
            if !args.is_empty() {
                return Err(super::wrong_arg_count(name, 0, args.len()));
            }
            let id = NEXT_EVENT_LOOP_ID.fetch_add(1, Ordering::SeqCst);
            let handle = start_event_loop_thread(id)?;
            EVENT_LOOPS.lock().insert(id, handle);
            Ok(int_value(id))
        }
        "rt_winit_event_loop_free" => {
            let id = get_i64(args, 0, name)?;
            let Some(handle) = EVENT_LOOPS.lock().remove(&id) else {
                set_last_error(format!("invalid event loop handle: {id}"));
                return Ok(bool_value(false));
            };
            // Clean up macOS pump state BEFORE removing the event loop handle
            // to avoid "tried to run event handler, but no handler was set" warning
            #[cfg(target_os = "macos")]
            MACOS_PUMP.with(|cell| {
                let mut borrow = cell.borrow_mut();
                if let Some(ps) = borrow.as_ref() {
                    if ps.event_loop_id == id {
                        *borrow = None;
                    }
                }
            });
            let _ = handle.command_tx.send(RuntimeCommand::Exit);
            {
                let mut owners = WINDOW_OWNERS.lock();
                let mut staging = STAGING_BUFFERS.lock();
                owners.retain(|window_id, owner| {
                    if *owner == id {
                        staging.remove(window_id);
                        false
                    } else {
                        true
                    }
                });
            }
            WINDOW_STATES.lock().retain(|_, state| state.event_loop_id != id);
            Ok(bool_value(true))
        }
        "rt_winit_event_loop_run_return" => Ok(bool_value(true)),
        "rt_winit_event_loop_poll_events" => {
            let event_loop_id = get_i64(args, 0, name)?;
            let _max_events = get_i64(args, 1, name)?;
            // macOS: pump native events on the main thread
            #[cfg(target_os = "macos")]
            macos_pump(event_loop_id);
            let loops = EVENT_LOOPS.lock();
            if let Some(handle) = loops.get(&event_loop_id) {
                match handle.event_rx.try_recv() {
                    Ok(event) => Ok(int_value(event_to_handle(event))),
                    Err(_) => Ok(int_value(0)),
                }
            } else {
                set_last_error(format!("invalid event loop handle: {event_loop_id}"));
                Ok(int_value(-1))
            }
        }
        "rt_winit_event_loop_wait_events" => {
            let event_loop_id = get_i64(args, 0, name)?;
            let timeout_ms = get_i64(args, 1, name)?;
            #[cfg(target_os = "macos")]
            macos_pump(event_loop_id);
            let loops = EVENT_LOOPS.lock();
            if let Some(handle) = loops.get(&event_loop_id) {
                let timeout = std::time::Duration::from_millis(timeout_ms.max(0) as u64);
                match handle.event_rx.recv_timeout(timeout) {
                    Ok(event) => Ok(int_value(event_to_handle(event))),
                    Err(crossbeam::channel::RecvTimeoutError::Timeout) => Ok(int_value(0)),
                    Err(crossbeam::channel::RecvTimeoutError::Disconnected) => {
                        #[cfg(target_os = "macos")]
                        std::thread::sleep(timeout);
                        Ok(int_value(-1))
                    }
                }
            } else {
                set_last_error(format!("invalid event loop handle: {event_loop_id}"));
                Ok(int_value(-1))
            }
        }
        "rt_winit_window_new" => {
            let event_loop_id = get_i64(args, 0, name)?;
            let mut config = WindowConfig::default();
            config.width = get_i64(args, 1, name)?.max(1) as u32;
            config.height = get_i64(args, 2, name)?.max(1) as u32;
            config.title = get_string(args, 3, name)?;

            #[cfg(target_os = "macos")]
            macos_pump(event_loop_id);

            let (response_tx, response_rx) = crossbeam::channel::bounded(1);
            {
                let loops = EVENT_LOOPS.lock();
                let Some(handle) = loops.get(&event_loop_id) else {
                    set_last_error(format!("invalid event loop handle: {event_loop_id}"));
                    return Ok(int_value(0));
                };
                handle
                    .command_tx
                    .send(RuntimeCommand::CreateWindow {
                        config,
                        response: response_tx,
                    })
                    .map_err(|err| super::runtime_error(format!("failed to send create window request: {err}")))?;
            } // Release EVENT_LOOPS lock before pumping

            // macOS: pump to process the command on the main thread
            #[cfg(target_os = "macos")]
            for _ in 0..200 {
                macos_pump(event_loop_id);
                if let Ok(result) = response_rx.try_recv() {
                    return match result {
                        Ok(window_id) => Ok(int_value(window_id)),
                        Err(err) => {
                            set_last_error(err);
                            Ok(int_value(0))
                        }
                    };
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }

            match response_rx.recv_timeout(std::time::Duration::from_secs(5)) {
                Ok(Ok(window_id)) => Ok(int_value(window_id)),
                Ok(Err(err)) => {
                    set_last_error(err);
                    Ok(int_value(0))
                }
                Err(err) => Err(super::runtime_error(format!(
                    "failed to receive create window response: {err}"
                ))),
            }
        }
        "rt_winit_window_new_with_config" => {
            let event_loop_id = get_i64(args, 0, name)?;
            let config_json = get_string(args, 1, name)?;
            let config = match parse_window_config(&config_json) {
                Ok(config) => config,
                Err(err) => {
                    set_last_error(err);
                    return Ok(int_value(0));
                }
            };
            let loops = EVENT_LOOPS.lock();
            let Some(handle) = loops.get(&event_loop_id) else {
                set_last_error(format!("invalid event loop handle: {event_loop_id}"));
                return Ok(int_value(0));
            };
            let (response_tx, response_rx) = crossbeam::channel::bounded(1);
            handle
                .command_tx
                .send(RuntimeCommand::CreateWindow {
                    config,
                    response: response_tx,
                })
                .map_err(|err| super::runtime_error(format!("failed to send create window request: {err}")))?;
            match response_rx.recv() {
                Ok(Ok(window_id)) => Ok(int_value(window_id)),
                Ok(Err(err)) => {
                    set_last_error(err);
                    Ok(int_value(0))
                }
                Err(err) => Err(super::runtime_error(format!(
                    "failed to receive create window response: {err}"
                ))),
            }
        }
        "rt_winit_window_free" => {
            let window_id = get_i64(args, 0, name)?;
            STAGING_BUFFERS.lock().remove(&window_id);
            if let Some(event_loop_id) = WINDOW_OWNERS.lock().get(&window_id).copied() {
                if let Some(handle) = EVENT_LOOPS.lock().get(&event_loop_id) {
                    let _ = handle.command_tx.send(RuntimeCommand::DestroyWindow { window_id });
                    return Ok(bool_value(true));
                }
            }
            set_last_error(format!("invalid window handle: {window_id}"));
            Ok(bool_value(false))
        }
        "rt_winit_window_request_redraw" => {
            let window_id = get_i64(args, 0, name)?;
            if let Some(event_loop_id) = WINDOW_OWNERS.lock().get(&window_id).copied() {
                if let Some(handle) = EVENT_LOOPS.lock().get(&event_loop_id) {
                    let _ = handle.command_tx.send(RuntimeCommand::RequestRedraw { window_id });
                    return Ok(bool_value(true));
                }
            }
            set_last_error(format!("invalid window handle: {window_id}"));
            Ok(bool_value(false))
        }
        "rt_winit_window_present_rgba" => {
            let window_id = get_i64(args, 0, name)?;
            let width = get_i64(args, 1, name)?.max(1) as u32;
            let height = get_i64(args, 2, name)?.max(1) as u32;
            let pixels = get_pixels(args, 3, name)?;
            Ok(bool_value(present_pixels(window_id, width, height, pixels)?))
        }
        "rt_winit_window_staging_ptr" => {
            let window_id = get_i64(args, 0, name)?;
            let raw_width = get_i64(args, 1, name)?;
            let raw_height = get_i64(args, 2, name)?;
            let (Ok(width), Ok(height)) = (u32::try_from(raw_width), u32::try_from(raw_height)) else {
                return Ok(int_value(0));
            };
            if width == 0 || height == 0 {
                return Ok(int_value(0));
            }
            if !WINDOW_OWNERS.lock().contains_key(&window_id) {
                set_last_error(format!("invalid window handle: {window_id}"));
                return Ok(int_value(0));
            }
            let mut buffers = STAGING_BUFFERS.lock();
            let slot = buffers.entry(window_id).or_insert_with(|| StagingBuffer {
                width: 0,
                height: 0,
                pixels: Vec::new(),
            });
            let Some(want) = (width as usize).checked_mul(height as usize) else {
                return Ok(int_value(0));
            };
            if want > isize::MAX as usize / std::mem::size_of::<u32>() {
                return Ok(int_value(0));
            }
            if slot.pixels.len() != want {
                slot.pixels = vec![0u32; want];
            }
            slot.width = width;
            slot.height = height;
            Ok(int_value(slot.pixels.as_mut_ptr() as usize as i64))
        }
        "rt_winit_window_stage_clear" => {
            let window_id = get_i64(args, 0, name)?;
            let Ok(width) = u32::try_from(get_i64(args, 1, name)?) else {
                return Ok(int_value(0));
            };
            let Ok(height) = u32::try_from(get_i64(args, 2, name)?) else {
                return Ok(int_value(0));
            };
            if width == 0 || height == 0 {
                return Ok(int_value(0));
            }
            let color = get_i64(args, 3, name)? as u32;
            if !WINDOW_OWNERS.lock().contains_key(&window_id) {
                set_last_error(format!("invalid window handle: {window_id}"));
                return Ok(int_value(0));
            }
            let mut buffers = STAGING_BUFFERS.lock();
            let slot = buffers.entry(window_id).or_insert_with(|| StagingBuffer {
                width: 0,
                height: 0,
                pixels: Vec::new(),
            });
            let Some(want) = (width as usize).checked_mul(height as usize) else {
                return Ok(int_value(0));
            };
            if want > isize::MAX as usize / std::mem::size_of::<u32>() {
                return Ok(int_value(0));
            }
            if slot.pixels.len() != want {
                slot.pixels = vec![0u32; want];
            }
            slot.width = width;
            slot.height = height;
            slot.pixels.fill(color);
            Ok(int_value(1))
        }
        "rt_winit_window_stage_fill_rect" => {
            let window_id = get_i64(args, 0, name)?;
            let x = get_i64(args, 1, name)?;
            let y = get_i64(args, 2, name)?;
            let w = get_i64(args, 3, name)?;
            let h = get_i64(args, 4, name)?;
            let color = get_i64(args, 5, name)? as u32;
            let mut buffers = STAGING_BUFFERS.lock();
            let Some(slot) = buffers.get_mut(&window_id) else {
                set_last_error(format!("no staging buffer for window handle: {window_id}"));
                return Ok(int_value(0));
            };
            if slot.pixels.is_empty() || slot.width == 0 || slot.height == 0 {
                return Ok(int_value(0));
            }
            let sw = slot.width as i64;
            let sh = slot.height as i64;
            let x0 = x.max(0).min(sw);
            let y0 = y.max(0).min(sh);
            let x1 = (x + w).max(0).min(sw);
            let y1 = (y + h).max(0).min(sh);
            if x1 <= x0 || y1 <= y0 {
                return Ok(int_value(1));
            }
            for yy in y0 as usize..y1 as usize {
                let start = yy * slot.width as usize + x0 as usize;
                let end = yy * slot.width as usize + x1 as usize;
                slot.pixels[start..end].fill(color);
            }
            Ok(int_value(1))
        }
        "rt_winit_window_present_staged" => {
            let window_id = get_i64(args, 0, name)?;
            let expected_width = get_i64(args, 1, name)?;
            let expected_height = get_i64(args, 2, name)?;
            let (width, height, pixels) = {
                let buffers = STAGING_BUFFERS.lock();
                let Some(slot) = buffers.get(&window_id) else {
                    set_last_error(format!("no staging buffer for window handle: {window_id}"));
                    return Ok(int_value(0));
                };
                if slot.pixels.is_empty() || slot.width == 0 || slot.height == 0 {
                    set_last_error(format!("empty staging buffer for window handle: {window_id}"));
                    return Ok(int_value(0));
                }
                if i64::from(slot.width) != expected_width || i64::from(slot.height) != expected_height {
                    set_last_error(format!("staging dimensions changed for window handle: {window_id}"));
                    return Ok(int_value(0));
                }
                (slot.width, slot.height, slot.pixels.clone())
            }; // Release STAGING_BUFFERS lock before presenting/pumping
            Ok(int_value(if present_pixels(window_id, width, height, pixels)? {
                1
            } else {
                0
            }))
        }
        "rt_winit_window_get_size" | "rt_winit_window_get_inner_size" | "rt_winit_window_get_outer_size" => {
            let window_id = get_i64(args, 0, name)?;
            let states = WINDOW_STATES.lock();
            if let Some(window) = states.get(&window_id) {
                Ok(tuple_value(vec![
                    Value::Int(window.width as i64),
                    Value::Int(window.height as i64),
                ]))
            } else {
                set_last_error(format!("invalid window handle: {window_id}"));
                Ok(tuple_value(vec![Value::Int(0), Value::Int(0)]))
            }
        }
        "rt_winit_window_get_position" => {
            let window_id = get_i64(args, 0, name)?;
            let states = WINDOW_STATES.lock();
            if let Some(window) = states.get(&window_id) {
                Ok(tuple_value(vec![
                    Value::Int(window.x as i64),
                    Value::Int(window.y as i64),
                ]))
            } else {
                set_last_error(format!("invalid window handle: {window_id}"));
                Ok(tuple_value(vec![Value::Int(0), Value::Int(0)]))
            }
        }
        "rt_winit_window_set_size"
        | "rt_winit_window_set_position"
        | "rt_winit_window_set_min_size"
        | "rt_winit_window_set_max_size"
        | "rt_winit_window_set_title"
        | "rt_winit_window_set_visible"
        | "rt_winit_window_set_resizable"
        | "rt_winit_window_set_minimized"
        | "rt_winit_window_set_maximized"
        | "rt_winit_window_set_decorations"
        | "rt_winit_window_set_always_on_top"
        | "rt_winit_window_focus"
        | "rt_winit_window_set_cursor_visible"
        | "rt_winit_window_set_cursor_grab"
        | "rt_winit_window_set_cursor_position" => Ok(unsupported_window_mutation(name)),
        "rt_winit_window_set_fullscreen" => {
            let window_id = get_i64(args, 0, name)?;
            let fullscreen = get_bool(args, 1, name)?;
            let event_loop_id = WINDOW_OWNERS.lock().get(&window_id).copied();
            if let Some(el_id) = event_loop_id {
                let (response_tx, response_rx) = crossbeam::channel::bounded(1);
                {
                    if let Some(handle) = EVENT_LOOPS.lock().get(&el_id) {
                        handle
                            .command_tx
                            .send(RuntimeCommand::SetFullscreen {
                                window_id,
                                fullscreen,
                                response: response_tx,
                            })
                            .map_err(|err| {
                                super::runtime_error(format!("failed to send set_fullscreen request: {err}"))
                            })?;
                    } else {
                        set_last_error(format!("invalid event loop handle: {el_id}"));
                        return Ok(bool_value(false));
                    }
                } // Release EVENT_LOOPS lock before pumping

                // macOS: pump so the mutation runs on the main/event-loop thread.
                #[cfg(target_os = "macos")]
                for _ in 0..50 {
                    macos_pump(el_id);
                    if let Ok(result) = response_rx.try_recv() {
                        return match result {
                            Ok(_) => Ok(bool_value(true)),
                            Err(err) => {
                                set_last_error(err);
                                Ok(bool_value(false))
                            }
                        };
                    }
                    std::thread::sleep(std::time::Duration::from_millis(2));
                }

                return match response_rx.recv_timeout(std::time::Duration::from_secs(2)) {
                    Ok(Ok(_)) => Ok(bool_value(true)),
                    Ok(Err(err)) => {
                        set_last_error(err);
                        Ok(bool_value(false))
                    }
                    Err(err) => Err(super::runtime_error(format!(
                        "failed to receive set_fullscreen response: {err}"
                    ))),
                };
            }
            set_last_error(format!("invalid window handle: {window_id}"));
            Ok(bool_value(false))
        }
        "rt_winit_window_is_visible" => {
            let window_id = get_i64(args, 0, name)?;
            Ok(bool_value(
                WINDOW_STATES.lock().get(&window_id).map(|w| w.visible).unwrap_or(false),
            ))
        }
        "rt_winit_window_is_maximized" => {
            let window_id = get_i64(args, 0, name)?;
            Ok(bool_value(
                WINDOW_STATES
                    .lock()
                    .get(&window_id)
                    .map(|w| w.maximized)
                    .unwrap_or(false),
            ))
        }
        "rt_winit_window_is_fullscreen" => {
            let window_id = get_i64(args, 0, name)?;
            Ok(bool_value(
                WINDOW_STATES
                    .lock()
                    .get(&window_id)
                    .map(|w| w.fullscreen)
                    .unwrap_or(false),
            ))
        }
        "rt_winit_window_id" => {
            let window_id = get_i64(args, 0, name)?;
            Ok(int_value(window_id))
        }
        "rt_winit_window_scale_factor" => {
            let window_id = get_i64(args, 0, name)?;
            Ok(Value::Float(
                WINDOW_STATES
                    .lock()
                    .get(&window_id)
                    .map(|window| window.scale_factor)
                    .unwrap_or(1.0),
            ))
        }
        "rt_winit_window_scale_factor_milli" => {
            let window_id = get_i64(args, 0, name)?;
            Ok(int_value(
                WINDOW_STATES
                    .lock()
                    .get(&window_id)
                    .map(|window| (window.scale_factor * 1000.0).round() as i64)
                    .unwrap_or(-1),
            ))
        }
        "rt_winit_window_inner_width" => {
            let window_id = get_i64(args, 0, name)?;
            Ok(int_value(
                WINDOW_STATES
                    .lock()
                    .get(&window_id)
                    .map(|window| window.width as i64)
                    .unwrap_or(-1),
            ))
        }
        "rt_winit_window_inner_height" => {
            let window_id = get_i64(args, 0, name)?;
            Ok(int_value(
                WINDOW_STATES
                    .lock()
                    .get(&window_id)
                    .map(|window| window.height as i64)
                    .unwrap_or(-1),
            ))
        }
        "rt_winit_window_position_x" => {
            let window_id = get_i64(args, 0, name)?;
            Ok(int_value(
                WINDOW_STATES
                    .lock()
                    .get(&window_id)
                    .map(|window| window.x as i64)
                    .unwrap_or(i64::MIN),
            ))
        }
        "rt_winit_window_position_y" => {
            let window_id = get_i64(args, 0, name)?;
            Ok(int_value(
                WINDOW_STATES
                    .lock()
                    .get(&window_id)
                    .map(|window| window.y as i64)
                    .unwrap_or(i64::MIN),
            ))
        }
        "rt_winit_window_surface_kind"
        | "rt_winit_window_surface_display"
        | "rt_winit_window_surface_window" => {
            let _window_id = get_i64(args, 0, name)?;
            Ok(int_value(0))
        }
        _ => Err(super::unknown_function(name)),
    }
}
