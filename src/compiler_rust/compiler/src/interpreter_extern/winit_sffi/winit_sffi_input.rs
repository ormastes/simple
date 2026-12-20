use winit::keyboard::KeyCode;

use crate::error::CompileError;
use crate::value::Value;

use super::{get_i64, int_value, tuple_value, bool_value, EVENTS, RuntimeEvent};

pub(super) fn keycode_to_simple(code: KeyCode) -> Option<i64> {
    Some(match code {
        // Letters (ASCII uppercase)
        KeyCode::KeyA => 65,
        KeyCode::KeyB => 66,
        KeyCode::KeyC => 67,
        KeyCode::KeyD => 68,
        KeyCode::KeyE => 69,
        KeyCode::KeyF => 70,
        KeyCode::KeyG => 71,
        KeyCode::KeyH => 72,
        KeyCode::KeyI => 73,
        KeyCode::KeyJ => 74,
        KeyCode::KeyK => 75,
        KeyCode::KeyL => 76,
        KeyCode::KeyM => 77,
        KeyCode::KeyN => 78,
        KeyCode::KeyO => 79,
        KeyCode::KeyP => 80,
        KeyCode::KeyQ => 81,
        KeyCode::KeyR => 82,
        KeyCode::KeyS => 83,
        KeyCode::KeyT => 84,
        KeyCode::KeyU => 85,
        KeyCode::KeyV => 86,
        KeyCode::KeyW => 87,
        KeyCode::KeyX => 88,
        KeyCode::KeyY => 89,
        KeyCode::KeyZ => 90,
        // Digits
        KeyCode::Digit0 => 48,
        KeyCode::Digit1 => 49,
        KeyCode::Digit2 => 50,
        KeyCode::Digit3 => 51,
        KeyCode::Digit4 => 52,
        KeyCode::Digit5 => 53,
        KeyCode::Digit6 => 54,
        KeyCode::Digit7 => 55,
        KeyCode::Digit8 => 56,
        KeyCode::Digit9 => 57,
        // Navigation
        KeyCode::ArrowLeft => 37,
        KeyCode::ArrowUp => 38,
        KeyCode::ArrowRight => 39,
        KeyCode::ArrowDown => 40,
        // Control
        KeyCode::Tab => 9,
        KeyCode::Backspace => 8,
        KeyCode::Delete => 127,
        KeyCode::Home => 36,
        KeyCode::End => 35,
        KeyCode::PageUp => 33,
        KeyCode::PageDown => 34,
        KeyCode::Space => 32,
        KeyCode::Escape => 27,
        KeyCode::Enter => 13,
        KeyCode::ControlLeft => 162,
        KeyCode::ControlRight => 163,
        // Function keys
        KeyCode::F1 => 112,
        KeyCode::F2 => 113,
        KeyCode::F3 => 114,
        KeyCode::F4 => 115,
        KeyCode::F5 => 116,
        KeyCode::F6 => 117,
        KeyCode::F7 => 118,
        KeyCode::F8 => 119,
        KeyCode::F9 => 120,
        KeyCode::F10 => 121,
        KeyCode::F11 => 122,
        KeyCode::F12 => 123,
        // Punctuation
        KeyCode::Minus => 189,
        KeyCode::Equal => 187,
        KeyCode::BracketLeft => 219,
        KeyCode::BracketRight => 221,
        KeyCode::Backslash => 220,
        KeyCode::Semicolon => 186,
        KeyCode::Quote => 222,
        KeyCode::Comma => 188,
        KeyCode::Period => 190,
        KeyCode::Slash => 191,
        KeyCode::Backquote => 192,
        _ => return None,
    })
}

pub(super) fn mouse_button_to_simple(button: winit::event::MouseButton) -> i64 {
    match button {
        winit::event::MouseButton::Left => 0,
        winit::event::MouseButton::Right => 1,
        winit::event::MouseButton::Middle => 2,
        winit::event::MouseButton::Back => 3,
        winit::event::MouseButton::Forward => 4,
        winit::event::MouseButton::Other(v) => v as i64 + 5,
    }
}

pub(super) fn dispatch_input(name: &str, args: &[Value]) -> Result<Value, CompileError> {
    match name {
        "rt_winit_event_keyboard_input" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::KeyboardInput {
                    scancode,
                    keycode,
                    pressed,
                    ..
                }) => Ok(tuple_value(vec![
                    Value::Int(*scancode),
                    Value::Int(*keycode),
                    Value::Bool(*pressed),
                ])),
                _ => Ok(tuple_value(vec![Value::Int(0), Value::Int(0), Value::Bool(false)])),
            }
        }
        "rt_winit_event_keyboard_scancode" | "rt_winit_event_keyboard_virtual_keycode" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::KeyboardInput { keycode, .. }) => Ok(int_value(*keycode)),
                _ => Ok(int_value(-1)),
            }
        }
        "rt_winit_event_keyboard_modifiers" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            let mods = match events.get(&event_id) {
                Some(RuntimeEvent::KeyboardInput { modifiers, .. })
                | Some(RuntimeEvent::TextInput { modifiers, .. }) => *modifiers,
                _ => 0,
            };
            Ok(int_value(mods))
        }
        "rt_winit_event_received_character" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            let s = match events.get(&event_id) {
                Some(RuntimeEvent::TextInput { text, .. })
                | Some(RuntimeEvent::ImePreedit { text, .. }) => text.clone(),
                Some(RuntimeEvent::KeyboardInput { text: Some(text), .. }) => text.clone(),
                _ => String::new(),
            };
            Ok(Value::text(s))
        }
        "rt_winit_event_mouse_button" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::MouseButton { button, .. }) => Ok(int_value(*button)),
                _ => Ok(int_value(-1)),
            }
        }
        "rt_winit_event_mouse_moved" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::MouseMoved { x, y, .. }) => {
                    Ok(tuple_value(vec![Value::Float(*x), Value::Float(*y)]))
                }
                _ => Ok(tuple_value(vec![Value::Float(0.0), Value::Float(0.0)])),
            }
        }
        "rt_winit_event_mouse_wheel" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::MouseWheel { x, y, .. }) => {
                    Ok(tuple_value(vec![Value::Float(*x), Value::Float(*y)]))
                }
                _ => Ok(tuple_value(vec![Value::Float(0.0), Value::Float(0.0)])),
            }
        }
        // Flat accessors used by the window_winit.spl / hosted_entry.spl API
        // (mirror src/runtime/spl_winit/src/lib.rs event accessors: each returns
        // the matching field for its event kind, a disjoint sentinel otherwise).
        "rt_winit_event_key_scancode" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::KeyboardInput { scancode, .. }) => Ok(int_value(*scancode)),
                _ => Ok(int_value(-1)),
            }
        }
        "rt_winit_event_key_keycode" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::KeyboardInput { keycode, .. }) => Ok(int_value(*keycode)),
                _ => Ok(int_value(-1)),
            }
        }
        "rt_winit_event_key_pressed" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::KeyboardInput { pressed, .. }) => Ok(int_value(*pressed as i64)),
                _ => Ok(int_value(-1)),
            }
        }
        "rt_winit_event_key_packed" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::KeyboardInput { keycode, pressed, .. })
                    if *keycode >= 0 && *keycode <= (i64::MAX >> 1) =>
                {
                    Ok(int_value((*keycode << 1) | i64::from(*pressed)))
                }
                _ => Ok(int_value(-1)),
            }
        }
        "rt_winit_event_key_shifted" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::KeyboardInput { modifiers, .. }) => {
                    Ok(int_value(if (*modifiers & 1) != 0 { 1 } else { 0 }))
                }
                _ => Ok(int_value(-1)),
            }
        }
        "rt_winit_event_text_len" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            let len = match events.get(&event_id) {
                Some(RuntimeEvent::TextInput { text, .. })
                | Some(RuntimeEvent::ImePreedit { text, .. }) => text.len() as i64,
                Some(RuntimeEvent::KeyboardInput { text: Some(text), .. }) => text.len() as i64,
                _ => -1,
            };
            Ok(int_value(len))
        }
        "rt_winit_event_text_byte" => {
            let event_id = get_i64(args, 0, name)?;
            let idx = get_i64(args, 1, name)?;
            let events = EVENTS.lock();
            let text_opt = match events.get(&event_id) {
                Some(RuntimeEvent::TextInput { text, .. })
                | Some(RuntimeEvent::ImePreedit { text, .. }) => Some(text.as_bytes()),
                Some(RuntimeEvent::KeyboardInput { text: Some(text), .. }) => Some(text.as_bytes()),
                _ => None,
            };
            let byte = match text_opt {
                Some(bytes) if idx >= 0 && (idx as usize) < bytes.len() => bytes[idx as usize] as i64,
                _ => -1,
            };
            Ok(int_value(byte))
        }
        "rt_winit_event_mouse_pressed" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::MouseButton { pressed, .. }) => Ok(int_value(*pressed as i64)),
                _ => Ok(int_value(-1)),
            }
        }
        "rt_winit_event_mouse_x_milli" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::MouseMoved { x, .. }) => Ok(int_value((*x * 1000.0).round() as i64)),
                _ => Ok(int_value(i64::MIN)),
            }
        }
        "rt_winit_event_mouse_y_milli" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::MouseMoved { y, .. }) => Ok(int_value((*y * 1000.0).round() as i64)),
                _ => Ok(int_value(i64::MIN)),
            }
        }
        "rt_winit_event_wheel_x_milli" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::MouseWheel { x, .. }) => Ok(int_value((*x * 1000.0).round() as i64)),
                _ => Ok(int_value(i64::MIN)),
            }
        }
        "rt_winit_event_wheel_y_milli" => {
            let event_id = get_i64(args, 0, name)?;
            let events = EVENTS.lock();
            match events.get(&event_id) {
                Some(RuntimeEvent::MouseWheel { y, .. }) => Ok(int_value((*y * 1000.0).round() as i64)),
                _ => Ok(int_value(i64::MIN)),
            }
        }
        _ => Err(super::unknown_function(name)),
    }
}

#[cfg(test)]
mod tests {
    use super::keycode_to_simple;
    use super::dispatch_input;
    use super::super::winit_sffi_events::dispatch_events;
    use super::super::{EVENTS, NEXT_EVENT_ID, RuntimeEvent, EVENT_IME_PREEDIT, EVENT_TEXT_INPUT};
    use crate::value::Value;
    use std::sync::atomic::Ordering;
    use winit::keyboard::KeyCode;

    #[test]
    fn control_keys_match_the_dynamic_winit_boundary() {
        assert_eq!(keycode_to_simple(KeyCode::ControlLeft), Some(162));
        assert_eq!(keycode_to_simple(KeyCode::ControlRight), Some(163));
    }

    #[test]
    fn modifiers_text_and_ime_events_dispatch_correctly() {
        let key_id = NEXT_EVENT_ID.fetch_add(1, Ordering::SeqCst);
        let text_id = NEXT_EVENT_ID.fetch_add(1, Ordering::SeqCst);
        let ime_id = NEXT_EVENT_ID.fetch_add(1, Ordering::SeqCst);
        {
            let mut events = EVENTS.lock();
            events.insert(
                key_id,
                RuntimeEvent::KeyboardInput {
                    window_id: 1,
                    scancode: 65,
                    keycode: 65,
                    pressed: true,
                    modifiers: 1 | 2, // Shift + Ctrl
                    text: Some("A".to_string()),
                },
            );
            events.insert(
                text_id,
                RuntimeEvent::TextInput {
                    window_id: 1,
                    text: "hi".to_string(),
                    modifiers: 4,
                },
            );
            events.insert(
                ime_id,
                RuntimeEvent::ImePreedit {
                    window_id: 1,
                    text: "한".to_string(),
                    cursor_start: 0,
                    cursor_end: 3,
                },
            );
        }

        assert_eq!(
            dispatch_input("rt_winit_event_keyboard_modifiers", &[Value::Int(key_id)]).unwrap().as_int().unwrap(),
            3
        );
        assert_eq!(
            dispatch_input("rt_winit_event_key_shifted", &[Value::Int(key_id)]).unwrap().as_int().unwrap(),
            1
        );
        assert_eq!(
            dispatch_input("rt_winit_event_text_len", &[Value::Int(text_id)]).unwrap().as_int().unwrap(),
            2
        );
        assert_eq!(
            dispatch_input("rt_winit_event_text_byte", &[Value::Int(text_id), Value::Int(1)]).unwrap().as_int().unwrap(),
            b'i' as i64
        );
        assert_eq!(
            dispatch_events("rt_winit_event_get_type", &[Value::Int(text_id)]).unwrap().as_int().unwrap(),
            EVENT_TEXT_INPUT
        );
        assert_eq!(
            dispatch_events("rt_winit_event_get_type", &[Value::Int(ime_id)]).unwrap().as_int().unwrap(),
            EVENT_IME_PREEDIT
        );
        assert_eq!(
            dispatch_input("rt_winit_event_text_len", &[Value::Int(ime_id)]).unwrap().as_int().unwrap(),
            3
        );

        let mut events = EVENTS.lock();
        events.remove(&key_id);
        events.remove(&text_id);
        events.remove(&ime_id);
    }
}
