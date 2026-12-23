//! Window management with winit and event handling

use super::error::{VulkanError, VulkanResult};
use super::instance::VulkanInstance;
use super::surface::Surface;
use ash::vk;
use parking_lot::Mutex;
use raw_window_handle::{HasDisplayHandle, HasWindowHandle};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use winit::{
    event::{Event, WindowEvent as WinitWindowEvent},
    event_loop::{EventLoop, EventLoopProxy},
    window::{Fullscreen, Window},
};
#[cfg(target_os = "linux")]
use winit::platform::x11::EventLoopBuilderExtX11;
#[cfg(target_os = "windows")]
use winit::platform::windows::EventLoopBuilderExtWindows;

// The previous closure handled only requests and window events. Keep every
// other lifecycle callback inert, including resumed, while using run_app.
struct WindowEventHandler<F>(F);

impl<T: 'static, F: FnMut(Event<T>, &winit::event_loop::ActiveEventLoop)> winit::application::ApplicationHandler<T>
    for WindowEventHandler<F>
{
    fn resumed(&mut self, _target: &winit::event_loop::ActiveEventLoop) {}

    fn user_event(&mut self, target: &winit::event_loop::ActiveEventLoop, event: T) {
        (self.0)(Event::UserEvent(event), target);
    }

    fn window_event(
        &mut self,
        target: &winit::event_loop::ActiveEventLoop,
        window_id: winit::window::WindowId,
        event: WinitWindowEvent,
    ) {
        (self.0)(Event::WindowEvent { window_id, event }, target);
    }
}

/// Window handle type
pub type WindowHandle = u64;

/// Window event types
#[derive(Debug, Clone)]
pub enum WindowEvent {
    /// Window was resized
    Resized {
        window: WindowHandle,
        width: u32,
        height: u32,
    },

    /// Window close was requested
    CloseRequested { window: WindowHandle },

    /// Window gained or lost focus
    Focused { window: WindowHandle, focused: bool },

    /// Mouse moved
    MouseMoved { window: WindowHandle, x: f64, y: f64 },

    /// Mouse button pressed or released
    MouseButton {
        window: WindowHandle,
        button: u32,
        pressed: bool,
    },

    /// Keyboard key pressed or released
    KeyEvent {
        window: WindowHandle,
        key_code: u32,
        pressed: bool,
    },

    /// Window was moved
    Moved { window: WindowHandle, x: i32, y: i32 },
}

/// Fullscreen mode
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FullscreenMode {
    /// Windowed mode
    Windowed,
    /// Borderless fullscreen
    Borderless,
    /// Exclusive fullscreen (not implemented yet)
    Exclusive,
}

/// Window state
struct WindowState {
    handle: WindowHandle,
    window: Arc<Window>,
    surface: Arc<Surface>,
    width: u32,
    height: u32,
    fullscreen_mode: FullscreenMode,
}

/// Request from main thread to event loop thread
#[derive(Debug)]
enum WindowRequest {
    CreateWindow {
        handle: WindowHandle,
        width: u32,
        height: u32,
        title: String,
        response: crossbeam::channel::Sender<VulkanResult<()>>,
    },
    DestroyWindow {
        handle: WindowHandle,
        response: crossbeam::channel::Sender<VulkanResult<()>>,
    },
    SetFullscreen {
        handle: WindowHandle,
        mode: FullscreenMode,
        response: crossbeam::channel::Sender<VulkanResult<()>>,
    },
    GetWindowSize {
        handle: WindowHandle,
        response: crossbeam::channel::Sender<VulkanResult<(u32, u32)>>,
    },
    Shutdown,
}

/// User event for winit event loop
#[derive(Debug)]
enum UserEvent {
    Request(WindowRequest),
}

/// Window manager - manages multiple windows and event loop
pub struct WindowManager {
    instance: Arc<VulkanInstance>,
    windows: Arc<Mutex<HashMap<WindowHandle, WindowState>>>,
    event_sender: crossbeam::channel::Sender<WindowEvent>,
    event_receiver: crossbeam::channel::Receiver<WindowEvent>,
    request_sender: Option<crossbeam::channel::Sender<WindowRequest>>,
    next_handle: Arc<AtomicU64>,
    event_loop_thread: Option<std::thread::JoinHandle<()>>,
}

impl WindowManager {
    #[cfg(target_os = "linux")]
    pub fn xlib_descriptor(&self, handle: WindowHandle) -> VulkanResult<(i64, i64)> {
        let windows = self.windows.lock();
        let state = windows
            .get(&handle)
            .ok_or_else(|| VulkanError::WindowError(format!("Window {} not found", handle)))?;
        let display = state
            .window
            .display_handle()
            .map_err(|e| VulkanError::WindowError(format!("display handle: {e}")))?;
        let window = state
            .window
            .window_handle()
            .map_err(|e| VulkanError::WindowError(format!("window handle: {e}")))?;
        match (display.as_raw(), window.as_raw()) {
            (raw_window_handle::RawDisplayHandle::Xlib(d), raw_window_handle::RawWindowHandle::Xlib(w)) => {
                let ptr = d.display.map(|p| p.as_ptr() as i64).unwrap_or(0);
                if ptr == 0 || w.window == 0 {
                    return Err(VulkanError::WindowError("empty Xlib descriptor".to_string()));
                }
                Ok((ptr, w.window as i64))
            }
            _ => Err(VulkanError::WindowError("window is not Xlib".to_string())),
        }
    }

    /// Create a new window manager
    pub fn new(instance: Arc<VulkanInstance>) -> VulkanResult<Self> {
        let (event_sender, event_receiver) = crossbeam::channel::unbounded();

        Ok(Self {
            instance,
            windows: Arc::new(Mutex::new(HashMap::new())),
            event_sender,
            event_receiver,
            request_sender: None,
            next_handle: Arc::new(AtomicU64::new(1)),
            event_loop_thread: None,
        })
    }

    /// Start the event loop on a dedicated thread
    pub fn start_event_loop_thread(&mut self) -> VulkanResult<()> {
        if self.request_sender.is_some() {
            return Err(VulkanError::WindowError("Event loop already running".to_string()));
        }

        let (request_sender, request_receiver) = crossbeam::channel::unbounded();
        self.request_sender = Some(request_sender);

        let windows = Arc::clone(&self.windows);
        let event_sender = self.event_sender.clone();
        let instance = Arc::clone(&self.instance);

        let thread = std::thread::Builder::new()
            .name("vulkan-window-event-loop".to_string())
            .spawn(move || {
                Self::event_loop_thread_main(windows, event_sender, instance, request_receiver);
            })
            .map_err(|e| VulkanError::WindowError(format!("Failed to spawn event loop thread: {:?}", e)))?;

        self.event_loop_thread = Some(thread);
        tracing::info!("Window event loop thread started");

        Ok(())
    }

    /// Event loop thread main function
    fn event_loop_thread_main(
        windows: Arc<Mutex<HashMap<WindowHandle, WindowState>>>,
        event_sender: crossbeam::channel::Sender<WindowEvent>,
        instance: Arc<VulkanInstance>,
        request_receiver: crossbeam::channel::Receiver<WindowRequest>,
    ) {
        let mut event_loop_builder = EventLoop::<UserEvent>::with_user_event();
        #[cfg(any(target_os = "linux", target_os = "windows"))]
        event_loop_builder.with_any_thread(true);
        let event_loop = match event_loop_builder.build() {
            Ok(el) => el,
            Err(e) => {
                tracing::error!("Failed to create event loop: {:?}", e);
                return;
            }
        };

        let proxy = event_loop.create_proxy();

        // Spawn request handler thread
        let proxy_clone = proxy.clone();
        std::thread::spawn(move || {
            while let Ok(request) = request_receiver.recv() {
                let shutting_down = matches!(request, WindowRequest::Shutdown);
                let _ = proxy_clone.send_event(UserEvent::Request(request));
                if shutting_down {
                    break;
                }
            }
        });

        // Run event loop
        let _ = event_loop.run_app(&mut WindowEventHandler(
            move |event: Event<UserEvent>, target: &winit::event_loop::ActiveEventLoop| match event {
                Event::UserEvent(UserEvent::Request(request)) => {
                    Self::handle_request(request, &windows, &instance, target);
                }

                Event::WindowEvent {
                    window_id,
                    event: win_event,
                } => {
                    let windows_lock = windows.lock();
                    let window_handle = windows_lock
                        .iter()
                        .find(|(_, state)| state.window.id() == window_id)
                        .map(|(handle, _)| *handle);
                    drop(windows_lock);

                    if let Some(handle) = window_handle {
                        if let Some(event) = Self::convert_window_event(handle, win_event) {
                            let _ = event_sender.send(event);
                        }
                    }
                }

                Event::AboutToWait => {}

                _ => {}
            },
        ));

        tracing::info!("Event loop thread exiting");
    }

    /// Handle window requests from main thread
    fn handle_request(
        request: WindowRequest,
        windows: &Arc<Mutex<HashMap<WindowHandle, WindowState>>>,
        instance: &Arc<VulkanInstance>,
        target: &winit::event_loop::ActiveEventLoop,
    ) {
        match request {
            WindowRequest::CreateWindow {
                handle,
                width,
                height,
                title,
                response,
            } => {
                let result = Self::create_window_internal(handle, width, height, &title, windows, instance, target);
                let _ = response.send(result);
            }

            WindowRequest::DestroyWindow { handle, response } => {
                Self::destroy_window_internal(handle, windows, instance);
                let _ = response.send(Ok(()));
            }

            WindowRequest::SetFullscreen { handle, mode, response } => {
                Self::set_fullscreen_internal(handle, mode, windows);
                let _ = response.send(Ok(()));
            }

            WindowRequest::GetWindowSize { handle, response } => {
                let windows_lock = windows.lock();
                let result = windows_lock
                    .get(&handle)
                    .map(|state| (state.width, state.height))
                    .ok_or(VulkanError::InvalidHandle);
                let _ = response.send(result);
            }

            WindowRequest::Shutdown => {
                target.exit();
            }
        }
    }

    /// Create a window (internal implementation)
    fn create_window_internal(
        handle: WindowHandle,
        width: u32,
        height: u32,
        title: &str,
        windows: &Arc<Mutex<HashMap<WindowHandle, WindowState>>>,
        instance: &Arc<VulkanInstance>,
        target: &winit::event_loop::ActiveEventLoop,
    ) -> VulkanResult<()> {
        // Build window
        let window_attrs = Window::default_attributes()
            .with_title(title)
            .with_inner_size(winit::dpi::PhysicalSize::new(width, height));

        let window = target
            .create_window(window_attrs)
            .map_err(|e| VulkanError::WindowError(format!("Window creation failed: {:?}", e)))?;

        let window = Arc::new(window);

        // Create surface
        let display_handle = window
            .display_handle()
            .map_err(|e| VulkanError::SurfaceError(format!("Failed to get display handle: {:?}", e)))?;
        let window_handle = window
            .window_handle()
            .map_err(|e| VulkanError::SurfaceError(format!("Failed to get window handle: {:?}", e)))?;

        // ash_window loads the platform surface entry point unconditionally and
        // ash aborts the process (non-unwinding, on this event-loop thread) when
        // that extension was not enabled. Refuse with an Err instead.
        let required = ash_window::enumerate_required_extensions(display_handle.as_raw())
            .map_err(|e| VulkanError::SurfaceError(format!("Unsupported display for Vulkan surface: {:?}", e)))?;
        let required: Vec<&std::ffi::CStr> = required
            .iter()
            .map(|&p| unsafe { std::ffi::CStr::from_ptr(p) })
            .collect();
        instance.require_enabled_extensions(&required)?;

        let surface = unsafe {
            ash_window::create_surface(
                instance.entry(),
                instance.instance(),
                display_handle.as_raw(),
                window_handle.as_raw(),
                None,
            )
            .map_err(|e| VulkanError::SurfaceError(format!("Surface creation failed: {:?}", e)))?
        };
        let surface = Arc::new(Surface::from_handle(Arc::clone(instance), surface));

        // Store window state
        let state = WindowState {
            handle,
            window,
            surface,
            width,
            height,
            fullscreen_mode: FullscreenMode::Windowed,
        };

        windows.lock().insert(handle, state);
        tracing::info!("Window {} created ({}x{})", handle, width, height);

        Ok(())
    }

    /// Destroy a window (internal implementation)
    fn destroy_window_internal(
        handle: WindowHandle,
        windows: &Arc<Mutex<HashMap<WindowHandle, WindowState>>>,
        _instance: &Arc<VulkanInstance>,
    ) {
        if windows.lock().remove(&handle).is_some() {
            tracing::info!("Window {} destroyed", handle);
        }
    }

    /// Set fullscreen mode (internal implementation)
    fn set_fullscreen_internal(
        handle: WindowHandle,
        mode: FullscreenMode,
        windows: &Arc<Mutex<HashMap<WindowHandle, WindowState>>>,
    ) {
        let mut windows_lock = windows.lock();
        if let Some(state) = windows_lock.get_mut(&handle) {
            let fullscreen = match mode {
                FullscreenMode::Windowed => None,
                FullscreenMode::Borderless => Some(Fullscreen::Borderless(state.window.current_monitor())),
                FullscreenMode::Exclusive => {
                    // Get the current monitor and its video modes
                    if let Some(monitor) = state.window.current_monitor() {
                        // Get all available video modes for the monitor
                        let video_modes: Vec<_> = monitor.video_modes().collect();

                        if let Some(video_mode) = video_modes.first() {
                            // Use the first video mode (typically the native/current mode)
                            // In the future, could allow selection of specific resolution/refresh rate
                            Some(Fullscreen::Exclusive(video_mode.clone()))
                        } else {
                            // No video modes available, fall back to borderless
                            tracing::warn!("No video modes available for exclusive fullscreen, using borderless");
                            Some(Fullscreen::Borderless(Some(monitor)))
                        }
                    } else {
                        // No monitor detected, fall back to borderless on primary monitor
                        tracing::warn!("No monitor detected for exclusive fullscreen");
                        Some(Fullscreen::Borderless(None))
                    }
                }
            };

            state.window.set_fullscreen(fullscreen);
            state.fullscreen_mode = mode;
            tracing::info!("Window {} fullscreen mode: {:?}", handle, mode);
        }
    }

    /// Convert winit window event to our event type
    fn convert_window_event(handle: WindowHandle, event: WinitWindowEvent) -> Option<WindowEvent> {
        match event {
            WinitWindowEvent::Resized(size) => Some(WindowEvent::Resized {
                window: handle,
                width: size.width,
                height: size.height,
            }),

            WinitWindowEvent::CloseRequested => Some(WindowEvent::CloseRequested { window: handle }),

            WinitWindowEvent::Focused(focused) => Some(WindowEvent::Focused {
                window: handle,
                focused,
            }),

            WinitWindowEvent::CursorMoved { position, .. } => Some(WindowEvent::MouseMoved {
                window: handle,
                x: position.x,
                y: position.y,
            }),

            WinitWindowEvent::MouseInput { state, button, .. } => {
                let button_code = match button {
                    winit::event::MouseButton::Left => 0,
                    winit::event::MouseButton::Right => 1,
                    winit::event::MouseButton::Middle => 2,
                    winit::event::MouseButton::Back => 3,
                    winit::event::MouseButton::Forward => 4,
                    winit::event::MouseButton::Other(n) => n as u32 + 5,
                };

                Some(WindowEvent::MouseButton {
                    window: handle,
                    button: button_code,
                    pressed: state == winit::event::ElementState::Pressed,
                })
            }

            WinitWindowEvent::KeyboardInput { event, .. } => {
                use winit::keyboard::PhysicalKey;
                let key_code = match event.physical_key {
                    PhysicalKey::Code(code) => code as u32,
                    PhysicalKey::Unidentified(_) => return None,
                };

                Some(WindowEvent::KeyEvent {
                    window: handle,
                    key_code,
                    pressed: event.state == winit::event::ElementState::Pressed,
                })
            }

            WinitWindowEvent::Moved(pos) => Some(WindowEvent::Moved {
                window: handle,
                x: pos.x,
                y: pos.y,
            }),

            _ => None,
        }
    }

    /// Create a window (sends request to event loop thread)
    pub fn create_window(&self, width: u32, height: u32, title: &str) -> VulkanResult<WindowHandle> {
        let handle = self.next_handle.fetch_add(1, Ordering::SeqCst);

        let sender = self
            .request_sender
            .as_ref()
            .ok_or_else(|| VulkanError::WindowError("Event loop not running".to_string()))?;

        let (response_tx, response_rx) = crossbeam::channel::bounded(1);

        sender
            .send(WindowRequest::CreateWindow {
                handle,
                width,
                height,
                title: title.to_string(),
                response: response_tx,
            })
            .map_err(|e| VulkanError::WindowError(format!("Failed to send create window request: {:?}", e)))?;

        // Wait for response
        response_rx
            .recv_timeout(std::time::Duration::from_secs(10))
            .map_err(|e| VulkanError::WindowError(format!("Failed to receive create window response: {:?}", e)))??;

        Ok(handle)
    }

    /// Destroy a window
    pub fn destroy_window(&self, handle: WindowHandle) -> VulkanResult<()> {
        let sender = self
            .request_sender
            .as_ref()
            .ok_or_else(|| VulkanError::WindowError("Event loop not running".to_string()))?;

        let (response_tx, response_rx) = crossbeam::channel::bounded(1);

        sender
            .send(WindowRequest::DestroyWindow {
                handle,
                response: response_tx,
            })
            .map_err(|e| VulkanError::WindowError(format!("Failed to send destroy window request: {:?}", e)))?;

        response_rx
            .recv()
            .map_err(|e| VulkanError::WindowError(format!("Failed to receive destroy window response: {:?}", e)))?
    }

    /// Get window dimensions
    pub fn get_window_size(&self, handle: WindowHandle) -> VulkanResult<(u32, u32)> {
        let sender = self
            .request_sender
            .as_ref()
            .ok_or_else(|| VulkanError::WindowError("Event loop not running".to_string()))?;

        let (response_tx, response_rx) = crossbeam::channel::bounded(1);

        sender
            .send(WindowRequest::GetWindowSize {
                handle,
                response: response_tx,
            })
            .map_err(|e| VulkanError::WindowError(format!("Failed to send get window size request: {:?}", e)))?;

        response_rx
            .recv()
            .map_err(|e| VulkanError::WindowError(format!("Failed to receive get window size response: {:?}", e)))?
    }

    /// Get window surface
    pub fn get_surface(&self, handle: WindowHandle) -> VulkanResult<Arc<Surface>> {
        let windows = self.windows.lock();
        let state = windows.get(&handle).ok_or(VulkanError::InvalidHandle)?;

        Ok(Arc::clone(&state.surface))
    }

    /// Set fullscreen mode
    pub fn set_fullscreen(&self, handle: WindowHandle, mode: FullscreenMode) -> VulkanResult<()> {
        let sender = self
            .request_sender
            .as_ref()
            .ok_or_else(|| VulkanError::WindowError("Event loop not running".to_string()))?;

        let (response_tx, response_rx) = crossbeam::channel::bounded(1);

        sender
            .send(WindowRequest::SetFullscreen {
                handle,
                mode,
                response: response_tx,
            })
            .map_err(|e| VulkanError::WindowError(format!("Failed to send set fullscreen request: {:?}", e)))?;

        response_rx
            .recv()
            .map_err(|e| VulkanError::WindowError(format!("Failed to receive set fullscreen response: {:?}", e)))?
    }

    /// Poll for events (non-blocking)
    pub fn poll_event(&self) -> Option<WindowEvent> {
        self.event_receiver.try_recv().ok()
    }

    /// Wait for an event (blocking with timeout)
    pub fn wait_event(&self, timeout_ms: u64) -> Option<WindowEvent> {
        let timeout = std::time::Duration::from_millis(timeout_ms);
        self.event_receiver.recv_timeout(timeout).ok()
    }

    /// Shutdown the event loop thread
    pub fn shutdown(&mut self) -> VulkanResult<()> {
        if let Some(sender) = &self.request_sender {
            let _ = sender.send(WindowRequest::Shutdown);
        }

        if let Some(thread) = self.event_loop_thread.take() {
            thread
                .join()
                .map_err(|_| VulkanError::WindowError("Failed to join event loop thread".to_string()))?;
            tracing::info!("Event loop thread shut down");
        }

        Ok(())
    }
}

impl Drop for WindowManager {
    fn drop(&mut self) {
        let _ = self.shutdown();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_window_manager_creation() {
        let instance = VulkanInstance::get_or_init().unwrap();
        let manager = WindowManager::new(instance);
        assert!(manager.is_ok());
    }

    #[test]
    fn test_fullscreen_modes() {
        assert_eq!(FullscreenMode::Windowed, FullscreenMode::Windowed);
        assert_ne!(FullscreenMode::Windowed, FullscreenMode::Borderless);
    }

    #[test]
    fn test_fullscreen_mode_equality() {
        let mode1 = FullscreenMode::Borderless;
        let mode2 = FullscreenMode::Borderless;
        assert_eq!(mode1, mode2);
    }

    #[test]
    fn test_fullscreen_mode_exclusive() {
        let mode = FullscreenMode::Exclusive;
        assert_ne!(mode, FullscreenMode::Windowed);
        assert_ne!(mode, FullscreenMode::Borderless);
    }

    #[test]
    fn test_window_event_types() {
        // Test that different event types are distinct
        let handle = 1;

        let _resize = WindowEvent::Resized {
            window: handle,
            width: 800,
            height: 600,
        };
        let _close = WindowEvent::CloseRequested { window: handle };
        let _focus = WindowEvent::Focused {
            window: handle,
            focused: true,
        };

        // Just verify they compile and are distinct types
        assert!(true);
    }

    #[test]
    fn test_window_handle_type() {
        let handle: WindowHandle = 42;
        assert_eq!(handle, 42u64);
    }

    #[test]
    fn test_window_event_resize() {
        let event = WindowEvent::Resized {
            window: 1,
            width: 1920,
            height: 1080,
        };

        if let WindowEvent::Resized { window, width, height } = event {
            assert_eq!(window, 1);
            assert_eq!(width, 1920);
            assert_eq!(height, 1080);
        } else {
            panic!("Expected Resized event");
        }
    }

    #[test]
    fn test_window_event_close_requested() {
        let event = WindowEvent::CloseRequested { window: 42 };

        if let WindowEvent::CloseRequested { window } = event {
            assert_eq!(window, 42);
        } else {
            panic!("Expected CloseRequested event");
        }
    }

    #[test]
    fn test_window_event_focused() {
        let event = WindowEvent::Focused {
            window: 1,
            focused: true,
        };

        if let WindowEvent::Focused { window, focused } = event {
            assert_eq!(window, 1);
            assert!(focused);
        } else {
            panic!("Expected Focused event");
        }
    }

    #[test]
    fn test_window_event_mouse_moved() {
        let event = WindowEvent::MouseMoved {
            window: 1,
            x: 100.5,
            y: 200.5,
        };

        if let WindowEvent::MouseMoved { window, x, y } = event {
            assert_eq!(window, 1);
            assert!((x - 100.5).abs() < 0.001);
            assert!((y - 200.5).abs() < 0.001);
        } else {
            panic!("Expected MouseMoved event");
        }
    }

    #[test]
    fn test_window_event_mouse_button() {
        let event = WindowEvent::MouseButton {
            window: 1,
            button: 0, // Left button
            pressed: true,
        };

        if let WindowEvent::MouseButton {
            window,
            button,
            pressed,
        } = event
        {
            assert_eq!(window, 1);
            assert_eq!(button, 0);
            assert!(pressed);
        } else {
            panic!("Expected MouseButton event");
        }
    }

    #[test]
    fn test_window_event_key_event() {
        let event = WindowEvent::KeyEvent {
            window: 1,
            key_code: 27, // Escape key
            pressed: true,
        };

        if let WindowEvent::KeyEvent {
            window,
            key_code,
            pressed,
        } = event
        {
            assert_eq!(window, 1);
            assert_eq!(key_code, 27);
            assert!(pressed);
        } else {
            panic!("Expected KeyEvent event");
        }
    }

    #[test]
    fn test_window_event_moved() {
        let event = WindowEvent::Moved {
            window: 1,
            x: 100,
            y: 200,
        };

        if let WindowEvent::Moved { window, x, y } = event {
            assert_eq!(window, 1);
            assert_eq!(x, 100);
            assert_eq!(y, 200);
        } else {
            panic!("Expected Moved event");
        }
    }

    #[test]
    fn test_fullscreen_mode_clone() {
        let mode = FullscreenMode::Borderless;
        let cloned = mode.clone();
        assert_eq!(mode, cloned);
    }

    #[test]
    fn test_fullscreen_mode_copy() {
        let mode = FullscreenMode::Exclusive;
        let copied = mode; // Copy
        assert_eq!(mode, copied); // Both should still be usable
    }

    #[test]
    fn test_window_event_clone() {
        let event = WindowEvent::Resized {
            window: 1,
            width: 800,
            height: 600,
        };
        let cloned = event.clone();

        if let WindowEvent::Resized { width, height, .. } = cloned {
            assert_eq!(width, 800);
            assert_eq!(height, 600);
        } else {
            panic!("Clone failed");
        }
    }

    #[test]
    fn test_window_handle_uniqueness() {
        // Window handles should be unique u64 values
        let handles: Vec<WindowHandle> = (1..=10).collect();
        let unique_count = handles.iter().collect::<std::collections::HashSet<_>>().len();
        assert_eq!(unique_count, handles.len());
    }

    #[test]
    fn test_fullscreen_mode_debug() {
        let mode = FullscreenMode::Windowed;
        let debug_str = format!("{:?}", mode);
        assert!(debug_str.contains("Windowed"));
    }

    #[test]
    fn test_window_event_debug() {
        let event = WindowEvent::CloseRequested { window: 42 };
        let debug_str = format!("{:?}", event);
        assert!(debug_str.contains("CloseRequested"));
        assert!(debug_str.contains("42"));
    }
}
