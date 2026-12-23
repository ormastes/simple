//! A private X11 selection requestor, independent of Winit's event queue.
//! As with the retained pump, the provider mapping must stay pinned. Dropping
//! a WindowSlot drops only the receiver, never joins an X11 worker.
mod stream;
use super::{next_native_id, rt_winit_window_surface_kind, PUMP, SURFACE_KIND_XLIB};
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    mpsc::{self, Receiver, TryRecvError},
};
use std::time::{Duration, Instant};
use x11rb::{
    connection::Connection,
    protocol::{xproto::*, Event},
    CURRENT_TIME, NONE,
};
use x11rb_protocol::parse_display::ParsedDisplay;

const LIMIT: usize = 4096;
const TIMEOUT: Duration = Duration::from_millis(1500);
const PENDING: i64 = -1;
const STALE: i64 = -2;
const FAILED: i64 = -3;
const EXPIRED: i64 = -4;
const TOO_LARGE: i64 = -5;
type Reply = Result<Vec<u8>, i64>;

static ACTIVE: AtomicUsize = AtomicUsize::new(0);
struct Permit;
impl Drop for Permit {
    fn drop(&mut self) {
        ACTIVE.fetch_sub(1, Ordering::Relaxed);
    }
}

pub(super) struct Read {
    id: i64,
    until: Instant,
    receiver: Receiver<Reply>,
    ready: Option<Vec<u8>>,
}

fn selection(display: ParsedDisplay, until: Instant) -> Reply {
    let (conn, screen) = stream::connection(display, until).ok_or(FAILED)?;
    let root = conn.setup().roots[screen].root;
    let window = conn.generate_id().map_err(|_| FAILED)?;
    conn.create_window(
        0,
        window,
        root,
        0,
        0,
        1,
        1,
        0,
        WindowClass::INPUT_ONLY,
        0,
        &CreateWindowAux::new(),
    )
    .map_err(|_| FAILED)?
    .check()
    .map_err(|_| FAILED)?;
    let atom = |name: &[u8]| {
        conn.intern_atom(false, name)
            .map_err(|_| FAILED)?
            .reply()
            .map(|reply| reply.atom)
            .map_err(|_| FAILED)
    };
    let clipboard = atom(b"CLIPBOARD")?;
    let utf8 = atom(b"UTF8_STRING")?;
    let property = atom(b"_SIMPLE_PASTE")?;
    conn.convert_selection(window, clipboard, utf8, property, CURRENT_TIME)
        .map_err(|_| FAILED)?;
    conn.flush().map_err(|_| FAILED)?;
    while Instant::now() < until {
        match conn.poll_for_event().map_err(|_| FAILED)? {
            Some(Event::SelectionNotify(ev))
                if ev.requestor == window && ev.selection == clipboard && ev.target == utf8 =>
            {
                if ev.property == NONE || ev.property != property {
                    return Err(FAILED);
                }
                // Read at most LIMIT bytes. Reject INCR and partial properties.
                let value = conn
                    .get_property(true, window, property, AtomEnum::ANY, 0, (LIMIT / 4) as u32)
                    .map_err(|_| FAILED)?
                    .reply()
                    .map_err(|_| FAILED)?;
                if value.bytes_after != 0 || value.value.len() > LIMIT {
                    return Err(TOO_LARGE);
                }
                if value.type_ != utf8
                    || value.format != 8
                    || value.value.contains(&0)
                    || std::str::from_utf8(&value.value).is_err()
                {
                    return Err(FAILED);
                }
                return Ok(value.value);
            }
            Some(Event::Error(_)) => return Err(FAILED),
            _ => std::thread::park_timeout(Duration::from_millis(4)),
        }
    }
    Err(EXPIRED)
}

fn start(slot: &mut Option<Read>, display: ParsedDisplay) -> i64 {
    if slot.is_some() {
        return PENDING;
    }
    let id = next_native_id();
    if id <= 0 {
        return FAILED;
    }
    // Even a stalled server handshake cannot create unbounded worker threads.
    if ACTIVE
        .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
            (n < 8).then_some(n + 1)
        })
        .is_err()
    {
        return PENDING;
    }
    let permit = Permit;
    let (sender, receiver) = mpsc::sync_channel(1);
    let until = Instant::now() + TIMEOUT;
    let worker = std::thread::Builder::new()
        .name("winit-paste".into())
        .spawn(move || {
            let _permit = permit;
            let reply = selection(display, until);
            let _ = sender.send(if Instant::now() >= until {
                Err(EXPIRED)
            } else {
                reply
            });
        });
    if worker.is_err() {
        return FAILED;
    }
    *slot = Some(Read {
        id,
        until,
        receiver,
        ready: None,
    });
    id
}

fn access(slot: &mut Option<Read>, id: i64, index: i64) -> i64 {
    let Some(read) = slot.as_mut().filter(|r| r.id == id) else {
        return STALE;
    };
    if index == -2 {
        *slot = None;
        return 0;
    }
    if read.ready.is_none() {
        let reply = if Instant::now() >= read.until {
            Err(EXPIRED)
        } else {
            match read.receiver.try_recv() {
                Ok(result) => result,
                Err(TryRecvError::Empty) => return PENDING,
                Err(TryRecvError::Disconnected) => Err(FAILED),
            }
        };
        match reply {
            Ok(data) => read.ready = Some(data),
            Err(code) => {
                *slot = None;
                return code;
            }
        }
    }
    read.ready.as_ref().unwrap().len() as i64
}

// id=0 queries capability (-1) or starts a request (0). For a positive
// request token, -1 checks length and -2 discards the result.
#[no_mangle]
pub extern "C" fn rt_winit_clipboard_v1(win: i64, id: i64, index: i64) -> i64 {
    if id == 0 && rt_winit_window_surface_kind(win) != SURFACE_KIND_XLIB {
        return 0;
    }
    PUMP.with(|cell| {
        let mut pump = cell.borrow_mut();
        let Some(window) = pump.as_mut().and_then(|p| p.inner.windows.get_mut(&win)) else {
            return STALE;
        };
        match (id, index) {
            (0, -1) => i64::from(stream::display().is_some()),
            (0, 0) => stream::display().map_or(0, |display| start(&mut window.clipboard, display)),
            (1.., -1 | -2) => access(&mut window.clipboard, id, index),
            _ => STALE,
        }
    })
}

/// Consume a ready selection into caller-owned storage. A failed capacity
/// check consumes this result as well. Never retain the output pointer.
///
/// # Safety
/// A non-null output must point to capacity writable bytes, disjoint from
/// the provider's selection buffer for the duration of the call.
#[no_mangle]
pub unsafe extern "C" fn rt_winit_clipboard_take_v1(
    win: i64,
    id: i64,
    output: *mut u8,
    capacity: i64,
) -> i64 {
    PUMP.with(|cell| {
        let mut pump = cell.borrow_mut();
        let Some(window) = pump.as_mut().and_then(|p| p.inner.windows.get_mut(&win)) else {
            return STALE;
        };
        let slot = &mut window.clipboard;
        let size = access(slot, id, -1);
        if size < 0 {
            return size;
        }
        let data = slot.take().unwrap().ready.unwrap();
        if capacity != size || size > LIMIT as i64 || (size != 0 && output.is_null()) {
            return FAILED;
        }
        if size > 0 {
            unsafe {
                std::ptr::copy_nonoverlapping(data.as_ptr(), output, data.len());
            }
        }
        size
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{rt_winit_event_loop_new, rt_winit_window_free, rt_winit_window_new};
    use x11rb::wrapper::ConnectionExt as _;

    static X11_TEST: std::sync::Mutex<()> = std::sync::Mutex::new(());

    #[test]
    fn timeout_consumes_only_matching_request() {
        let (_sender, receiver) = mpsc::sync_channel(1);
        let mut slot = Some(Read {
            id: 4,
            until: Instant::now(),
            receiver,
            ready: None,
        });
        assert_eq!(access(&mut slot, 5, -1), STALE);
        assert_eq!(access(&mut slot, 4, -1), EXPIRED);
        assert_eq!(access(&mut slot, 4, -1), STALE);
        assert!(slot.is_none());
    }

    #[test]
    #[ignore = "requires a private authenticated X11 display with a silent selection owner"]
    fn x11_stalled_owner_releases_worker_capacity() {
        let _guard = X11_TEST.lock().unwrap();
        let (conn, screen) = x11rb::connect(None).unwrap();
        let owner = conn.generate_id().unwrap();
        conn.create_window(
            0,
            owner,
            conn.setup().roots[screen].root,
            0,
            0,
            1,
            1,
            0,
            WindowClass::INPUT_ONLY,
            0,
            &CreateWindowAux::new(),
        )
        .unwrap()
        .check()
        .unwrap();
        let clipboard = conn
            .intern_atom(false, b"CLIPBOARD")
            .unwrap()
            .reply()
            .unwrap()
            .atom;
        conn.set_selection_owner(owner, clipboard, CURRENT_TIME)
            .unwrap()
            .check()
            .unwrap();
        let baseline = std::fs::read_dir("/proc/self/fd").unwrap().count();
        let mut slots: [Option<Read>; 8] = std::array::from_fn(|_| None);
        let mut ids = Vec::new();
        let until = Instant::now() + TIMEOUT + Duration::from_millis(800);
        for slot in &mut slots {
            let id = start(slot, stream::display().unwrap());
            assert!(id > 0);
            ids.push(id);
        }
        assert_eq!(start(&mut None, stream::display().unwrap()), PENDING);
        let mut requests = 0;
        while Instant::now() < until && ACTIVE.load(Ordering::Relaxed) > 0 {
            if let Some(Event::SelectionRequest(_)) = conn.poll_for_event().unwrap() {
                requests += 1;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(requests, 8);
        assert_eq!(ACTIVE.load(Ordering::Relaxed), 0);
        for (id, slot) in ids.into_iter().zip(&mut slots) {
            assert_eq!(access(slot, id, -1), EXPIRED);
            assert_eq!(access(slot, id, -1), STALE);
        }
        assert_eq!(
            std::fs::read_dir("/proc/self/fd").unwrap().count(),
            baseline
        );
    }

    #[test]
    #[ignore = "requires a private X11 display for selection ownership"]
    fn x11_selection_round_trip() {
        let _guard = X11_TEST.lock().unwrap();
        let el = rt_winit_event_loop_new();
        let win = rt_winit_window_new(el, 320, 240, 0);
        assert!(win > 0);
        let op = |id, index| rt_winit_clipboard_v1(win, id, index);
        assert_eq!(op(0, -1), 1);
        let (conn, screen) = x11rb::connect(None).unwrap();
        let owner = conn.generate_id().unwrap();
        conn.create_window(
            0,
            owner,
            conn.setup().roots[screen].root,
            0,
            0,
            1,
            1,
            0,
            WindowClass::INPUT_ONLY,
            0,
            &CreateWindowAux::new(),
        )
        .unwrap()
        .check()
        .unwrap();
        let clipboard = conn
            .intern_atom(false, b"CLIPBOARD")
            .unwrap()
            .reply()
            .unwrap()
            .atom;
        conn.set_selection_owner(owner, clipboard, CURRENT_TIME)
            .unwrap()
            .check()
            .unwrap();
        for data in [
            "가\t2\r\n3\t4".as_bytes().to_vec(),
            vec![88; LIMIT],
            vec![97; 2],
            vec![65; LIMIT + 1],
            vec![],
            vec![255],
        ] {
            let id = op(0, 0);
            assert!(id > 0);
            assert_eq!(op(0, 0), PENDING);
            assert_eq!(op(id + 1, -1), STALE);
            assert_eq!(op(id, -1), PENDING);
            let until = Instant::now() + TIMEOUT;
            let req = loop {
                assert!(Instant::now() < until);
                if let Some(Event::SelectionRequest(req)) = conn.poll_for_event().unwrap() {
                    break req;
                }
                std::thread::sleep(Duration::from_millis(2));
            };
            conn.change_property8(
                PropMode::REPLACE,
                req.requestor,
                req.property,
                req.target,
                &data,
            )
            .unwrap();
            conn.send_event(
                false,
                req.requestor,
                EventMask::NO_EVENT,
                SelectionNotifyEvent {
                    response_type: SELECTION_NOTIFY_EVENT,
                    sequence: 0,
                    time: req.time,
                    requestor: req.requestor,
                    selection: req.selection,
                    target: req.target,
                    property: req.property,
                },
            )
            .unwrap();
            conn.flush().unwrap();
            let len = loop {
                let n = op(id, -1);
                if n != PENDING {
                    break n;
                }
                std::thread::sleep(Duration::from_millis(2));
            };
            if data.len() > LIMIT {
                assert_eq!(len, TOO_LARGE);
            } else if std::str::from_utf8(&data).is_err() {
                assert_eq!(len, FAILED);
            } else {
                assert_eq!(len, data.len() as i64);
                let mut buffer = vec![0; len as usize];
                let take = |token, buf: &mut [u8]| unsafe {
                    rt_winit_clipboard_take_v1(win, token, buf.as_mut_ptr(), buf.len() as i64)
                };
                assert_eq!(take(id + 1, &mut buffer), STALE);
                if len == 2 {
                    assert_eq!(take(id, &mut buffer[..1]), FAILED);
                    assert_eq!(buffer, vec![0, 0]);
                    assert_eq!(take(id, &mut buffer), STALE);
                    continue;
                }
                let start = Instant::now();
                let copied = take(id, &mut buffer);
                if data.len() == LIMIT {
                    eprintln!(
                        "X11 ready selection bulk take: {copied} bytes in {:?}",
                        start.elapsed()
                    );
                }
                assert_eq!(copied, len);
                assert_eq!(buffer, data);
                assert_eq!(take(id, &mut buffer), STALE);
            }
            assert_eq!(op(id, -1), STALE);
        }
        let pending = op(0, 0);
        assert!(pending > 0);
        assert!(rt_winit_window_free(win));
        assert_eq!(op(pending, -1), STALE);
        // A dropped receiver must release its permit even when the owner is silent.
        let deadline = Instant::now() + TIMEOUT + Duration::from_millis(500);
        while Instant::now() < deadline && ACTIVE.load(Ordering::Relaxed) != 0 {
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(ACTIVE.load(Ordering::Relaxed), 0);
    }
}
