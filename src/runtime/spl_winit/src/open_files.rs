//! Files that the desktop asks a running app to open. macOS sends a double
//! click in Finder as `application:openURLs:`, never as an argument, and winit
//! 0.30 does not implement it. Other systems pass the path in argv.

use std::cell::RefCell;
use std::collections::VecDeque;

thread_local! {
    static OPENED: RefCell<VecDeque<String>> = const { RefCell::new(VecDeque::new()) };
}

/// Add the method to winit's own application delegate. Call after the event
/// loop is built (winit sets the delegate there) and before the first pump.
#[cfg(target_os = "macos")]
pub(crate) fn install() {
    use objc2::ffi::{class_addMethod, objc_class};
    use objc2::runtime::{AnyClass, AnyObject, Sel};
    use objc2::{class, msg_send, sel};
    use objc2_foundation::{NSArray, NSURL};

    unsafe extern "C" fn open_urls(
        _this: *mut AnyObject,
        _cmd: Sel,
        _app: *mut AnyObject,
        urls: *mut NSArray<NSURL>,
    ) {
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let Some(urls) = (unsafe { urls.as_ref() }) else {
                return;
            };
            for url in urls.iter() {
                if !unsafe { url.isFileURL() } {
                    continue;
                }
                if let Some(path) = unsafe { url.path() } {
                    push(path.to_string());
                }
            }
        }));
    }

    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
        let app: *mut AnyObject = msg_send![class!(NSApplication), sharedApplication];
        let delegate: *mut AnyObject = msg_send![app, delegate];
        if delegate.is_null() {
            return;
        }
        let class: *const AnyClass = msg_send![delegate, class];
        let imp: unsafe extern "C" fn(*mut AnyObject, Sel, *mut AnyObject, *mut NSArray<NSURL>) =
            open_urls;
        // False only when the class already answers it; then winit does the work.
        class_addMethod(
            class as *mut objc_class,
            sel!(application:openURLs:).as_ptr(),
            Some(std::mem::transmute(imp)),
            c"v@:@@".as_ptr(),
        );
    }));
}

#[cfg(any(target_os = "macos", test))]
const MAX_OPENED: usize = 1024;
#[cfg(any(target_os = "macos", test))]
const MAX_PATH_BYTES: usize = 65536;

#[cfg(any(target_os = "macos", test))]
fn push(path: String) {
    if !path.is_empty() && path.len() <= MAX_PATH_BYTES {
        OPENED.with(|q| {
            let mut q = q.borrow_mut();
            if q.len() < MAX_OPENED {
                q.push_back(path);
            }
        });
    }
}

/// Copy the next path as UTF-8 and remove it. Returns its length, 0 when there
/// is none, or the needed size (keeping the path) when `cap` is too small.
///
/// # Safety
/// `buf` must be valid for `cap` bytes.
#[no_mangle]
pub unsafe extern "C" fn spl_winit_take_opened_file(buf: *mut u8, cap: i64) -> i64 {
    OPENED.with(|q| {
        let mut q = q.borrow_mut();
        let Some(path) = q.front() else {
            return 0;
        };
        let len = path.len();
        if !buf.is_null() && cap >= 0 && len <= cap as usize {
            unsafe { std::ptr::copy_nonoverlapping(path.as_ptr(), buf, len) };
            q.pop_front();
        }
        len as i64
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn takes_paths_in_order_and_keeps_one_that_does_not_fit() {
        let mut buf = [0u8; 16];
        unsafe {
            assert_eq!(spl_winit_take_opened_file(buf.as_mut_ptr(), 16), 0);
            push("/a/é.csv".into());
            push("/b.csv".into());
            assert_eq!(spl_winit_take_opened_file(buf.as_mut_ptr(), 4), 9);
            assert_eq!(spl_winit_take_opened_file(buf.as_mut_ptr(), 16), 9);
            assert_eq!(&buf[..9], "/a/é.csv".as_bytes());
            assert_eq!(spl_winit_take_opened_file(buf.as_mut_ptr(), 16), 6);
            assert_eq!(spl_winit_take_opened_file(buf.as_mut_ptr(), 16), 0);
        }
    }
}
