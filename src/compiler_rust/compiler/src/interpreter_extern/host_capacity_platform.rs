//! Host snapshots shared by the interpreter adapters; independently testable
//! without rebuilding or deploying the bootstrap seed.

#[cfg(windows)]
mod windows {
    use windows_sys::Win32::System::SystemInformation::{GlobalMemoryStatusEx, MEMORYSTATUSEX};

    #[repr(C)]
    #[derive(Default)]
    struct PerformanceInfo {
        size: u32,
        commit_total: usize,
        commit_limit: usize,
        commit_peak: usize,
        physical_total: usize,
        physical_available: usize,
        system_cache: usize,
        kernel_total: usize,
        kernel_paged: usize,
        kernel_nonpaged: usize,
        page_size: usize,
        handles: u32,
        processes: u32,
        threads: u32,
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn K32GetPerformanceInfo(info: *mut PerformanceInfo, size: u32) -> i32;
        fn GetDiskFreeSpaceExW(path: *const u16, available: *mut u64, total: *mut u64, free: *mut u64) -> i32;
    }

    pub fn memory_headroom() -> i64 {
        let mut status = MEMORYSTATUSEX {
            dwLength: std::mem::size_of::<MEMORYSTATUSEX>() as u32,
            ..unsafe { std::mem::zeroed() }
        };
        if unsafe { GlobalMemoryStatusEx(&mut status) } == 0 {
            return 0;
        }
        if status.ullAvailPhys > i64::MAX as u64 || status.ullAvailPageFile > i64::MAX as u64 {
            return 0;
        }
        status.ullAvailPhys.min(status.ullAvailPageFile) as i64
    }

    pub fn commit_headroom() -> i64 {
        let size = std::mem::size_of::<PerformanceInfo>() as u32;
        let mut info = PerformanceInfo {
            size,
            ..Default::default()
        };
        if unsafe { K32GetPerformanceInfo(&mut info, size) } == 0 || info.page_size == 0 {
            return 0;
        }
        info.commit_limit
            .checked_sub(info.commit_total)
            .and_then(|pages| pages.checked_mul(info.page_size))
            .and_then(|bytes| i64::try_from(bytes).ok())
            .unwrap_or(0)
    }

    pub fn disk_headroom(path: &str) -> i64 {
        if path.is_empty() || path.len() >= 4096 || path.contains('\0') {
            return 0;
        }
        let wide: Vec<u16> = path.encode_utf16().chain(std::iter::once(0)).collect();
        let mut available = 0;
        if unsafe {
            GetDiskFreeSpaceExW(
                wide.as_ptr(),
                &mut available,
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        } == 0
        {
            return 0;
        }
        i64::try_from(available).unwrap_or(0)
    }
}

#[cfg(windows)]
pub use windows::{memory_headroom, commit_headroom, disk_headroom};

#[cfg(target_os = "macos")]
mod macos {
    pub fn memory_headroom() -> i64 {
        let mut total_mem: u64 = 0;
        let mut total_len: libc::size_t = std::mem::size_of::<u64>();
        let name = c"hw.memsize";
        let sysctl_ok = unsafe {
            libc::sysctlbyname(
                name.as_ptr(),
                &mut total_mem as *mut u64 as *mut libc::c_void,
                &mut total_len,
                std::ptr::null_mut(),
                0,
            )
        } == 0
            && total_len == std::mem::size_of::<u64>()
            && total_mem > 0;

        let host = unsafe { libc::mach_host_self() };
        let mut vmstat: libc::vm_statistics64 = unsafe { std::mem::zeroed() };
        let mut count = libc::HOST_VM_INFO64_COUNT;
        let stat_kr = unsafe {
            libc::host_statistics64(
                host,
                libc::HOST_VM_INFO64,
                &mut vmstat as *mut libc::vm_statistics64 as libc::host_info64_t,
                &mut count,
            )
        };
        let page_size = unsafe { libc::vm_page_size } as u64;
        if stat_kr != libc::KERN_SUCCESS || page_size == 0 {
            return 0;
        }
        let avail_pages = (vmstat.free_count as u64)
            .saturating_add(vmstat.inactive_count as u64)
            .saturating_add(vmstat.speculative_count as u64)
            .saturating_add(vmstat.purgeable_count as u64);
        let Some(mut headroom) = avail_pages.checked_mul(page_size) else {
            return 0;
        };
        if sysctl_ok && headroom > total_mem {
            headroom = total_mem;
        }
        i64::try_from(headroom).unwrap_or(0)
    }
}

#[cfg(target_os = "macos")]
pub use macos::memory_headroom;

#[cfg(not(any(windows, target_os = "macos")))]
pub fn memory_headroom() -> i64 {
    0
}
#[cfg(not(windows))]
pub fn commit_headroom() -> i64 {
    0
}
/// Bytes available to the caller on the volume holding `path`; 0 when it
/// cannot be measured. Same statvfs measurement as the runtime twin
/// (`rt_host_disk_headroom_bytes_v1` in runtime file_ops.rs): a stub 0 here
/// made `simple test` (interpreter dispatch) disagree with `simple run`.
#[cfg(unix)]
pub fn disk_headroom(path: &str) -> i64 {
    if path.is_empty() || path.len() >= 4096 {
        return 0;
    }
    let Ok(c_path) = std::ffi::CString::new(path) else {
        return 0;
    };
    let mut stat: libc::statvfs = unsafe { std::mem::zeroed() };
    if unsafe { libc::statvfs(c_path.as_ptr(), &mut stat) } != 0 {
        return 0;
    }
    let available = (stat.f_bavail as u128) * (stat.f_frsize as u128);
    i64::try_from(available).unwrap_or(i64::MAX)
}
#[cfg(not(any(windows, unix)))]
pub fn disk_headroom(_path: &str) -> i64 {
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn disk_invalid_paths_fail_closed() {
        for path in ["", "\0", "missing-capacity-volume-849fae:\\"] {
            assert_eq!(disk_headroom(path), 0, "path: {path:?}");
        }
        assert_eq!(disk_headroom(&"x".repeat(4096)), 0);
    }

    #[cfg(unix)]
    #[test]
    fn unix_disk_headroom_reports_real_capacity() {
        assert!(disk_headroom(".") > 0);
        assert_eq!(disk_headroom("/missing-capacity-dir-849fae/x"), 0);
    }

    #[cfg(windows)]
    #[test]
    fn windows_snapshots_report_real_capacity() {
        assert!(memory_headroom() > 0);
        assert!(commit_headroom() > 0);
        let path = std::env::current_dir().unwrap();
        assert!(disk_headroom(path.to_str().unwrap()) > 0);
    }

    #[cfg(windows)]
    #[test]
    fn windows_disk_snapshot_preserves_unicode() {
        let path = std::env::temp_dir().join(format!("simple-capacity-한글-{}", std::process::id()));
        std::fs::create_dir_all(&path).unwrap();
        let available = disk_headroom(path.to_str().unwrap());
        std::fs::remove_dir(&path).unwrap();
        assert!(available > 0);
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn macos_memory_headroom_reports_real_capacity() {
        assert!(memory_headroom() > 0);
    }

    #[cfg(not(any(windows, target_os = "macos")))]
    #[test]
    fn unsupported_platform_returns_unavailable() {
        assert_eq!(memory_headroom(), 0);
        assert_eq!(commit_headroom(), 0);
        #[cfg(not(unix))]
        assert_eq!(disk_headroom("."), 0);
    }
}
