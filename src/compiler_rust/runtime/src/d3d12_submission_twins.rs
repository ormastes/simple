//! Fail-closed Rust twins of the C-only `rt_d3d12_*` DirectX 12 capsule
//! API (`src/runtime/runtime_d3d12_core.c`). The Rust runtime has no D3D12
//! device/fence/timestamp machinery of its own -- these are
//! dual-implementation-ratchet twins matching C's non-Windows `#else` stub
//! path (and C's pure-math `rt_d3d12_scale_timestamp_ns`).
//!
//! `runtime_d3d12_core.c`, linked by build.rs on every target, is the sole
//! owner of the unmangled C ABI. These twins deliberately retain Rust symbol
//! mangling so exporting them never collides with C.

pub extern "C" fn rt_d3d12_hardware_adapter_identity() -> i64 {
    0
}

pub extern "C" fn rt_d3d12_create_fence() -> i64 {
    0
}

pub extern "C" fn rt_d3d12_wait_fence(_fence_id: i64, _timeout_ms: i64) -> i64 {
    -1
}

pub extern "C" fn rt_d3d12_destroy_fence(_fence_id: i64) -> i64 {
    0
}

pub extern "C" fn rt_d3d12_timestamp_queries_supported() -> i64 {
    0
}

pub extern "C" fn rt_d3d12_create_timestamp_query() -> i64 {
    0
}

pub extern "C" fn rt_d3d12_begin_timestamp_query(_ts_id: i64) -> i64 {
    0
}

pub extern "C" fn rt_d3d12_end_timestamp_query(_ts_id: i64) -> i64 {
    0
}

pub extern "C" fn rt_d3d12_resolve_timestamp_ns(_ts_id: i64, _out_info_ptr: i64) -> i64 {
    -1
}

pub extern "C" fn rt_d3d12_destroy_timestamp_query(_ts_id: i64) -> i64 {
    0
}

pub extern "C" fn rt_d3d12_scale_timestamp_ns(
    t0_arg: i64,
    t1_arg: i64,
    freq_arg: i64,
    disjoint: i64,
) -> i64 {
    if disjoint != 0 || freq_arg <= 0 {
        return 0;
    }
    let t0 = t0_arg as u64;
    let t1 = t1_arg as u64;
    if t1 < t0 {
        return 0;
    }
    let freq = freq_arg as u64;
    let delta = t1 - t0;
    let sec = delta / freq;
    let rem = delta % freq;
    if sec > (i64::MAX as u64) / 1_000_000_000 {
        return i64::MAX;
    }
    let rem_ns = (((rem as f64) * 1_000_000_000.0) / (freq as f64)) as u64;
    let ns = sec * 1_000_000_000 + rem_ns;
    if ns > i64::MAX as u64 {
        i64::MAX
    } else {
        ns as i64
    }
}

pub extern "C" fn rt_d3d12_submission_submit() -> i64 {
    0
}

pub extern "C" fn rt_d3d12_submission_poll(_submission_id: i64) -> i64 {
    -1
}

pub extern "C" fn rt_d3d12_submission_complete(_submission_id: i64) -> i64 {
    -1
}

pub extern "C" fn rt_d3d12_submission_retire(_submission_id: i64) -> i64 {
    -1
}

pub extern "C" fn rt_d3d12_submission_abandon(_submission_id: i64) -> i64 {
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rust_d3d12_twins_fail_closed() {
        assert_eq!(rt_d3d12_hardware_adapter_identity(), 0);
        assert_eq!(rt_d3d12_create_fence(), 0);
        assert_eq!(rt_d3d12_timestamp_queries_supported(), 0);
        assert_eq!(rt_d3d12_create_timestamp_query(), 0);
        assert_eq!(rt_d3d12_submission_submit(), 0);
        for id in [-1, 0, 1, i64::MAX] {
            assert_eq!(rt_d3d12_wait_fence(id, 0), -1);
            assert_eq!(rt_d3d12_destroy_fence(id), 0);
            assert_eq!(rt_d3d12_begin_timestamp_query(id), 0);
            assert_eq!(rt_d3d12_end_timestamp_query(id), 0);
            assert_eq!(rt_d3d12_resolve_timestamp_ns(id, 0), -1);
            assert_eq!(rt_d3d12_destroy_timestamp_query(id), 0);
            assert_eq!(rt_d3d12_submission_poll(id), -1);
            assert_eq!(rt_d3d12_submission_complete(id), -1);
            assert_eq!(rt_d3d12_submission_retire(id), -1);
            assert_eq!(rt_d3d12_submission_abandon(id), 0);
        }
        assert_eq!(rt_d3d12_scale_timestamp_ns(1000, 20200, 19_200_000, 0), 1_000_000);
        assert_eq!(rt_d3d12_scale_timestamp_ns(1000, 20200, 19_200_000, 1), 0);
        assert_eq!(rt_d3d12_scale_timestamp_ns(1000, 20200, 0, 0), 0);
        assert_eq!(rt_d3d12_scale_timestamp_ns(20200, 1000, 19_200_000, 0), 0);
    }
}
