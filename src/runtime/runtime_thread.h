/*
 * Simple Runtime Threading Library - Header
 *
 * Cross-platform threading primitives for multi-threaded async runtime.
 * Supports pthread (Linux/macOS) and Windows threads.
 *
 * Design: SFFI-compatible, two-tier pattern.
 * All handles are opaque i64 values for Simple FFI.
 */

#ifndef SPL_RUNTIME_THREAD_H
#define SPL_RUNTIME_THREAD_H

#ifdef __cplusplus
extern "C" {
#endif

#include <stdint.h>
#include <stdbool.h>
#include "runtime_any_ops.h"
#include "runtime_string_ffi.h"

/* ===== Thread Handle (opaque) ===== */

typedef int64_t spl_thread_handle;
typedef int64_t spl_mutex_handle;
typedef int64_t spl_condvar_handle;

/* ===== Thread Management ===== */

/**
 * Create and start a new thread.
 *
 * Args:
 *   entry_point: Function pointer to thread entry (void* fn(void*))
 *   arg: Opaque argument passed to entry point
 *
 * Returns:
 *   Thread handle (> 0) on success, 0 on failure
 */
spl_thread_handle spl_thread_create(void* (*entry_point)(void*), void* arg);

/**
 * Wait for thread to complete.
 *
 * Args:
 *   handle: Thread handle from spl_thread_create
 *
 * Returns:
 *   true if joined successfully, false on error
 */
bool spl_thread_join(spl_thread_handle handle);

int64_t rt_thread_spawn_isolated(int64_t fn_ptr, int64_t env_ptr);
int64_t rt_thread_spawn_isolated_with_args(int64_t fn_ptr, int64_t data1, int64_t data2);
int64_t rt_thread_spawn_isolated_kind(int64_t kind, int64_t closure, int64_t data);
int64_t rt_thread_spawn_isolated_with_args_kind(int64_t kind, int64_t fn_ptr, int64_t data1, int64_t data2);
int64_t rt_thread_join(int64_t handle);
int64_t rt_thread_is_done(int64_t handle);
int64_t rt_thread_error(int64_t handle);
int64_t rt_thread_error_limited(int64_t handle);
int64_t rt_thread_id(int64_t handle);
void    rt_thread_free(int64_t handle);
void    rt_thread_sleep(int64_t millis);
void    rt_thread_yield(void);

/* ===== 32-bit Phase-Cell Futex / Parking Wait & Wake (v1) ===== */
/* Wait codes: 0 = woken/spurious, 1 = value mismatch, 2 = timed out, -1 = invalid ptr/error. */
int64_t rt_phase_cell_wait_u32_v1(int64_t word_ptr, int64_t expected_u32, int64_t timeout_ns);
/* Wake up to `count` waiters (`count < 0` wakes all). Returns woken count (>= 0) or -1. */
int64_t rt_phase_cell_wake_v1(int64_t word_ptr, int64_t count);
/* Thread-local slots. Tagged value reads return RT_NIL (0x3) and raw i64 reads
 * return 0 when unset or invalid; handles are never reused. */
int64_t rt_thread_local_new(void);
int64_t rt_thread_local_get(int64_t handle);
void    rt_thread_local_set(int64_t handle, int64_t value);
int64_t rt_thread_local_get_i64(int64_t handle);
void    rt_thread_local_set_i64(int64_t handle, int64_t value);
void    rt_thread_local_free(int64_t handle);
int64_t rt_pool_submit(int64_t fn_ptr, int64_t env_ptr);
int64_t rt_pool_join(int64_t handle);
int64_t rt_pool_is_done(int64_t handle);
int64_t rt_pool_set_parallelism(int64_t workers);
int64_t rt_pool_get_parallelism(void);
int64_t rt_pool_uses_global_fifo_queue(void);
int64_t rt_pool_uses_work_stealing(void);
int64_t rt_pool_safepoint(void);
int64_t rt_pool_worker_active(void);
int64_t rt_pool_submitted_count(void);
int64_t rt_pool_completed_count(void);
int64_t rt_pool_pending_count(void);
int64_t rt_pool_busy_count(void);
int64_t rt_pool_blocked_count(void);
int64_t rt_pool_state_create_v1(int64_t capacity);
int64_t rt_pool_state_try_submit_i64_v1(int64_t state_handle, int64_t entry_fn, int64_t input_i64);
int64_t rt_pool_state_try_submit_i64_kind_v1(int64_t state_handle, int64_t kind, int64_t entry_fn, int64_t input_i64);
int64_t rt_pool_task_status_i64_v1(int64_t task_handle);
int64_t rt_pool_task_join_i64_v1(int64_t task_handle);
int64_t rt_pool_task_release_i64_v1(int64_t task_handle);
int64_t rt_pool_state_close_v1(int64_t state_handle);
int64_t rt_pool_state_join_idle_v1(int64_t state_handle);
int64_t rt_pool_state_outstanding_v1(int64_t state_handle);
int64_t rt_pool_state_pending_v1(int64_t state_handle);
int64_t rt_pool_state_running_v1(int64_t state_handle);
int64_t rt_pool_state_completed_v1(int64_t state_handle);
int64_t rt_pool_state_destroy_v1(int64_t state_handle);

/**
 * Detach thread (no join required).
 *
 * Args:
 *   handle: Thread handle from spl_thread_create
 *
 * Returns:
 *   true if detached successfully, false on error
 */
bool spl_thread_detach(spl_thread_handle handle);

/**
 * Get current thread ID.
 *
 * Returns:
 *   Platform-specific thread ID
 */
int64_t spl_thread_current_id(void);

/**
 * Sleep current thread.
 *
 * Args:
 *   millis: Sleep duration in milliseconds
 */
void spl_thread_sleep(int64_t millis);

/**
 * Initialize threading subsystem.
 * Called once at startup before any threads are created.
 * Safe to call multiple times (idempotent).
 */
void spl_thread_init(void);

/**
 * Yield CPU to other threads.
 */
void spl_thread_yield(void);

/* ===== Mutex (Mutual Exclusion) ===== */

/**
 * Create new mutex.
 *
 * Returns:
 *   Mutex handle (> 0) on success, 0 on failure
 */
spl_mutex_handle spl_mutex_create(void);

/**
 * Lock mutex (blocking).
 *
 * Args:
 *   handle: Mutex handle from spl_mutex_create
 *
 * Returns:
 *   true if locked, false on error
 */
bool spl_mutex_lock(spl_mutex_handle handle);

/**
 * Try to lock mutex (non-blocking).
 *
 * Args:
 *   handle: Mutex handle from spl_mutex_create
 *
 * Returns:
 *   true if locked, false if already locked or error
 */
bool spl_mutex_try_lock(spl_mutex_handle handle);

/**
 * Unlock mutex.
 *
 * Args:
 *   handle: Mutex handle from spl_mutex_create
 *
 * Returns:
 *   true if unlocked, false on error
 */
bool spl_mutex_unlock(spl_mutex_handle handle);

/**
 * Destroy mutex.
 *
 * Args:
 *   handle: Mutex handle from spl_mutex_create
 */
void spl_mutex_destroy(spl_mutex_handle handle);

/* ===== Condition Variable ===== */

/**
 * Create new condition variable.
 *
 * Returns:
 *   Condvar handle (> 0) on success, 0 on failure
 */
spl_condvar_handle spl_condvar_create(void);

/**
 * Wait on condition variable (releases mutex, reacquires on wake).
 *
 * Args:
 *   cv_handle: Condvar handle from spl_condvar_create
 *   mutex_handle: Mutex handle (must be locked)
 *
 * Returns:
 *   true if woken, false on error
 */
bool spl_condvar_wait(spl_condvar_handle cv_handle, spl_mutex_handle mutex_handle);

/**
 * Wait with timeout (milliseconds).
 *
 * Args:
 *   cv_handle: Condvar handle from spl_condvar_create
 *   mutex_handle: Mutex handle (must be locked)
 *   timeout_ms: Timeout in milliseconds
 *
 * Returns:
 *   true if woken, false on timeout or error
 */
bool spl_condvar_wait_timeout(spl_condvar_handle cv_handle, spl_mutex_handle mutex_handle, int64_t timeout_ms);

/**
 * Signal one waiting thread.
 *
 * Args:
 *   handle: Condvar handle from spl_condvar_create
 *
 * Returns:
 *   true on success, false on error
 */
bool spl_condvar_signal(spl_condvar_handle handle);

/**
 * Signal all waiting threads.
 *
 * Args:
 *   handle: Condvar handle from spl_condvar_create
 *
 * Returns:
 *   true on success, false on error
 */
bool spl_condvar_broadcast(spl_condvar_handle handle);

/**
 * Destroy condition variable.
 *
 * Args:
 *   handle: Condvar handle from spl_condvar_create
 */
void spl_condvar_destroy(spl_condvar_handle handle);

/* ===== Platform Detection ===== */

/**
 * Get number of available CPU cores.
 *
 * Returns:
 *   Number of logical CPU cores
 */
int64_t spl_thread_cpu_count(void);

/* Current-thread AVX2 affinity lease. Linux only; other hosts fail closed. */
int64_t rt_cpu_affinity_avx2_acquire(void);
int64_t rt_cpu_affinity_avx2_generation(int64_t handle);
int64_t rt_cpu_affinity_avx2_thread_id(int64_t handle);
int64_t rt_cpu_affinity_avx2_cpu(int64_t handle);
bool rt_cpu_affinity_avx2_validate(int64_t handle, int64_t generation,
                                   int64_t thread_id, int64_t cpu);
bool rt_cpu_affinity_avx2_release(int64_t handle, int64_t generation,
                                  int64_t thread_id);
bool rt_cpu_affinity_avx2_call_enter(int64_t handle, int64_t generation,
                                     int64_t thread_id, int64_t cpu);
bool rt_cpu_affinity_avx2_call_exit(int64_t handle, int64_t generation,
                                    int64_t thread_id, int64_t cpu);

/* ===== Thread Pool Helper ===== */

/**
 * Spawn thread pool worker thread.
 *
 * Helper function for thread pool implementation.
 * Spawns a worker thread that calls worker_loop_entry(pool_id).
 *
 * Args:
 *   pool_id: Thread pool identifier passed to worker function
 *
 * Returns:
 *   Thread handle (> 0) on success, 0 on failure
 *
 * Note:
 *   Only works in compiled mode (not interpreter).
 *   Requires worker_loop_entry function to be linked.
 */
spl_thread_handle spl_thread_pool_spawn_worker(int64_t pool_id);

#ifdef __cplusplus
}
#endif

#endif /* SPL_RUNTIME_THREAD_H */
