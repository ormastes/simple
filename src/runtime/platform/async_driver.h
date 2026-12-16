/*
 * Unified Async I/O Completion Driver — Interface Header
 *
 * Abstracts io_uring (Linux 5.1+), epoll (Linux <5.1), kqueue (macOS/FreeBSD),
 * and IOCP (Windows) behind a single completion-based (proactor) API.
 *
 * All backends implement this interface. The dispatch layer (async_driver.c)
 * selects the best available backend at creation time.
 *
 * Design:
 *   - All operations are submit-then-flush-then-poll (batched)
 *   - submit_* returns an op_id (monotonically increasing i64)
 *   - flush() pushes queued operations to the kernel
 *   - poll() harvests completions into caller-provided array
 *   - Readiness-based backends (epoll/kqueue) emulate completion internally
 *
 * Thread safety:
 *   - Each spl_driver instance is single-threaded (one per worker)
 *   - Thread-per-core model: no locking needed within a driver
 */

#ifndef SPL_ASYNC_DRIVER_H
#define SPL_ASYNC_DRIVER_H

#ifdef __cplusplus
extern "C" {
#endif

#include <stdint.h>
#include <stdbool.h>

/* ===== Opaque Driver Handle ===== */

typedef struct spl_driver spl_driver;

/* ===== Completion Result ===== */

typedef struct spl_completion {
    int64_t id;        /* operation ID from submit_* */
    int64_t result;    /* bytes transferred (>=0) or negative errno on error */
    int64_t flags;     /* platform-specific flags (e.g. IORING_CQE_F_MORE) */
    char*   data;      /* recv/read buffer (owned; NULL for other ops) */
    int64_t data_len;  /* actual bytes in data (== result when result > 0) */
} spl_completion;

/* ===== Backend Type ===== */

typedef enum {
    SPL_BACKEND_NONE     = 0,
    SPL_BACKEND_IO_URING = 1,
    SPL_BACKEND_EPOLL    = 2,
    SPL_BACKEND_KQUEUE   = 3,
    SPL_BACKEND_IOCP     = 4
} spl_backend_type;

/* ===== Lifecycle ===== */

/*
 * Create a new driver instance with the best available backend.
 * queue_depth: hint for internal queue size (e.g. 256, 1024, 4096)
 * Returns NULL on failure.
 */
spl_driver* spl_driver_create(int64_t queue_depth);

/*
 * Destroy driver and release all resources.
 * Cancels any pending operations.
 */
void spl_driver_destroy(spl_driver* d);

/* ===== Submit Operations ===== */
/* All return a unique op_id (>0) on success, or negative errno on error. */
/* Operations are queued until flush() is called.                          */

/* Network */
int64_t spl_driver_submit_accept(spl_driver* d, int64_t listen_fd);
int64_t spl_driver_submit_connect(spl_driver* d, int64_t fd, const char* addr, int64_t port);
int64_t spl_driver_submit_recv(spl_driver* d, int64_t fd, int64_t buf_size);
int64_t spl_driver_submit_send(spl_driver* d, int64_t fd, const char* data, int64_t len);
int64_t spl_driver_submit_sendfile(spl_driver* d, int64_t sock_fd, int64_t file_fd,
                                    int64_t offset, int64_t len);

/* File I/O */
int64_t spl_driver_submit_read(spl_driver* d, int64_t fd, int64_t buf_size, int64_t offset);
int64_t spl_driver_submit_write(spl_driver* d, int64_t fd, const char* data,
                                 int64_t len, int64_t offset);
int64_t spl_driver_submit_open(spl_driver* d, const char* path, int64_t flags, int64_t mode);
int64_t spl_driver_submit_close(spl_driver* d, int64_t fd);
int64_t spl_driver_submit_fsync(spl_driver* d, int64_t fd);

/* Timer */
int64_t spl_driver_submit_timeout(spl_driver* d, int64_t timeout_ms);

/*
 * Child-exit completion (2026-12-16). Register a child process so its exit
 * is delivered as ONE completion instead of being probed. The completion
 * `result` is the child's exit code (>= 0; a signal death is -(128+signo) as
 * rt_process_wait reports it), or -errno when observation failed. The driver
 * never reaps on POSIX (waitid WNOWAIT peek) and never closes the spawn's
 * retained handle on Windows, so the coordinator's existing
 * process_wait/process_poll_exit_v1 path stays the single reaper.
 * Backends: IOCP (RegisterWaitForSingleObject -> PostQueuedCompletionStatus),
 * io_uring/epoll (pidfd), kqueue (EVFILT_PROC NOTE_EXIT).
 * Returns the op id (> 0), -ENOTSUP when the backend has no child-exit arm,
 * -ESRCH when `pid` cannot be opened, or another negative errno.
 */
int64_t spl_driver_submit_child_exit(spl_driver* d, int64_t pid);

#if !defined(_WIN32)
#include <sys/types.h>
#include <sys/wait.h>
#include <signal.h>
#include <errno.h>
#include <string.h>
/* Shared by the pidfd and kqueue child-exit arms: peek the exit status of
 * `pid` WITHOUT reaping (WNOWAIT), decoded exactly as rt_process_wait reports
 * it (exit code, or -(128+signo) for a signal death). -EAGAIN = not exited
 * yet (spurious readiness); other negatives are -errno. */
static inline int64_t spl_posix_child_exit_peek(int64_t pid) {
    siginfo_t si;
    memset(&si, 0, sizeof(si));
    if (waitid(P_PID, (id_t)pid, &si, WEXITED | WNOHANG | WNOWAIT) != 0)
        return -(int64_t)errno;
    if (si.si_pid == 0) return -EAGAIN;
    if (si.si_code == CLD_EXITED) return (int64_t)si.si_status;
    return -(128 + (int64_t)si.si_status);
}
#endif

/* ===== Batch Control ===== */

/*
 * Flush all queued operations to the kernel.
 * Returns number of operations submitted, or negative errno on error.
 */
int64_t spl_driver_flush(spl_driver* d);

/* ===== Poll for Completions ===== */

/*
 * Wait for completions and fill the output array.
 * out:        caller-allocated array of spl_completion
 * max:        maximum completions to return
 * timeout_ms: -1 = block forever, 0 = non-blocking, >0 = timeout in ms
 * Returns number of completions, or negative errno on error.
 */
int64_t spl_driver_poll(spl_driver* d, spl_completion* out, int64_t max,
                         int64_t timeout_ms);

/* Release the owned payload returned in one completion.  Completion arrays
 * are caller-owned, while read/recv payloads are allocated by the backend. */
void spl_completion_release(spl_completion* completion);

/* ===== Cancel ===== */

/*
 * Cancel a pending operation by op_id.
 * Returns true if cancellation was submitted, false if op not found.
 */
bool spl_driver_cancel(spl_driver* d, int64_t op_id);

/* ===== Query ===== */

const char* spl_driver_backend_name(spl_driver* d);
spl_backend_type spl_driver_backend_type(spl_driver* d);
bool spl_driver_supports_sendfile(spl_driver* d);
bool spl_driver_supports_zero_copy(spl_driver* d);

/* ===== Backend-Specific Constructors (internal) ===== */
/* Called by spl_driver_create() dispatch logic.         */

#if defined(__linux__)
spl_driver* spl_driver_create_uring(int64_t queue_depth);
spl_driver* spl_driver_create_epoll(int64_t queue_depth);
#elif defined(__APPLE__)
spl_driver* spl_driver_create_kqueue(int64_t queue_depth);
#elif defined(__FreeBSD__)
spl_driver* spl_driver_create_kqueue(int64_t queue_depth);
#elif defined(_WIN32)
spl_driver* spl_driver_create_iocp(int64_t queue_depth);
#endif

/* ===== Virtual Dispatch Table ===== */
/* Each backend fills this vtable at creation time. */

typedef struct spl_driver_vtable {
    void    (*destroy)(spl_driver* d);
    int64_t (*submit_accept)(spl_driver* d, int64_t listen_fd);
    int64_t (*submit_connect)(spl_driver* d, int64_t fd, const char* addr, int64_t port);
    int64_t (*submit_recv)(spl_driver* d, int64_t fd, int64_t buf_size);
    int64_t (*submit_send)(spl_driver* d, int64_t fd, const char* data, int64_t len);
    int64_t (*submit_sendfile)(spl_driver* d, int64_t sock_fd, int64_t file_fd,
                                int64_t offset, int64_t len);
    int64_t (*submit_read)(spl_driver* d, int64_t fd, int64_t buf_size, int64_t offset);
    int64_t (*submit_write)(spl_driver* d, int64_t fd, const char* data,
                             int64_t len, int64_t offset);
    int64_t (*submit_open)(spl_driver* d, const char* path, int64_t flags, int64_t mode);
    int64_t (*submit_close)(spl_driver* d, int64_t fd);
    int64_t (*submit_fsync)(spl_driver* d, int64_t fd);
    int64_t (*submit_timeout)(spl_driver* d, int64_t timeout_ms);
    int64_t (*flush)(spl_driver* d);
    int64_t (*poll)(spl_driver* d, spl_completion* out, int64_t max, int64_t timeout_ms);
    bool    (*cancel)(spl_driver* d, int64_t op_id);
    const char* (*backend_name)(spl_driver* d);
    spl_backend_type (*backend_type_fn)(spl_driver* d);
    bool    (*supports_sendfile)(spl_driver* d);
    bool    (*supports_zero_copy)(spl_driver* d);
    /* Appended last (2026-12-16) so older backend tables stay valid; NULL =
     * no child-exit arm, the dispatcher answers -ENOTSUP. */
    int64_t (*submit_child_exit)(spl_driver* d, int64_t pid);
} spl_driver_vtable;

/* ===== Base Driver Structure ===== */
/* Backends embed this as the first member for polymorphism. */

struct spl_driver {
    const spl_driver_vtable* vtable;
    int64_t next_op_id;   /* monotonically increasing operation ID counter */
};

/* ===== Legacy epoll FFI (used by event_loop.spl) ===== */

int64_t  rt_epoll_create(void);
int64_t  rt_epoll_ctl(int64_t epfd, int64_t op, int64_t fd, int64_t events);
/* Returns SplArray* of i64 pairs: [fd, events, fd, events, ...] */
struct SplArray;
struct SplArray* rt_epoll_wait(int64_t epfd, int64_t max_events, int64_t timeout_ms);
bool     rt_socket_set_nonblocking(int64_t fd, bool enabled);

/* ===== Flat Handle-Based Driver FFI ===== */
#ifndef SIMPLE_ASYNC_DRIVER_NO_FLAT_API
int64_t rt_driver_create(int64_t queue_depth);
void    rt_driver_destroy(int64_t handle);
int64_t rt_driver_submit_accept(int64_t handle, int64_t listen_fd);
int64_t rt_driver_submit_connect(int64_t handle, int64_t fd,
                                 const char* addr, int64_t addr_len, int64_t port);
int64_t rt_driver_submit_recv(int64_t handle, int64_t fd, int64_t buf_size);
int64_t rt_driver_submit_send(int64_t handle, int64_t fd, const char* data, int64_t len);
int64_t rt_driver_submit_sendfile(int64_t handle, int64_t sock_fd,
                                  int64_t file_fd, int64_t offset, int64_t len);
int64_t rt_driver_submit_read(int64_t handle, int64_t fd, int64_t buf_size, int64_t offset);
int64_t rt_driver_submit_write(int64_t handle, int64_t fd,
                               const char* data, int64_t len, int64_t offset);
int64_t rt_driver_submit_open(int64_t handle, const char* path,
                              int64_t path_len, int64_t flags, int64_t mode);
int64_t rt_driver_submit_close(int64_t handle, int64_t fd);
int64_t rt_driver_submit_fsync(int64_t handle, int64_t fd);
int64_t rt_driver_submit_timeout(int64_t handle, int64_t timeout_ms);
int64_t rt_driver_submit_child_exit(int64_t handle, int64_t pid);
int64_t rt_driver_flush(int64_t handle);
int64_t rt_driver_poll(int64_t handle, int64_t max, int64_t timeout_ms);
int64_t spl_driver_poll_count(int64_t handle);
int64_t rt_driver_poll_id(int64_t handle, int64_t index);
int64_t rt_driver_poll_result(int64_t handle, int64_t index);
int64_t rt_driver_poll_flags(int64_t handle, int64_t index);
int64_t rt_driver_poll_data(int64_t handle, int64_t index);
int64_t rt_driver_poll_data_len(int64_t handle, int64_t index);
const uint8_t* rt_driver_poll_data_ptr(int64_t handle, int64_t index);
int64_t spl_driver_poll_batch_copy(int64_t handle, int64_t* out_ids,
                                  int64_t* out_results, int64_t* out_flags, int64_t max);
bool    rt_driver_cancel(int64_t handle, int64_t op_id);
int64_t rt_driver_backend_name(int64_t handle);
const char* rt_driver_backend_name_ptr(int64_t handle);
bool    rt_driver_supports_sendfile(int64_t handle);
bool    rt_driver_supports_zero_copy(int64_t handle);
#endif

#ifdef __cplusplus
}
#endif

#endif /* SPL_ASYNC_DRIVER_H */
