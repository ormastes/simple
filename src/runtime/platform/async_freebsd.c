/*
 * Async I/O Driver — FreeBSD kqueue Backend
 *
 * kqueue + kernel AIO implementation:
 *   - Network I/O: kqueue readiness notification, then perform syscall, yield completion
 *   - File I/O:    aio_read()/aio_write() with SIGEV_KEVENT → EVFILT_AIO delivers to kqueue
 *   - Timers:      EVFILT_TIMER (native kqueue timer support)
 *   - sendfile:    FreeBSD sendfile(fd, s, offset, nbytes, hdtr, sbytes, flags) with SF_NODISKIO
 *
 * Unlike the macOS backend, FreeBSD's kernel AIO integrates directly with kqueue,
 * eliminating the need for a userspace threadpool for file I/O.
 *
 * Pending operations are tracked in an open-addressing hash table keyed by op_id.
 */

#if defined(__FreeBSD__)

#define SPL_ASYNC_KQUEUE_PRELUDE
#include "async_kqueue_common.h"
#include <aio.h>

/* ================================================================
 * Pending Operation
 * ================================================================ */

typedef struct {
    SPL_KQUEUE_PENDING_OP_COMMON_FIELDS;
    struct aiocb  aio_cb;       /* for AIO operations */
} pending_op;

/* ================================================================
 * Driver Structure
 * ================================================================ */

typedef struct {
    spl_driver  base;
    int         kq_fd;

    /* open-addressing hash table for pending ops */
    pending_op* ops;
    int64_t     ops_cap;
    int64_t     ops_count;
} kqueue_driver;

static int64_t kq_platform_sendfile(pending_op* op) {
    off_t sbytes = 0;
    /*
     * FreeBSD sendfile:
     *   sendfile(fd, s, offset, nbytes, hdtr, sbytes, flags)
     * SF_NODISKIO: return EBUSY instead of blocking on disk I/O
     */
    int rc = sendfile((int)op->file_fd, (int)op->sock_fd,
                      (off_t)op->offset, (size_t)op->buf_len,
                      NULL, &sbytes, SF_NODISKIO);
    if (rc == 0 || (rc == -1 && (errno == EAGAIN || errno == EBUSY))) {
        return (int64_t)sbytes;
    }
    return -errno;
}

#include "async_kqueue_common.h"

/* ================================================================
 * VTable Implementations — Submit
 * ================================================================ */

static void kq_destroy(spl_driver* d) {
    kqueue_driver* kd = (kqueue_driver*)d;

    /* cancel any pending AIO */
    for (int64_t i = 0; i < kd->ops_cap; i++) {
        if (kd->ops[i].op_id != 0) {
            if (kd->ops[i].op_type == OP_READ || kd->ops[i].op_type == OP_WRITE) {
                aio_cancel((int)kd->ops[i].fd, &kd->ops[i].aio_cb);
            }
            if (kd->ops[i].buf) free(kd->ops[i].buf);
            if (kd->ops[i].path) free((void*)kd->ops[i].path);
            if (kd->ops[i].addr) free((void*)kd->ops[i].addr);
        }
    }
    free(kd->ops);
    close(kd->kq_fd);
    free(kd);
}

static int64_t kq_submit_read(spl_driver* d, int64_t fd,
                               int64_t buf_size, int64_t offset) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_READ;
    op->fd = fd;
    op->buf_len = buf_size;
    op->offset = offset;
    /* allocate buffer now so it persists through AIO */
    op->buf = (char*)malloc((size_t)buf_size);
    if (!op->buf) { remove_op(kd, id); return -ENOMEM; }
    return id;
}

/* ================================================================
 * Flush — push queued ops to kqueue or kernel AIO
 * ================================================================ */

static int64_t kq_flush(spl_driver* d) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t submitted = 0;

    for (int64_t i = 0; i < kd->ops_cap; i++) {
        pending_op* op = &kd->ops[i];
        if (op->op_id == 0 || op->submitted || op->completed) continue;

        if (kq_flush_net_or_timer_op(kd, op, &submitted)) {
            continue;
        }
        switch (op->op_type) {
        /* File I/O via kernel AIO with SIGEV_KEVENT */
        case OP_READ: {
            memset(&op->aio_cb, 0, sizeof(struct aiocb));
            op->aio_cb.aio_fildes = (int)op->fd;
            op->aio_cb.aio_buf = op->buf;
            op->aio_cb.aio_nbytes = (size_t)op->buf_len;
            op->aio_cb.aio_offset = (off_t)op->offset;
            op->aio_cb.aio_sigevent.sigev_notify = SIGEV_KEVENT;
            op->aio_cb.aio_sigevent.sigev_notify_kqueue = kd->kq_fd;
            op->aio_cb.aio_sigevent.sigev_value.sival_ptr =
                (void*)(intptr_t)op->op_id;
            if (aio_read(&op->aio_cb) == 0) {
                op->submitted = 1;
                submitted++;
            } else {
                op->result = -errno;
                op->completed = 1;
                op->submitted = 1;
                submitted++;
            }
            break;
        }
        case OP_WRITE: {
            memset(&op->aio_cb, 0, sizeof(struct aiocb));
            op->aio_cb.aio_fildes = (int)op->fd;
            op->aio_cb.aio_buf = op->buf;
            op->aio_cb.aio_nbytes = (size_t)op->buf_len;
            op->aio_cb.aio_offset = (off_t)op->offset;
            op->aio_cb.aio_sigevent.sigev_notify = SIGEV_KEVENT;
            op->aio_cb.aio_sigevent.sigev_notify_kqueue = kd->kq_fd;
            op->aio_cb.aio_sigevent.sigev_value.sival_ptr =
                (void*)(intptr_t)op->op_id;
            if (aio_write(&op->aio_cb) == 0) {
                op->submitted = 1;
                submitted++;
            } else {
                op->result = -errno;
                op->completed = 1;
                op->submitted = 1;
                submitted++;
            }
            break;
        }
        /* open/close/fsync: synchronous (no AIO support), complete immediately */
        case OP_OPEN: {
            int fd = open(op->path, (int)op->flags, (mode_t)op->mode);
            op->result = (fd >= 0) ? fd : -errno;
            op->completed = 1;
            op->submitted = 1;
            submitted++;
            break;
        }
        case OP_CLOSE:
            op->result = (close((int)op->fd) == 0) ? 0 : -errno;
            op->completed = 1;
            op->submitted = 1;
            submitted++;
            break;
        case OP_FSYNC:
            op->result = (fsync((int)op->fd) == 0) ? 0 : -errno;
            op->completed = 1;
            op->submitted = 1;
            submitted++;
            break;
        default:
            break;
        }
    }
    return submitted;
}

/* ================================================================
 * Poll — harvest completions from kqueue (network + AIO + timers)
 * ================================================================ */

static int64_t kq_poll(spl_driver* d, spl_completion* out, int64_t max,
                        int64_t timeout_ms) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t count = 0;

    /* 1. Drain any already-completed ops (sync open/close/fsync, immediate connect) */
    count = kq_drain_ready_ops(kd, out, count, max);

    if (count > 0 || timeout_ms == 0) return count;

    /* 2. Poll kqueue for network, AIO, and timer completions */
    struct timespec ts;
    struct timespec* ts_ptr = kq_timeout_to_timespec(timeout_ms, &ts);

    int64_t kq_max = max - count;
    if (kq_max <= 0) return count;

    struct kevent* events = (struct kevent*)malloc(sizeof(struct kevent) * (size_t)kq_max);
    if (!events) return count;

    int n = kevent(kd->kq_fd, NULL, 0, events, (int)kq_max, ts_ptr);

    for (int i = 0; i < n && count < max; i++) {
        if (events[i].filter == EVFILT_AIO) {
            /* AIO completion: udata carries the op_id via sigev_value */
            int64_t op_id = (int64_t)(intptr_t)events[i].udata;
            pending_op* op = find_op(kd, op_id);
            if (!op) continue;

            int aio_err = aio_error(&op->aio_cb);
            if (aio_err == 0) {
                ssize_t ret = aio_return(&op->aio_cb);
                op->result = (ret >= 0) ? ret : -errno;
            } else {
                op->result = -aio_err;
            }

            out[count++] = kq_take_op_completion(kd, op);
            continue;
        }

        /* Network / timer event: udata carries op_id */
        int64_t op_id = (int64_t)(intptr_t)events[i].udata;
        pending_op* op = find_op(kd, op_id);
        if (!op) continue;
        kq_complete_net_or_timer_op(kd, op, out, &count);
    }

    free(events);
    return count;
}

/* ================================================================
 * Cancel
 * ================================================================ */

static bool kq_cancel(spl_driver* d, int64_t op_id) {
    kqueue_driver* kd = (kqueue_driver*)d;
    pending_op* op = find_op(kd, op_id);
    if (!op) return false;

    /* Cancel AIO operations */
    if (op->op_type == OP_READ || op->op_type == OP_WRITE) {
        aio_cancel((int)op->fd, &op->aio_cb);
    }
    /* Remove kqueue filter if network op */
    else {
        kq_cancel_net_or_timer_filter(kd, op);
    }

    remove_op(kd, op_id);
    return true;
}

/* ================================================================
 * Query
 * ================================================================ */

static bool kq_supports_zero_copy(spl_driver* d) {
    (void)d;
    return true;  /* SF_NODISKIO provides zero-copy semantics */
}

/* ================================================================
 * VTable
 * ================================================================ */

static const spl_driver_vtable kqueue_vtable = {
    SPL_KQUEUE_VTABLE_COMMON_FIELDS,
    .supports_zero_copy = kq_supports_zero_copy,
    .submit_child_exit = kq_submit_child_exit,
};

/* ================================================================
 * Constructor
 * ================================================================ */

spl_driver* spl_driver_create_kqueue(int64_t queue_depth) {
    kqueue_driver* kd = kq_alloc_driver_base(queue_depth, &kqueue_vtable, NULL);
    return (spl_driver*)kd;
}

#endif /* defined(__FreeBSD__) */
