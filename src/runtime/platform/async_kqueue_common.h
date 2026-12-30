/*
 * Shared kqueue driver helpers for async_freebsd.c and async_macos.c.
 *
 * Include in two phases:
 *   1. Define SPL_ASYNC_KQUEUE_PRELUDE before including to declare common
 *      POSIX/kqueue headers, OP_* constants, and SPL_KQUEUE_PENDING_OP_COMMON_FIELDS.
 *   2. After defining `pending_op`, `kqueue_driver`, and `kq_platform_sendfile()`,
 *      include again to instantiate the shared hash-table, submit, flush, poll,
 *      cancel, query, and driver-base helpers.
 */
#ifdef SPL_ASYNC_KQUEUE_PRELUDE
#undef SPL_ASYNC_KQUEUE_PRELUDE
#ifndef SPL_ASYNC_KQUEUE_PRELUDE_H
#define SPL_ASYNC_KQUEUE_PRELUDE_H

#include "../runtime_oom_private.h"
#include "async_driver.h"

#include <sys/event.h>
#include <sys/socket.h>
#include <sys/uio.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <sched.h>
#include <time.h>

#define OP_ACCEPT   1
#define OP_CONNECT  2
#define OP_RECV     3
#define OP_SEND     4
#define OP_SENDFILE 5
#define OP_READ     6
#define OP_WRITE    7
#define OP_OPEN     8
#define OP_CLOSE    9
#define OP_FSYNC    10
#define OP_TIMEOUT  11
#define OP_CHILD_EXIT 12  /* EVFILT_PROC NOTE_EXIT; result = WNOWAIT status peek */

#define SPL_KQUEUE_PENDING_OP_COMMON_FIELDS \
    int64_t     op_id;                      \
    int         op_type;                    \
    int64_t     fd;                         \
    char*       buf;                        \
    int64_t     buf_len;                    \
    int64_t     offset;                     \
    const char* path;                       \
    int64_t     flags;                      \
    int64_t     mode;                       \
    int64_t     sock_fd;                    \
    int64_t     file_fd;                    \
    int64_t     timeout_ms;                 \
    const char* addr;                       \
    int64_t     port;                       \
    int         submitted;                  \
    int         completed;                  \
    int64_t     result

#endif /* SPL_ASYNC_KQUEUE_PRELUDE_H */
#else
#ifndef SPL_ASYNC_KQUEUE_COMMON_H
#define SPL_ASYNC_KQUEUE_COMMON_H

/* ================================================================
 * Hash Table Helpers
 * ================================================================ */

static int64_t hash_slot(int64_t op_id, int64_t cap) {
    return (uint64_t)op_id % (uint64_t)cap;
}

static pending_op* find_op(kqueue_driver* kd, int64_t op_id) {
    int64_t idx = hash_slot(op_id, kd->ops_cap);
    for (int64_t i = 0; i < kd->ops_cap; i++) {
        int64_t slot = (idx + i) % kd->ops_cap;
        if (kd->ops[slot].op_id == op_id)
            return &kd->ops[slot];
        if (kd->ops[slot].op_id == 0)
            return NULL;
    }
    return NULL;
}

static pending_op* insert_op(kqueue_driver* kd, int64_t op_id) {
    if (kd->ops_count * 2 >= kd->ops_cap) {
        int64_t new_cap = kd->ops_cap * 2;
        pending_op* new_ops = (pending_op*)calloc((size_t)new_cap, sizeof(pending_op));
        if (!new_ops) return NULL;
        for (int64_t i = 0; i < kd->ops_cap; i++) {
            if (kd->ops[i].op_id != 0) {
                int64_t s = hash_slot(kd->ops[i].op_id, new_cap);
                while (new_ops[s].op_id != 0)
                    s = (s + 1) % new_cap;
                new_ops[s] = kd->ops[i];
            }
        }
        free(kd->ops);
        kd->ops = new_ops;
        kd->ops_cap = new_cap;
    }
    int64_t idx = hash_slot(op_id, kd->ops_cap);
    while (kd->ops[idx].op_id != 0)
        idx = (idx + 1) % kd->ops_cap;
    kd->ops[idx].op_id = op_id;
    kd->ops_count++;
    return &kd->ops[idx];
}

static void remove_op(kqueue_driver* kd, int64_t op_id) {
    int64_t idx = hash_slot(op_id, kd->ops_cap);
    for (int64_t i = 0; i < kd->ops_cap; i++) {
        int64_t slot = (idx + i) % kd->ops_cap;
        if (kd->ops[slot].op_id == op_id) {
            if (kd->ops[slot].buf) free(kd->ops[slot].buf);
            if (kd->ops[slot].path) free((void*)kd->ops[slot].path);
            if (kd->ops[slot].addr) free((void*)kd->ops[slot].addr);
            memset(&kd->ops[slot], 0, sizeof(pending_op));
            kd->ops_count--;
            /* rehash subsequent cluster entries */
            int64_t next = (slot + 1) % kd->ops_cap;
            while (kd->ops[next].op_id != 0) {
                pending_op tmp = kd->ops[next];
                memset(&kd->ops[next], 0, sizeof(pending_op));
                kd->ops_count--;
                pending_op* re = insert_op(kd, tmp.op_id);
                if (re) {
                    int64_t saved_id = re->op_id;
                    *re = tmp;
                    re->op_id = saved_id;
                }
                next = (next + 1) % kd->ops_cap;
            }
            return;
        }
        if (kd->ops[slot].op_id == 0) return;
    }
}

/* ================================================================
 * Helpers
 * ================================================================ */

static int64_t next_id(kqueue_driver* kd) {
    return ++kd->base.next_op_id;
}

static void set_nonblocking(int fd) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags >= 0) fcntl(fd, F_SETFL, flags | O_NONBLOCK);
}


static int64_t kq_submit_accept(spl_driver* d, int64_t listen_fd) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_ACCEPT;
    op->fd = listen_fd;
    return id;
}

static int64_t kq_submit_connect(spl_driver* d, int64_t fd,
                                  const char* addr, int64_t port) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_CONNECT;
    op->fd = fd;
    op->addr = rt_oom_strdup("connect address", addr);
    op->port = port;
    return id;
}

static int64_t kq_submit_recv(spl_driver* d, int64_t fd, int64_t buf_size) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_RECV;
    op->fd = fd;
    op->buf_len = buf_size;
    return id;
}

static int64_t kq_submit_send(spl_driver* d, int64_t fd,
                               const char* data, int64_t len) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_SEND;
    op->fd = fd;
    op->buf = (char*)malloc((size_t)len);
    if (!op->buf) { remove_op(kd, id); return -ENOMEM; }
    memcpy(op->buf, data, (size_t)len);
    op->buf_len = len;
    return id;
}

static int64_t kq_submit_sendfile(spl_driver* d, int64_t sock_fd,
                                   int64_t file_fd, int64_t offset,
                                   int64_t len) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_SENDFILE;
    op->sock_fd = sock_fd;
    op->file_fd = file_fd;
    op->offset = offset;
    op->buf_len = len;
    return id;
}


static int64_t kq_submit_write(spl_driver* d, int64_t fd,
                                const char* data, int64_t len,
                                int64_t offset) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_WRITE;
    op->fd = fd;
    op->buf = (char*)malloc((size_t)len);
    if (!op->buf) { remove_op(kd, id); return -ENOMEM; }
    memcpy(op->buf, data, (size_t)len);
    op->buf_len = len;
    op->offset = offset;
    return id;
}

static int64_t kq_submit_open(spl_driver* d, const char* path,
                               int64_t flags, int64_t mode) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_OPEN;
    op->path = rt_oom_strdup("file path", path);
    op->flags = flags;
    op->mode = mode;
    return id;
}

static int64_t kq_submit_close(spl_driver* d, int64_t fd) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_CLOSE;
    op->fd = fd;
    return id;
}

static int64_t kq_submit_fsync(spl_driver* d, int64_t fd) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_FSYNC;
    op->fd = fd;
    return id;
}

static int64_t kq_submit_timeout(spl_driver* d, int64_t timeout_ms) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_TIMEOUT;
    op->timeout_ms = timeout_ms;
    return id;
}
static int64_t kq_submit_child_exit(spl_driver* d, int64_t pid) {
    kqueue_driver* kd = (kqueue_driver*)d;
    if (pid <= 0 || pid > 0x7fffffffLL) return -EINVAL;
    /* Fail closed before allocating: a pid we cannot observe is -ESRCH. */
    if (kill((pid_t)pid, 0) != 0 && errno != EPERM) return -ESRCH;
    int64_t id = next_id(kd);
    pending_op* op = insert_op(kd, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_CHILD_EXIT;
    op->fd = pid;
    return id;
}

static int kq_flush_net_or_timer_op(kqueue_driver* kd, pending_op* op, int64_t* submitted) {
    switch (op->op_type) {
    case OP_ACCEPT: {
        struct kevent ev;
        EV_SET(&ev, (uintptr_t)op->fd, EVFILT_READ, EV_ADD | EV_ONESHOT,
               0, 0, (void*)(intptr_t)op->op_id);
        kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL);
        op->submitted = 1;
        (*submitted)++;
        return 1;
    }
    case OP_CONNECT: {
        struct sockaddr_in sa;
        memset(&sa, 0, sizeof(sa));
        sa.sin_family = AF_INET;
        sa.sin_port = htons((uint16_t)op->port);
        inet_pton(AF_INET, op->addr, &sa.sin_addr);
        set_nonblocking((int)op->fd);
        int rc = connect((int)op->fd, (struct sockaddr*)&sa, sizeof(sa));
        if (rc == 0) {
            op->result = 0;
            op->completed = 1;
        } else if (errno == EINPROGRESS) {
            struct kevent ev;
            EV_SET(&ev, (uintptr_t)op->fd, EVFILT_WRITE,
                   EV_ADD | EV_ONESHOT, 0, 0, (void*)(intptr_t)op->op_id);
            kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL);
        } else {
            op->result = -errno;
            op->completed = 1;
        }
        op->submitted = 1;
        (*submitted)++;
        return 1;
    }
    case OP_RECV: {
        struct kevent ev;
        EV_SET(&ev, (uintptr_t)op->fd, EVFILT_READ, EV_ADD | EV_ONESHOT,
               0, 0, (void*)(intptr_t)op->op_id);
        kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL);
        op->submitted = 1;
        (*submitted)++;
        return 1;
    }
    case OP_SEND: {
        struct kevent ev;
        EV_SET(&ev, (uintptr_t)op->fd, EVFILT_WRITE, EV_ADD | EV_ONESHOT,
               0, 0, (void*)(intptr_t)op->op_id);
        kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL);
        op->submitted = 1;
        (*submitted)++;
        return 1;
    }
    case OP_SENDFILE: {
        struct kevent ev;
        EV_SET(&ev, (uintptr_t)op->sock_fd, EVFILT_WRITE,
               EV_ADD | EV_ONESHOT, 0, 0, (void*)(intptr_t)op->op_id);
        kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL);
        op->submitted = 1;
        (*submitted)++;
        return 1;
    }
    case OP_TIMEOUT: {
        struct kevent ev;
        EV_SET(&ev, (uintptr_t)op->op_id, EVFILT_TIMER,
               EV_ADD | EV_ONESHOT, 0, (intptr_t)op->timeout_ms,
               (void*)(intptr_t)op->op_id);
        kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL);
        op->submitted = 1;
        (*submitted)++;
        return 1;
    }
    case OP_CHILD_EXIT: {
        struct kevent ev;
        EV_SET(&ev, (uintptr_t)op->fd, EVFILT_PROC, EV_ADD | EV_ONESHOT,
               NOTE_EXIT, 0, (void*)(intptr_t)op->op_id);
        if (kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL) != 0) {
            /* Already gone: complete inline so the exit is never lost. */
            op->result = spl_posix_child_exit_peek(op->fd);
            op->completed = 1;
        }
        op->submitted = 1;
        (*submitted)++;
        return 1;
    }
    default:
        return 0;
    }
}

static spl_completion kq_take_op_completion(kqueue_driver* kd, pending_op* op) {
    spl_completion sc = {
        .id = op->op_id, .result = op->result, .flags = 0,
        .data = NULL, .data_len = 0
    };
    if ((op->op_type == OP_RECV || op->op_type == OP_READ) && op->result > 0) {
        sc.data     = op->buf;
        sc.data_len = op->result;
        op->buf     = NULL;
    }
    remove_op(kd, op->op_id);
    return sc;
}

static int64_t kq_drain_ready_ops(kqueue_driver* kd, spl_completion* out,
                                  int64_t count, int64_t max) {
    for (int64_t i = 0; i < kd->ops_cap && count < max; i++) {
        pending_op* op = &kd->ops[i];
        if (op->op_id != 0 && op->completed) {
            out[count++] = kq_take_op_completion(kd, op);
        }
    }
    return count;
}

static inline struct timespec* kq_timeout_to_timespec(int64_t timeout_ms, struct timespec* ts) {
    if (timeout_ms == 0) {
        *ts = (struct timespec){0, 0};
        return ts;
    }
    if (timeout_ms > 0) {
        ts->tv_sec = timeout_ms / 1000;
        ts->tv_nsec = (timeout_ms % 1000) * 1000000L;
        return ts;
    }
    return NULL;
}

static void kq_complete_net_or_timer_op(kqueue_driver* kd, pending_op* op,
                                        spl_completion* out, int64_t* count) {
    switch (op->op_type) {
    case OP_ACCEPT: {
        struct sockaddr_in client;
        socklen_t clen = sizeof(client);
        int client_fd = accept((int)op->fd, (struct sockaddr*)&client, &clen);
        if (client_fd >= 0) {
            /* As the epoll and io_uring owners: a child must not hold it. */
            (void)fcntl(client_fd, F_SETFD, FD_CLOEXEC);
            set_nonblocking(client_fd);
            op->result = client_fd;
        } else {
            op->result = -errno;
        }
        break;
    }
    case OP_CONNECT: {
        int err = 0;
        socklen_t elen = sizeof(err);
        getsockopt((int)op->fd, SOL_SOCKET, SO_ERROR, &err, &elen);
        op->result = err ? -err : 0;
        break;
    }
    case OP_RECV: {
        op->buf = (char*)malloc((size_t)op->buf_len);
        if (!op->buf) { op->result = -ENOMEM; break; }
        ssize_t r = recv((int)op->fd, op->buf, (size_t)op->buf_len, 0);
        op->result = (r >= 0) ? r : -errno;
        break;
    }
    case OP_SEND: {
        ssize_t r = send((int)op->fd, op->buf, (size_t)op->buf_len, 0);
        op->result = (r >= 0) ? r : -errno;
        break;
    }
    case OP_SENDFILE:
        op->result = kq_platform_sendfile(op);
        break;
    case OP_TIMEOUT:
        op->result = 0;
        break;
    case OP_CHILD_EXIT:
        op->result = spl_posix_child_exit_peek(op->fd);
        break;
    default:
        op->result = -ENOTSUP;
        break;
    }
    out[(*count)++] = kq_take_op_completion(kd, op);
}

static void kq_cancel_net_or_timer_filter(kqueue_driver* kd, pending_op* op) {
    if (op->op_type == OP_ACCEPT || op->op_type == OP_RECV) {
        struct kevent ev;
        EV_SET(&ev, (uintptr_t)op->fd, EVFILT_READ, EV_DELETE, 0, 0, NULL);
        kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL);
    } else if (op->op_type == OP_CONNECT || op->op_type == OP_SEND ||
               op->op_type == OP_SENDFILE) {
        struct kevent ev;
        int cancel_fd = (op->op_type == OP_SENDFILE) ? (int)op->sock_fd : (int)op->fd;
        EV_SET(&ev, (uintptr_t)cancel_fd, EVFILT_WRITE, EV_DELETE, 0, 0, NULL);
        kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL);
    } else if (op->op_type == OP_TIMEOUT) {
        struct kevent ev;
        EV_SET(&ev, (uintptr_t)op->op_id, EVFILT_TIMER, EV_DELETE, 0, 0, NULL);
        kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL);
    } else if (op->op_type == OP_CHILD_EXIT) {
        struct kevent ev;
        EV_SET(&ev, (uintptr_t)op->fd, EVFILT_PROC, EV_DELETE, 0, 0, NULL);
        kevent(kd->kq_fd, &ev, 1, NULL, 0, NULL);
    }
}

static const char* kq_backend_name(spl_driver* d) {
    (void)d;
    return "kqueue";
}

static spl_backend_type kq_backend_type_fn(spl_driver* d) {
    (void)d;
    return SPL_BACKEND_KQUEUE;
}

static bool kq_supports_sendfile(spl_driver* d) {
    (void)d;
    return true;
}

#define SPL_KQUEUE_VTABLE_COMMON_FIELDS   \
    .destroy          = kq_destroy,       \
    .submit_accept    = kq_submit_accept, \
    .submit_connect   = kq_submit_connect,\
    .submit_recv      = kq_submit_recv,   \
    .submit_send      = kq_submit_send,   \
    .submit_sendfile  = kq_submit_sendfile,\
    .submit_read      = kq_submit_read,   \
    .submit_write     = kq_submit_write,  \
    .submit_open      = kq_submit_open,   \
    .submit_close     = kq_submit_close,  \
    .submit_fsync     = kq_submit_fsync,  \
    .submit_timeout   = kq_submit_timeout,\
    .flush            = kq_flush,         \
    .poll             = kq_poll,          \
    .cancel           = kq_cancel,        \
    .backend_name     = kq_backend_name,  \
    .backend_type_fn  = kq_backend_type_fn,\
    .supports_sendfile = kq_supports_sendfile

static kqueue_driver* kq_alloc_driver_base(int64_t queue_depth,
                                           const spl_driver_vtable* vtable,
                                           int64_t* depth_out) {
    if (queue_depth <= 0) queue_depth = 256;
    int kq = kqueue();
    if (kq < 0) return NULL;
    kqueue_driver* kd = (kqueue_driver*)calloc(1, sizeof(kqueue_driver));
    if (!kd) { close(kq); return NULL; }
    kd->base.vtable = vtable;
    kd->base.next_op_id = 0;
    kd->kq_fd = kq;
    kd->ops_cap = queue_depth * 2;
    kd->ops = (pending_op*)calloc((size_t)kd->ops_cap, sizeof(pending_op));
    if (!kd->ops) { close(kq); free(kd); return NULL; }
    kd->ops_count = 0;
    if (depth_out) *depth_out = queue_depth;
    return kd;
}

#endif /* SPL_ASYNC_KQUEUE_COMMON_H */
#endif /* SPL_ASYNC_KQUEUE_PRELUDE */
