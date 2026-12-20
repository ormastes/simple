/*
 * Async I/O Driver — macOS kqueue Backend
 *
 * kqueue + threadpool implementation:
 *   - Network I/O: kqueue readiness notification, then perform syscall, yield completion
 *   - File I/O:    threadpool workers (kqueue has no native file async)
 *   - Timers:      EVFILT_TIMER (native kqueue timer support)
 *   - sendfile:    macOS sendfile(fd, s, offset, &len, NULL, 0)
 *
 * Pending operations are tracked in an open-addressing hash table keyed by op_id.
 * The threadpool uses a work_queue/done_queue pair protected by mutexes.
 */

#if defined(__APPLE__)

#define SPL_ASYNC_KQUEUE_PRELUDE
#include "async_kqueue_common.h"

/* ================================================================
 * Pending Operation
 * ================================================================ */

typedef struct {
    SPL_KQUEUE_PENDING_OP_COMMON_FIELDS;
} pending_op;

/* ================================================================
 * Driver Structure
 * ================================================================ */

typedef struct {
    int64_t op_id;
    int     op_type;
    int64_t fd;
    int64_t flags;
    int64_t mode;
    int64_t offset;
    int64_t buf_len;
    char*   buf;
    char*   path;
} tp_work_item;

#define KQ_TP_WAKE_IDENT ((uintptr_t)0x53504c5450ULL)

typedef struct {
    spl_driver      base;
    int             kq_fd;

    /* open-addressing hash table for pending ops */
    pending_op*     ops;
    int64_t         ops_cap;
    int64_t         ops_count;

    /* threadpool for file I/O */
    pthread_t*      pool_threads;
    int             pool_size;

    /* work queue: ring buffer of value items owned cleanly by workers */
    tp_work_item*   work_queue;
    int64_t         work_head;
    int64_t         work_tail;
    int64_t         work_cap;
    pthread_mutex_t work_mutex;
    pthread_cond_t  work_cond;

    /* done queue: ring buffer of completions from workers */
    spl_completion* done_queue;
    int64_t         done_head;
    int64_t         done_tail;
    int64_t         done_cap;
    pthread_mutex_t done_mutex;

    volatile int    shutdown;
} kqueue_driver;

static int64_t kq_platform_sendfile(pending_op* op) {
    off_t sent_len = (off_t)op->buf_len;
    /* macOS sendfile: sendfile(fd, s, offset, &len, hdtr, flags) */
    int rc = sendfile((int)op->file_fd, (int)op->sock_fd,
                      (off_t)op->offset, &sent_len, NULL, 0);
    if (rc == 0 || (rc == -1 && errno == EAGAIN)) {
        return (int64_t)sent_len;
    }
    return -errno;
}

#include "async_kqueue_common.h"

/* ================================================================
 * Threadpool Worker
 * ================================================================ */

static int64_t execute_file_op(tp_work_item* op) {
    int64_t res = -ENOTSUP;
    switch (op->op_type) {
    case OP_READ: {
        op->buf = (char*)malloc((size_t)op->buf_len);
        if (!op->buf) { res = -ENOMEM; break; }
        ssize_t r = pread((int)op->fd, op->buf, (size_t)op->buf_len, (off_t)op->offset);
        res = (r >= 0) ? (int64_t)r : (int64_t)(-errno);
        break;
    }
    case OP_WRITE: {
        ssize_t r = pwrite((int)op->fd, op->buf, (size_t)op->buf_len, (off_t)op->offset);
        res = (r >= 0) ? (int64_t)r : (int64_t)(-errno);
        break;
    }
    case OP_OPEN: {
        int fd = open(op->path, (int)op->flags, (mode_t)op->mode);
        res = (fd >= 0) ? (int64_t)fd : (int64_t)(-errno);
        break;
    }
    case OP_CLOSE:
        res = (close((int)op->fd) == 0) ? 0 : (int64_t)(-errno);
        break;
    case OP_FSYNC:
        res = (fsync((int)op->fd) == 0) ? 0 : (int64_t)(-errno);
        break;
    default:
        res = -ENOTSUP;
        break;
    }
    return res;
}

static void kq_push_done_completion(kqueue_driver* kd, spl_completion sc) {
    pthread_mutex_lock(&kd->done_mutex);
    if ((kd->done_tail - kd->done_head) < kd->done_cap) {
        kd->done_queue[kd->done_tail % kd->done_cap] = sc;
        kd->done_tail++;
    } else if (sc.data) {
        free(sc.data);
    }
    pthread_mutex_unlock(&kd->done_mutex);

    struct kevent trig;
    EV_SET(&trig, KQ_TP_WAKE_IDENT, EVFILT_USER, 0, NOTE_TRIGGER, 0, NULL);
    (void)kevent(kd->kq_fd, &trig, 1, NULL, 0, NULL);
}

static void* threadpool_worker(void* arg) {
    kqueue_driver* kd = (kqueue_driver*)arg;
    while (!kd->shutdown) {
        tp_work_item item;

        pthread_mutex_lock(&kd->work_mutex);
        while (kd->work_head == kd->work_tail && !kd->shutdown)
            pthread_cond_wait(&kd->work_cond, &kd->work_mutex);
        if (kd->shutdown) {
            pthread_mutex_unlock(&kd->work_mutex);
            break;
        }
        item = kd->work_queue[kd->work_head % kd->work_cap];
        kd->work_head++;
        pthread_mutex_unlock(&kd->work_mutex);

        int64_t res = execute_file_op(&item);
        if (item.path) {
            free(item.path);
            item.path = NULL;
        }

        spl_completion sc_tp = {
            .id = item.op_id, .result = res, .flags = 0,
            .data = NULL, .data_len = 0
        };
        if (item.op_type == OP_READ && res > 0 && item.buf) {
            sc_tp.data = item.buf;
            sc_tp.data_len = res;
            item.buf = NULL;
        } else if (item.buf) {
            free(item.buf);
            item.buf = NULL;
        }

        kq_push_done_completion(kd, sc_tp);
    }
    return NULL;
}

/* ================================================================
 * VTable Implementations
 * ================================================================ */

static void kq_destroy(spl_driver* d) {
    kqueue_driver* kd = (kqueue_driver*)d;

    /* signal threadpool shutdown */
    kd->shutdown = 1;
    pthread_mutex_lock(&kd->work_mutex);
    pthread_cond_broadcast(&kd->work_cond);
    pthread_mutex_unlock(&kd->work_mutex);
    for (int i = 0; i < kd->pool_size; i++)
        pthread_join(kd->pool_threads[i], NULL);
    free(kd->pool_threads);

    pthread_mutex_destroy(&kd->work_mutex);
    pthread_cond_destroy(&kd->work_cond);
    pthread_mutex_destroy(&kd->done_mutex);

    while (kd->work_head != kd->work_tail) {
        tp_work_item* rem = &kd->work_queue[kd->work_head % kd->work_cap];
        if (rem->buf) free(rem->buf);
        if (rem->path) free(rem->path);
        kd->work_head++;
    }
    while (kd->done_head != kd->done_tail) {
        spl_completion* rem = &kd->done_queue[kd->done_head % kd->done_cap];
        if (rem->data) free(rem->data);
        kd->done_head++;
    }
    free(kd->work_queue);
    free(kd->done_queue);

    /* free pending ops */
    for (int64_t i = 0; i < kd->ops_cap; i++) {
        if (kd->ops[i].op_id != 0) {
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
    return id;
}

/* ================================================================
 * Flush — push queued ops to kqueue or threadpool
 * ================================================================ */

static int64_t kq_flush(spl_driver* d) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t submitted = 0;

    for (int64_t i = 0; i < kd->ops_cap; i++) {
        pending_op* op = &kd->ops[i];
        if (op->op_id == 0 || op->submitted || op->completed) continue;
        (void)kq_flush_net_or_timer_op(kd, op, &submitted);
    }

    for (int64_t i = 0; i < kd->ops_cap; ) {
        pending_op* op = &kd->ops[i];
        if (op->op_id != 0 && !op->submitted && !op->completed &&
            (op->op_type == OP_READ || op->op_type == OP_WRITE ||
             op->op_type == OP_OPEN || op->op_type == OP_CLOSE ||
             op->op_type == OP_FSYNC)) {
            tp_work_item item;
            item.op_id = op->op_id;
            item.op_type = op->op_type;
            item.fd = op->fd;
            item.flags = op->flags;
            item.mode = op->mode;
            item.offset = op->offset;
            item.buf_len = op->buf_len;
            item.buf = op->buf;
            item.path = (char*)op->path;
            op->buf = NULL;
            op->path = NULL;
            remove_op(kd, item.op_id);

            pthread_mutex_lock(&kd->work_mutex);
            if ((kd->work_tail - kd->work_head) < kd->work_cap) {
                kd->work_queue[kd->work_tail % kd->work_cap] = item;
                kd->work_tail++;
                pthread_cond_signal(&kd->work_cond);
                pthread_mutex_unlock(&kd->work_mutex);
            } else {
                pthread_mutex_unlock(&kd->work_mutex);
                if (item.buf) free(item.buf);
                if (item.path) free(item.path);
                spl_completion err_sc = {
                    .id = item.op_id, .result = -EAGAIN, .flags = 0,
                    .data = NULL, .data_len = 0
                };
                kq_push_done_completion(kd, err_sc);
            }
            submitted++;
            /* remove_op rehashes cluster entries; restart scan so shifted entries are never skipped. */
            i = 0;
            continue;
        }
        i++;
    }
    return submitted;
}

static void kq_drain_done_queue(kqueue_driver* kd, spl_completion* out,
                                int64_t* count, int64_t max) {
    pthread_mutex_lock(&kd->done_mutex);
    while (kd->done_head != kd->done_tail && *count < max) {
        out[(*count)++] = kd->done_queue[kd->done_head % kd->done_cap];
        kd->done_head++;
    }
    pthread_mutex_unlock(&kd->done_mutex);
}

/* ================================================================
 * Poll — harvest completions from kqueue + done_queue
 * ================================================================ */

static int64_t kq_now_ns(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (int64_t)now.tv_sec * 1000000000LL + (int64_t)now.tv_nsec;
}

static int64_t kq_poll(spl_driver* d, spl_completion* out, int64_t max,
                        int64_t timeout_ms) {
    kqueue_driver* kd = (kqueue_driver*)d;
    int64_t count = 0;

    /* 1. Drain threadpool done_queue first */
    kq_drain_done_queue(kd, out, &count, max);

    /* 2. Also drain any already-completed ops (e.g. immediate connect) */
    count = kq_drain_ready_ops(kd, out, count, max);

    if (count > 0 || timeout_ms == 0) return count;

    /* 3. Poll kqueue in a deadline loop so stale EVFILT_USER or EINTR never
     * cuts timeout_ms short before an in-flight worker pushes its completion. */
    int64_t kq_max = max - count;
    if (kq_max <= 0) return count;

    struct kevent* events = (struct kevent*)malloc(sizeof(struct kevent) * (size_t)kq_max);
    if (!events) return count;

    int64_t deadline_ns = (timeout_ms > 0) ? (kq_now_ns() + timeout_ms * 1000000LL) : 0;

    for (;;) {
        struct timespec ts;
        struct timespec* ts_ptr = NULL;
        if (timeout_ms > 0) {
            int64_t rem_ns = deadline_ns - kq_now_ns();
            if (rem_ns <= 0) {
                ts.tv_sec = 0;
                ts.tv_nsec = 0;
            } else {
                ts.tv_sec = (time_t)(rem_ns / 1000000000LL);
                ts.tv_nsec = (long)(rem_ns % 1000000000LL);
            }
            ts_ptr = &ts;
        }

        int n = kevent(kd->kq_fd, NULL, 0, events, (int)kq_max, ts_ptr);

        for (int i = 0; i < n && count < max; i++) {
            if (events[i].filter == EVFILT_USER && events[i].ident == KQ_TP_WAKE_IDENT) {
                continue;
            }
            int64_t op_id = (int64_t)(intptr_t)events[i].udata;
            pending_op* op = find_op(kd, op_id);
            if (!op) continue;
            kq_complete_net_or_timer_op(kd, op, out, &count);
        }

        /* 4. Harvest threadpool completions signaled via EVFILT_USER */
        kq_drain_done_queue(kd, out, &count, max);

        if (count > 0) break;
        if (n == 0) break; /* kernel timeout expired */
        if (n < 0 && errno != EINTR) break;
        if (timeout_ms > 0 && kq_now_ns() >= deadline_ns) break;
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

    kq_cancel_net_or_timer_filter(kd, op);

    remove_op(kd, op_id);
    return true;
}

/* ================================================================
 * Query
 * ================================================================ */

static bool kq_supports_zero_copy(spl_driver* d) {
    (void)d;
    return false;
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

#define DEFAULT_POOL_SIZE 4

spl_driver* spl_driver_create_kqueue(int64_t queue_depth) {
    kqueue_driver* kd = kq_alloc_driver_base(queue_depth, &kqueue_vtable, &queue_depth);
    if (!kd) return NULL;
    int kq = kd->kq_fd;
    struct kevent wake_ev;
    EV_SET(&wake_ev, KQ_TP_WAKE_IDENT, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, NULL);
    (void)kevent(kq, &wake_ev, 1, NULL, 0, NULL);

    /* work queue */
    kd->work_cap = queue_depth * 2;
    kd->work_queue = (tp_work_item*)calloc((size_t)kd->work_cap, sizeof(tp_work_item));
    if (!kd->work_queue) { free(kd->ops); close(kq); free(kd); return NULL; }
    kd->work_head = 0;
    kd->work_tail = 0;

    /* done queue */
    kd->done_cap = queue_depth * 2;
    kd->done_queue = (spl_completion*)calloc((size_t)kd->done_cap, sizeof(spl_completion));
    if (!kd->done_queue) {
        free(kd->work_queue); free(kd->ops); close(kq); free(kd);
        return NULL;
    }
    kd->done_head = 0;
    kd->done_tail = 0;

    pthread_mutex_init(&kd->work_mutex, NULL);
    pthread_cond_init(&kd->work_cond, NULL);
    pthread_mutex_init(&kd->done_mutex, NULL);
    kd->shutdown = 0;

    /* threadpool */
    kd->pool_size = DEFAULT_POOL_SIZE;
    kd->pool_threads = (pthread_t*)malloc(sizeof(pthread_t) * (size_t)kd->pool_size);
    if (!kd->pool_threads) {
        pthread_mutex_destroy(&kd->work_mutex);
        pthread_cond_destroy(&kd->work_cond);
        pthread_mutex_destroy(&kd->done_mutex);
        free(kd->done_queue); free(kd->work_queue); free(kd->ops);
        close(kq); free(kd);
        return NULL;
    }
    for (int i = 0; i < kd->pool_size; i++)
        pthread_create(&kd->pool_threads[i], NULL, threadpool_worker, kd);

    return (spl_driver*)kd;
}

#endif /* defined(__APPLE__) */
