/*
 * Linux io_uring Backend for spl_driver
 *
 * Implements the unified async I/O completion driver interface using
 * io_uring (Linux 5.1+). Falls back to NULL when io_uring is not
 * available at compile time (SPL_HAS_IO_URING not defined) or at
 * runtime (kernel too old / init failure).
 *
 * Design notes:
 *   - Single-threaded, no locking (thread-per-core model)
 *   - Buffer tracking via open-addressed hash table keyed on op_id
 *   - Size-classed free-list buffer pool avoids per-SQE malloc/free
 *   - Batch CQE reaping via io_uring_peek_batch_cqe + io_uring_cq_advance
 *   - sendfile(2) is not natively supported by io_uring pre-6.x;
 *     we submit a NOP and execute sendfile(2) in poll() on completion
 *   - All submit_* calls queue into the SQ; flush() pushes to kernel
 */

#if defined(__linux__)

#ifdef SPL_HAS_IO_URING

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <stddef.h>
#include "async_driver.h"
#include <liburing.h>

#include <sys/sendfile.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <poll.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <signal.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <assert.h>
#include <linux/time_types.h>  /* __kernel_timespec */

#ifndef IORING_FEAT_EXT_ARG
#define IORING_FEAT_EXT_ARG (1U << 8)
#endif
#ifndef IORING_SQ_TASKRUN
#define IORING_SQ_TASKRUN (1U << 1)
#endif

struct spl_io_uring_getevents_arg {
    uint64_t sigmask;
    uint32_t sigmask_sz;
    uint32_t pad;
    uint64_t ts;
};

#if defined(IORING_VERSION_MAJOR) && !defined(LIBURING_UDATA_TIMEOUT)
/* Vendored minimal liburing subset lacks io_uring_peek_batch_cqe / io_uring_cq_advance. */
static inline void io_uring_cq_advance(struct io_uring *ring, unsigned nr)
{
    if (nr) {
        struct io_uring_cq *cq = &ring->cq;
        io_uring_smp_store_release(cq->khead, *cq->khead + nr);
    }
}

static inline unsigned io_uring_peek_batch_cqe(struct io_uring *ring,
                                               struct io_uring_cqe **cqes,
                                               unsigned count)
{
    struct io_uring_cq *cq = &ring->cq;
    unsigned tail = io_uring_smp_load_acquire(cq->ktail);
    unsigned head = *cq->khead;
    unsigned avail = tail - head;
    if (!avail)
        return 0;
    if (avail > count)
        avail = count;
    unsigned mask = cq->ring_mask;
    for (unsigned i = 0; i < avail; i++) {
        cqes[i] = &cq->cqes[(head + i) & mask];
    }
    return avail;
}
#endif

/* ===================================================================
 * Buffer tracking — open-addressed hash table {op_id -> buf_entry}
 * =================================================================== */

enum {
    BUF_OP_RECV    = 1,
    BUF_OP_READ    = 2,
    BUF_OP_CONNECT = 3,
    BUF_OP_OPEN    = 4,
    BUF_OP_TIMEOUT = 5,
    BUF_OP_SEND    = 6,
    BUF_OP_WRITE   = 7,
    BUF_OP_CHILD_EXIT = 8   /* buf=NULL, len = pidfd (closed on completion), pool_cap = pid */
};

typedef struct buf_entry {
    int64_t op_id;      /* 0 = empty slot */
    char*   buf;        /* allocated buffer (recv/read) or sockaddr (connect) */
    int64_t len;        /* buffer length */
    int64_t pool_cap;   /* pooled allocation capacity (0 if unpooled) */
    int     op_type;    /* BUF_OP_* */
    char*   path;       /* strdup'd path for open ops, NULL otherwise */
} buf_entry;

#define URING_POOL_BUCKETS 6
#define URING_POOL_MAX_PER_BUCKET 64
#define URING_CQE_BATCH 64

static const int64_t URING_POOL_SIZES[URING_POOL_BUCKETS] = {
    64, 256, 1024, 4096, 16384, 65536
};

typedef struct uring_pool_node {
    struct uring_pool_node* next;
} uring_pool_node;

/* Deferred sendfile operation: queued on submit, executed in poll */
typedef struct sendfile_op {
    int64_t op_id;
    int64_t sock_fd;
    int64_t file_fd;
    int64_t offset;
    int64_t len;
} sendfile_op;

typedef struct {
    spl_driver       base;
    struct io_uring  ring;
    buf_entry*       bufs;
    int64_t          bufs_cap;
    int64_t          bufs_count;
    int64_t          pending_submits;
    sendfile_op*     sf_ops;
    int64_t          sf_count;
    int64_t          sf_cap;
    uring_pool_node* pool_heads[URING_POOL_BUCKETS];
    int              pool_counts[URING_POOL_BUCKETS];
} uring_driver;

/* ---- buffer pool helpers ---- */

static int pool_bucket_for_size(int64_t size)
{
    for (int i = 0; i < URING_POOL_BUCKETS; i++) {
        if (size <= URING_POOL_SIZES[i])
            return i;
    }
    return -1;
}

static char* pool_acquire(uring_driver* ud, int64_t size, int64_t* out_cap)
{
    int64_t need = (size > 0) ? size : 1;
    int b = pool_bucket_for_size(need);
    if (b >= 0) {
        if (ud->pool_heads[b]) {
            uring_pool_node* node = ud->pool_heads[b];
            ud->pool_heads[b] = node->next;
            ud->pool_counts[b]--;
            *out_cap = URING_POOL_SIZES[b];
            return (char*)node;
        }
        char* ptr = (char*)malloc((size_t)URING_POOL_SIZES[b]);
        *out_cap = ptr ? URING_POOL_SIZES[b] : 0;
        return ptr;
    }
    *out_cap = 0;
    return (char*)malloc((size_t)need);
}

static void pool_release(uring_driver* ud, char* ptr, int64_t pool_cap)
{
    if (!ptr)
        return;
    if (pool_cap > 0) {
        for (int i = 0; i < URING_POOL_BUCKETS; i++) {
            if (URING_POOL_SIZES[i] == pool_cap) {
                if (ud->pool_counts[i] < URING_POOL_MAX_PER_BUCKET) {
                    uring_pool_node* node = (uring_pool_node*)ptr;
                    node->next = ud->pool_heads[i];
                    ud->pool_heads[i] = node;
                    ud->pool_counts[i]++;
                    return;
                }
                break;
            }
        }
    }
    free(ptr);
}

static void pool_destroy(uring_driver* ud)
{
    for (int i = 0; i < URING_POOL_BUCKETS; i++) {
        uring_pool_node* node = ud->pool_heads[i];
        while (node) {
            uring_pool_node* next = node->next;
            free(node);
            node = next;
        }
        ud->pool_heads[i] = NULL;
        ud->pool_counts[i] = 0;
    }
}

/* ---- hash helpers ---- */

static inline int64_t hash_slot(int64_t op_id, int64_t cap)
{
    /* Fibonacci hashing for good distribution */
    uint64_t h = (uint64_t)op_id * UINT64_C(11400714819323198485);
    return (int64_t)(h >> (64 - 20)) & (cap - 1);  /* cap is power of 2 */
}

static bool bufs_grow(uring_driver* ud)
{
    int64_t old_cap = ud->bufs_cap;
    buf_entry* old  = ud->bufs;

    int64_t new_cap = old_cap ? old_cap * 2 : 64;
    buf_entry* tbl  = (buf_entry*)calloc((size_t)new_cap, sizeof(buf_entry));
    if (!tbl) return false;

    /* rehash */
    for (int64_t i = 0; i < old_cap; i++) {
        if (old[i].op_id == 0) continue;
        int64_t slot = hash_slot(old[i].op_id, new_cap);
        while (tbl[slot].op_id != 0)
            slot = (slot + 1) & (new_cap - 1);
        tbl[slot] = old[i];
    }

    ud->bufs     = tbl;
    ud->bufs_cap = new_cap;
    free(old);
    return true;
}

static bool bufs_ensure(uring_driver* ud)
{
    if (ud->bufs_cap == 0 || ud->bufs_count * 10 >= ud->bufs_cap * 6)
        return bufs_grow(ud);
    return true;
}

static void bufs_insert_no_grow(uring_driver* ud, buf_entry entry)
{
    assert(ud->bufs_cap > 0 && ud->bufs_count < ud->bufs_cap);
    int64_t slot = hash_slot(entry.op_id, ud->bufs_cap);
    while (ud->bufs[slot].op_id != 0)
        slot = (slot + 1) & (ud->bufs_cap - 1);
    ud->bufs[slot] = entry;
    ud->bufs_count++;
}

/* Precondition: caller already ran bufs_ensure(ud), guaranteeing capacity for
 * one more entry without resizing. Must not fail after io_uring_prep_*. */
static void bufs_put(uring_driver* ud, int64_t op_id, char* buf,
                     int64_t len, int64_t pool_cap, int op_type, char* path)
{
    assert(ud->bufs_cap > 0 && ud->bufs_count * 10 < ud->bufs_cap * 6);
    bufs_insert_no_grow(ud, (buf_entry){
        .op_id = op_id, .buf = buf, .len = len, .pool_cap = pool_cap,
        .op_type = op_type, .path = path
    });
}

/* Find and remove entry. Returns the entry (with op_id=0 if not found). */
static buf_entry bufs_take(uring_driver* ud, int64_t op_id)
{
    buf_entry empty = {0};
    if (ud->bufs_cap == 0) return empty;

    int64_t slot = hash_slot(op_id, ud->bufs_cap);
    int64_t start = slot;

    for (;;) {
        if (ud->bufs[slot].op_id == op_id) {
            buf_entry e = ud->bufs[slot];
            ud->bufs[slot].op_id = 0;
            ud->bufs[slot].buf   = NULL;
            ud->bufs[slot].path  = NULL;
            ud->bufs_count--;

            /* re-probe subsequent entries to fix the chain */
            int64_t next = (slot + 1) & (ud->bufs_cap - 1);
            while (ud->bufs[next].op_id != 0) {
                buf_entry tmp = ud->bufs[next];
                ud->bufs[next].op_id = 0;
                ud->bufs[next].buf   = NULL;
                ud->bufs[next].path  = NULL;
                ud->bufs_count--;
                /* Re-probing must not resize the table being traversed.  The
                 * removal made one slot available, so insertion cannot fail. */
                bufs_insert_no_grow(ud, tmp);
                next = (next + 1) & (ud->bufs_cap - 1);
            }
            return e;
        }
        if (ud->bufs[slot].op_id == 0)
            return empty;
        slot = (slot + 1) & (ud->bufs_cap - 1);
        if (slot == start)
            return empty;
    }
}

/* ---- sendfile op helpers ---- */

static bool sf_push(uring_driver* ud, int64_t op_id, int64_t sock_fd,
                    int64_t file_fd, int64_t offset, int64_t len)
{
    if (ud->sf_count >= ud->sf_cap) {
        int64_t new_cap = ud->sf_cap ? ud->sf_cap * 2 : 16;
        sendfile_op* new_arr = (sendfile_op*)realloc(
            ud->sf_ops, (size_t)new_cap * sizeof(sendfile_op));
        if (!new_arr) return false;
        ud->sf_ops = new_arr;
        ud->sf_cap = new_cap;
    }
    ud->sf_ops[ud->sf_count++] = (sendfile_op){
        .op_id   = op_id,
        .sock_fd = sock_fd,
        .file_fd = file_fd,
        .offset  = offset,
        .len     = len
    };
    return true;
}

/* Find sendfile op by op_id, remove it, return a copy.  Returns op with op_id=0 if not found. */
static sendfile_op sf_take(uring_driver* ud, int64_t op_id)
{
    for (int64_t i = 0; i < ud->sf_count; i++) {
        if (ud->sf_ops[i].op_id == op_id) {
            sendfile_op found = ud->sf_ops[i];
            /* swap with last and shrink */
            ud->sf_ops[i] = ud->sf_ops[ud->sf_count - 1];
            ud->sf_count--;
            return found;
        }
    }
    return (sendfile_op){0};
}

/* ===================================================================
 * Helper: allocate next op_id
 * =================================================================== */

static inline int64_t next_id(spl_driver* d)
{
    return ++d->next_op_id;
}

/* Cast base pointer to uring_driver */
static inline uring_driver* UD(spl_driver* d)
{
    return (uring_driver*)d;
}

/* Get an SQE, returns NULL and sets errno if the ring is full */
static struct io_uring_sqe* get_sqe(uring_driver* ud)
{
    /* Keep batching explicit: callers own the submit/flush boundary. */
    return io_uring_get_sqe(&ud->ring);
}

/* ===================================================================
 * vtable implementations
 * =================================================================== */

/* ---- destroy ---- */

static void release_tracked_entry(uring_driver* ud, int64_t op_id)
{
    buf_entry entry = bufs_take(ud, op_id);
    if (entry.op_id == 0) return;
    if (entry.op_type == BUF_OP_CHILD_EXIT && entry.len >= 0)
        close((int)entry.len);
    pool_release(ud, entry.buf, entry.pool_cap);
    free(entry.path);
}

static bool uring_cancel_and_drain_tracked(uring_driver* ud)
{
    /* Publish every original SQE before queuing cancellation requests. */
    if (io_uring_submit(&ud->ring) < 0)
        return false;

    for (int64_t i = 0; i < ud->bufs_cap; i++) {
        int64_t op_id = ud->bufs[i].op_id;
        if (op_id == 0) continue;

        struct io_uring_sqe* sqe = io_uring_get_sqe(&ud->ring);
        if (!sqe) {
            if (io_uring_submit(&ud->ring) <= 0)
                return false;
            sqe = io_uring_get_sqe(&ud->ring);
            if (!sqe)
                return false;
        }
        io_uring_prep_cancel64(sqe, (uint64_t)op_id, 0);
        io_uring_sqe_set_data64(sqe, 0);
    }
    if (io_uring_submit(&ud->ring) < 0)
        return false;

    /* A cancel CQE (user_data=0) only acknowledges the cancellation request;
     * the original CQE retires the buffer lease. Drain until every tracked
     * original operation has produced that terminal CQE. */
    while (ud->bufs_count > 0) {
        struct io_uring_cqe* cqes[URING_CQE_BATCH];
        unsigned n = io_uring_peek_batch_cqe(&ud->ring, cqes, URING_CQE_BATCH);
        if (n == 0) {
            struct io_uring_cqe* cqe = NULL;
            int ret;
            do {
                ret = io_uring_wait_cqe(&ud->ring, &cqe);
            } while (ret == -EINTR);
            if (ret < 0 || !cqe)
                return false;
            n = io_uring_peek_batch_cqe(&ud->ring, cqes, URING_CQE_BATCH);
            if (n == 0) {
                cqes[0] = cqe;
                n = 1;
            }
        }
        for (unsigned i = 0; i < n; i++) {
            int64_t op_id = (int64_t)io_uring_cqe_get_data64(cqes[i]);
            if (op_id != 0)
                release_tracked_entry(ud, op_id);
        }
        io_uring_cq_advance(&ud->ring, n);
    }
    return true;
}

static void uring_destroy(spl_driver* d)
{
    uring_driver* ud = UD(d);

    bool drained = uring_cancel_and_drain_tracked(ud);
    io_uring_queue_exit(&ud->ring);

    /* If draining failed, intentionally leak the remaining payloads. Older
     * kernels may finish cancellation asynchronously after close, so freeing
     * them here would be a use-after-free. The table itself is never shared
     * with the kernel and remains safe to release. */
    if (ud->bufs) {
        if (drained) {
            for (int64_t i = 0; i < ud->bufs_cap; i++) {
                if (ud->bufs[i].op_id != 0) {
                    if (ud->bufs[i].op_type == BUF_OP_CHILD_EXIT && ud->bufs[i].len >= 0)
                        close((int)ud->bufs[i].len);
                    free(ud->bufs[i].buf);
                    free(ud->bufs[i].path);
                }
            }
        }
        free(ud->bufs);
    }

    pool_destroy(ud);
    free(ud->sf_ops);
    free(ud);
}

/* ---- submit_accept ---- */

static int64_t uring_submit_accept(spl_driver* d, int64_t listen_fd)
{
    uring_driver* ud = UD(d);
    if (listen_fd < 0)
        return -EINVAL;
    struct io_uring_sqe* sqe = get_sqe(ud);
    if (!sqe) return -EAGAIN;

    int64_t id = next_id(d);
    io_uring_prep_accept(sqe, (int)listen_fd, NULL, NULL,
                         SOCK_NONBLOCK | SOCK_CLOEXEC);
    io_uring_sqe_set_data64(sqe, (uint64_t)id);
    ud->pending_submits++;
    return id;
}

/* ---- submit_connect ---- */

static int64_t uring_submit_connect(spl_driver* d, int64_t fd,
                                    const char* addr, int64_t port)
{
    uring_driver* ud = UD(d);
    if (!addr) return -EINVAL;
    if (!bufs_ensure(ud)) return -ENOMEM;

    /* The sockaddr is retained until its CQE, so the SQE never borrows the
     * caller's address string. */
    int64_t pool_cap = 0;
    struct sockaddr_in* sa = (struct sockaddr_in*)pool_acquire(
        ud, (int64_t)sizeof(*sa), &pool_cap);
    if (!sa) return -ENOMEM;
    memset(sa, 0, sizeof(*sa));

    sa->sin_family = AF_INET;
    sa->sin_port   = htons((uint16_t)port);
    if (inet_pton(AF_INET, addr, &sa->sin_addr) != 1) {
        pool_release(ud, (char*)sa, pool_cap);
        return -EINVAL;
    }

    struct io_uring_sqe* sqe = get_sqe(ud);
    if (!sqe) {
        pool_release(ud, (char*)sa, pool_cap);
        return -EAGAIN;
    }

    int64_t id = next_id(d);
    io_uring_prep_connect(sqe, (int)fd, (struct sockaddr*)sa, sizeof(*sa));
    io_uring_sqe_set_data64(sqe, (uint64_t)id);

    /* Track the sockaddr so we can return it after completion (bufs_ensure
     * already succeeded above). */
    bufs_put(ud, id, (char*)sa, (int64_t)sizeof(*sa), pool_cap,
             BUF_OP_CONNECT, NULL);
    ud->pending_submits++;
    return id;
}

/* ---- buffered recv/send/read/write ---- */

/* Queue one recv/send/read/write SQE over the heap buffer `buf`, which the
 * caller acquired after bufs_ensure(). Takes ownership of `buf` on every
 * path: returned to pool on -EAGAIN (ring full, no id consumed), otherwise
 * tracked until its completion. `offset` is used for BUF_OP_READ/WRITE only. */
static int64_t uring_submit_buffered(spl_driver* d, int64_t fd, char* buf,
                                     int64_t len, int64_t pool_cap,
                                     int64_t offset, int op_type)
{
    uring_driver* ud = UD(d);
    struct io_uring_sqe* sqe = get_sqe(ud);
    if (!sqe) {
        pool_release(ud, buf, pool_cap);
        return -EAGAIN;
    }

    int64_t id = next_id(d);
    switch (op_type) {
    case BUF_OP_RECV:
        io_uring_prep_recv(sqe, (int)fd, buf, (unsigned)len, 0);
        break;
    case BUF_OP_SEND:
        io_uring_prep_send(sqe, (int)fd, buf, (unsigned)len, 0);
        break;
    case BUF_OP_READ:
        io_uring_prep_read(sqe, (int)fd, buf, (unsigned)len, (uint64_t)offset);
        break;
    default: /* BUF_OP_WRITE */
        io_uring_prep_write(sqe, (int)fd, buf, (unsigned)len, (uint64_t)offset);
        break;
    }
    io_uring_sqe_set_data64(sqe, (uint64_t)id);

    /* Callers already ran bufs_ensure(ud), so tracking cannot fail. */
    bufs_put(ud, id, buf, len, pool_cap, op_type, NULL);
    ud->pending_submits++;
    return id;
}

/* ---- submit_recv ---- */

static int64_t uring_submit_recv(spl_driver* d, int64_t fd, int64_t buf_size)
{
    uring_driver* ud = UD(d);

    if (buf_size <= 0 || (uint64_t)buf_size > UINT_MAX) return -EINVAL;
    if (!bufs_ensure(ud)) return -ENOMEM;

    int64_t pool_cap = 0;
    char* buf = pool_acquire(ud, buf_size, &pool_cap);
    if (!buf) return -ENOMEM;
    return uring_submit_buffered(d, fd, buf, buf_size, pool_cap, 0, BUF_OP_RECV);
}

/* ---- submit_send ---- */

static int64_t uring_submit_send(spl_driver* d, int64_t fd,
                                 const char* data, int64_t len)
{
    uring_driver* ud = UD(d);
    if (len < 0 || (uint64_t)len > UINT_MAX || (len > 0 && !data)) return -EINVAL;
    if (!bufs_ensure(ud)) return -ENOMEM;

    int64_t pool_cap = 0;
    char* copy = pool_acquire(ud, len, &pool_cap);
    if (!copy) return -ENOMEM;
    if (len > 0) memcpy(copy, data, (size_t)len);
    return uring_submit_buffered(d, fd, copy, len, pool_cap, 0, BUF_OP_SEND);
}

/* ---- submit_sendfile ---- */

static int64_t uring_submit_sendfile(spl_driver* d, int64_t sock_fd,
                                     int64_t file_fd, int64_t offset,
                                     int64_t len)
{
    uring_driver* ud = UD(d);
    if (sock_fd < 0 || file_fd < 0 || offset < 0 || len < 0)
        return -EINVAL;
    int64_t id = next_id(d);
    if (!sf_push(ud, id, sock_fd, file_fd, offset, len))
        return -ENOMEM;
    struct io_uring_sqe* sqe = get_sqe(ud);
    if (!sqe) {
        sf_take(ud, id);
        return -EAGAIN;
    }

    /*
     * io_uring gained native splice/sendfile support in Linux 5.6+,
     * but the API is complex (requires splice + pipe).  Instead we
     * submit a NOP here and execute sendfile(2) synchronously when
     * this NOP completes in poll().  For high-throughput cases this
     * is still effective because sendfile(2) uses zero-copy DMA on
     * supported filesystems.
     */
    io_uring_prep_nop(sqe);
    io_uring_sqe_set_data64(sqe, (uint64_t)id);

    ud->pending_submits++;
    return id;
}

/* ---- submit_read ---- */

static int64_t uring_submit_read(spl_driver* d, int64_t fd,
                                 int64_t buf_size, int64_t offset)
{
    uring_driver* ud = UD(d);

    if (buf_size <= 0 || (uint64_t)buf_size > UINT_MAX || offset < 0) return -EINVAL;
    if (!bufs_ensure(ud)) return -ENOMEM;

    int64_t pool_cap = 0;
    char* buf = pool_acquire(ud, buf_size, &pool_cap);
    if (!buf) return -ENOMEM;
    return uring_submit_buffered(d, fd, buf, buf_size, pool_cap, offset, BUF_OP_READ);
}

/* ---- submit_write ---- */

static int64_t uring_submit_write(spl_driver* d, int64_t fd,
                                  const char* data, int64_t len,
                                  int64_t offset)
{
    uring_driver* ud = UD(d);
    if (len <= 0 || (uint64_t)len > UINT_MAX || !data || offset < 0) return -EINVAL;
    if (!bufs_ensure(ud)) return -ENOMEM;

    int64_t pool_cap = 0;
    char* copy = pool_acquire(ud, len, &pool_cap);
    if (!copy) return -ENOMEM;
    memcpy(copy, data, (size_t)len);
    return uring_submit_buffered(d, fd, copy, len, pool_cap, offset, BUF_OP_WRITE);
}

/* ---- submit_open ---- */

static int64_t uring_submit_open(spl_driver* d, const char* path,
                                 int64_t flags, int64_t mode)
{
    uring_driver* ud = UD(d);
    if (!path || !bufs_ensure(ud)) return path ? -ENOMEM : -EINVAL;

    char* path_copy = strdup(path);
    if (!path_copy) return -ENOMEM;

    struct io_uring_sqe* sqe = get_sqe(ud);
    if (!sqe) {
        free(path_copy);
        return -EAGAIN;
    }

    int64_t id = next_id(d);
    io_uring_prep_openat(sqe, AT_FDCWD, path_copy, (int)flags, (mode_t)mode);
    io_uring_sqe_set_data64(sqe, (uint64_t)id);

    bufs_put(ud, id, NULL, 0, 0, BUF_OP_OPEN, path_copy);
    ud->pending_submits++;
    return id;
}

/* ---- submit_close ---- */

static int64_t uring_submit_close(spl_driver* d, int64_t fd)
{
    uring_driver* ud = UD(d);
    struct io_uring_sqe* sqe = get_sqe(ud);
    if (!sqe) return -EAGAIN;

    int64_t id = next_id(d);
    io_uring_prep_close(sqe, (int)fd);
    io_uring_sqe_set_data64(sqe, (uint64_t)id);

    ud->pending_submits++;
    return id;
}

/* ---- submit_fsync ---- */

static int64_t uring_submit_fsync(spl_driver* d, int64_t fd)
{
    uring_driver* ud = UD(d);
    struct io_uring_sqe* sqe = get_sqe(ud);
    if (!sqe) return -EAGAIN;

    int64_t id = next_id(d);
    io_uring_prep_fsync(sqe, (int)fd, 0);
    io_uring_sqe_set_data64(sqe, (uint64_t)id);

    ud->pending_submits++;
    return id;
}

/* ---- submit_timeout ---- */

static int64_t uring_submit_timeout(spl_driver* d, int64_t timeout_ms)
{
    uring_driver* ud = UD(d);
    if (timeout_ms < 0) return -EINVAL;
    if (!bufs_ensure(ud)) return -ENOMEM;

    int64_t pool_cap = 0;
    struct __kernel_timespec* ts =
        (struct __kernel_timespec*)pool_acquire(ud, (int64_t)sizeof(*ts), &pool_cap);
    if (!ts) return -ENOMEM;

    ts->tv_sec  = timeout_ms / 1000;
    ts->tv_nsec = (timeout_ms % 1000) * 1000000LL;

    struct io_uring_sqe* sqe = get_sqe(ud);
    if (!sqe) {
        pool_release(ud, (char*)ts, pool_cap);
        return -EAGAIN;
    }

    int64_t id = next_id(d);
    io_uring_prep_timeout(sqe, ts, 0, 0);
    io_uring_sqe_set_data64(sqe, (uint64_t)id);

    bufs_put(ud, id, (char*)ts, (int64_t)sizeof(*ts), pool_cap,
             BUF_OP_TIMEOUT, NULL);
    ud->pending_submits++;
    return id;
}

/* ---- child exit (pidfd + POLL_ADD) ---- */

#ifndef SYS_pidfd_open
#define SYS_pidfd_open 434
#endif

/* Vendored minimal liburing.h defines IORING_OP_POLL_ADD and poll32_events
 * but omits io_uring_prep_poll_add; keep a private helper so it compiles
 * cleanly against both vendored and system <liburing.h>. */
static inline void spl_uring_prep_poll_add(struct io_uring_sqe* sqe, int fd, unsigned poll_mask)
{
    io_uring_prep_rw(IORING_OP_POLL_ADD, sqe, fd, NULL, 0, 0);
#if defined(__BYTE_ORDER__) && defined(__ORDER_BIG_ENDIAN__) && (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
    sqe->poll32_events = ((uint32_t)(poll_mask & 0x0000ffffU) << 16)
                       | ((uint32_t)(poll_mask & 0xffff0000U) >> 16);
#else
    sqe->poll32_events = (uint32_t)poll_mask;
#endif
}

static int64_t uring_submit_child_exit(spl_driver* d, int64_t pid)
{
    uring_driver* ud = UD(d);
    if (pid <= 0 || pid > INT_MAX) return -EINVAL;
    if (!bufs_ensure(ud)) return -ENOMEM;
    int pidfd = (int)syscall(SYS_pidfd_open, (pid_t)pid, 0);
    if (pidfd < 0) {
        int err = errno;
        return (err == ENOSYS) ? -ENOTSUP : -err;
    }
    struct io_uring_sqe* sqe = get_sqe(ud);
    if (!sqe) {
        close(pidfd);
        return -EAGAIN;
    }
    int64_t id = next_id(d);
    spl_uring_prep_poll_add(sqe, pidfd, POLLIN);
    io_uring_sqe_set_data64(sqe, (uint64_t)id);
    /* buf=NULL (nothing pooled), len=pidfd, pool_cap=pid: pool_release
     * ignores a NULL buf, so the pid rides in that slot without a new field. */
    bufs_put(ud, id, NULL, (int64_t)pidfd, pid, BUF_OP_CHILD_EXIT, NULL);
    ud->pending_submits++;
    return id;
}

/* ---- flush ---- */

static int64_t uring_flush(spl_driver* d)
{
    uring_driver* ud = UD(d);
    int ret = io_uring_submit(&ud->ring);
    if (ret < 0)
        return (int64_t)ret;
    /* liburing reports the number actually submitted. Keep any remainder in
     * the explicit batch accounting if the kernel accepts only part of it. */
    int64_t submitted = (int64_t)ret;
    if (submitted >= ud->pending_submits)
        ud->pending_submits = 0;
    else
        ud->pending_submits -= submitted;
    return submitted;
}

/* ---- poll ---- */

static int uring_wait_for_cqe_timeout(uring_driver* ud, int64_t timeout_ms)
{
    if (timeout_ms < 0) {
        struct io_uring_cqe* cqe = NULL;
        return io_uring_wait_cqe(&ud->ring, &cqe);
    }

    if (timeout_ms == 0) {
        if ((ud->ring.flags & IORING_SETUP_DEFER_TASKRUN) ||
            (ud->ring.sq.kflags &&
             (io_uring_smp_load_acquire(ud->ring.sq.kflags) & IORING_SQ_TASKRUN))) {
#ifdef __NR_io_uring_enter
            int rc = (int)syscall(__NR_io_uring_enter, ud->ring.enter_ring_fd,
                                  0, 0, IORING_ENTER_GETEVENTS, NULL,
                                  (size_t)(_NSIG / 8));
            if (rc < 0)
                return -errno;
#endif
        }
        return -EAGAIN;
    }

    struct __kernel_timespec ts;
    ts.tv_sec  = timeout_ms / 1000;
    ts.tv_nsec = (timeout_ms % 1000) * 1000000LL;

#ifdef __NR_io_uring_enter
    if ((ud->ring.flags & IORING_SETUP_DEFER_TASKRUN) ||
        (ud->ring.features & IORING_FEAT_EXT_ARG)) {
        struct spl_io_uring_getevents_arg arg = {
            .sigmask    = 0,
            .sigmask_sz = (uint32_t)(_NSIG / 8),
            .pad        = 0,
            .ts         = (uint64_t)(uintptr_t)&ts
        };
        int rc = (int)syscall(__NR_io_uring_enter, ud->ring.enter_ring_fd,
                              0, 1, IORING_ENTER_GETEVENTS | IORING_ENTER_EXT_ARG,
                              &arg, sizeof(arg));
        if (rc < 0)
            return -errno;
        return 0;
    }
#endif

    struct io_uring_cqe* cqe = NULL;
    return io_uring_wait_cqe_timeout(&ud->ring, &cqe, &ts);
}

static int64_t uring_monotonic_ms(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0)
        return 0;
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000LL);
}

static int64_t uring_poll(spl_driver* d, spl_completion* out, int64_t max,
                          int64_t timeout_ms)
{
    uring_driver* ud = UD(d);
    if (max <= 0) return 0;

    struct io_uring_cqe* cqes[URING_CQE_BATCH];
    int64_t count = 0;
    bool has_deadline = timeout_ms > 0;
    int64_t deadline_ms = has_deadline ? (uring_monotonic_ms() + timeout_ms) : 0;
    bool waited_zero = false;

    for (;;) {
        int64_t rem_slots = max - count;
        unsigned want = (rem_slots < URING_CQE_BATCH) ? (unsigned)rem_slots : URING_CQE_BATCH;
        unsigned avail = io_uring_peek_batch_cqe(&ud->ring, cqes, want);
        if (avail == 0) {
            if (count > 0)
                break;
            int64_t wait_ms = timeout_ms;
            if (timeout_ms == 0) {
                if (waited_zero)
                    break;
                waited_zero = true;
            } else if (has_deadline) {
                wait_ms = deadline_ms - uring_monotonic_ms();
                if (wait_ms <= 0)
                    break;
            }
            int ret = uring_wait_for_cqe_timeout(ud, wait_ms);
            if (ret < 0 && ret != -ETIME && ret != -EAGAIN)
                return (int64_t)ret;
            avail = io_uring_peek_batch_cqe(&ud->ring, cqes, want);
            if (avail == 0)
                break;
        }

        unsigned consumed = 0;
        for (unsigned i = 0; i < avail && count < max; i++) {
            struct io_uring_cqe* cqe = cqes[i];
            int64_t op_id  = (int64_t)io_uring_cqe_get_data64(cqe);
            int64_t result = (int64_t)cqe->res;
            int64_t flags  = (int64_t)cqe->flags;
            consumed++;

            /* Cancellation CQEs carry user_data=0.  They are control-plane
             * completions and must never become a phantom operation result. */
            if (op_id == 0)
                continue;

            /* Check if this is a sendfile NOP */
            sendfile_op sf = sf_take(ud, op_id);
            if (sf.op_id != 0) {
                /* Execute the actual sendfile(2) syscall now */
                off_t sf_offset = (off_t)sf.offset;
                ssize_t sent = sendfile((int)sf.sock_fd, (int)sf.file_fd,
                                        &sf_offset, (size_t)sf.len);
                result = (sent >= 0) ? (int64_t)sent : (int64_t)(-errno);
                flags  = 0;
            }

            buf_entry be = bufs_take(ud, op_id);

            out[count].id       = op_id;
            out[count].result   = result;
            out[count].flags    = flags;
            out[count].data     = NULL;
            out[count].data_len = 0;

            if (be.op_id != 0) {
                if (be.op_type == BUF_OP_CHILD_EXIT) {
                    /* POLL_ADD result is the ready mask; the exit status is
                     * peeked from the pid. A cancelled poll keeps -ECANCELED. */
                    int pidfd = (int)be.len;
                    if (result >= 0)
                        out[count].result = spl_posix_child_exit_peek((int64_t)be.pool_cap);
                    if (pidfd >= 0) close(pidfd);
                } else if ((be.op_type == BUF_OP_RECV || be.op_type == BUF_OP_READ) && result > 0) {
                    out[count].data     = be.buf;
                    out[count].data_len = result;
                } else {
                    pool_release(ud, be.buf, be.pool_cap);
                }
                free(be.path);
            }
            count++;
        }

        io_uring_cq_advance(&ud->ring, consumed);
        if (count >= max)
            break;
    }

    return count;
}

/* ---- cancel ---- */

static bool uring_cancel(spl_driver* d, int64_t op_id)
{
    uring_driver* ud = UD(d);
    struct io_uring_sqe* sqe = get_sqe(ud);
    if (!sqe) return false;

    io_uring_prep_cancel64(sqe, (uint64_t)op_id, 0);
    io_uring_sqe_set_data64(sqe, 0);  /* cancel completions use id=0 */
    /* Keep cancellation in the same submit/flush batch as every other
     * operation.  Submitting here made flush() report a stale count and
     * allowed a caller to observe a cancellation before its requested batch
     * was published. */
    ud->pending_submits++;
    return true;
}

/* ---- query functions ---- */

static const char* uring_backend_name(spl_driver* d)
{
    (void)d;
    return "io_uring";
}

static spl_backend_type uring_backend_type_fn(spl_driver* d)
{
    (void)d;
    return SPL_BACKEND_IO_URING;
}

static bool uring_supports_sendfile(spl_driver* d)
{
    (void)d;
    /* The compatibility path performs sendfile(2) from poll(), which is a
     * blocking syscall.  Do not advertise it as an asynchronous capability. */
    return false;
}

static bool uring_supports_zero_copy(spl_driver* d)
{
    (void)d;
    /*
     * io_uring supports IORING_OP_SEND_ZC on Linux 6.0+.
     * We don't use it yet, so report false.
     */
    return false;
}

/* ===================================================================
 * vtable
 * =================================================================== */

static const spl_driver_vtable uring_vtable = {
    .destroy           = uring_destroy,
    .submit_accept     = uring_submit_accept,
    .submit_connect    = uring_submit_connect,
    .submit_recv       = uring_submit_recv,
    .submit_send       = uring_submit_send,
    .submit_sendfile   = uring_submit_sendfile,
    .submit_read       = uring_submit_read,
    .submit_write      = uring_submit_write,
    .submit_open       = uring_submit_open,
    .submit_close      = uring_submit_close,
    .submit_fsync      = uring_submit_fsync,
    .submit_timeout    = uring_submit_timeout,
    .flush             = uring_flush,
    .poll              = uring_poll,
    .cancel            = uring_cancel,
    .backend_name      = uring_backend_name,
    .backend_type_fn   = uring_backend_type_fn,
    .supports_sendfile = uring_supports_sendfile,
    .supports_zero_copy = uring_supports_zero_copy,
    .submit_child_exit = uring_submit_child_exit
};

/* ===================================================================
 * Constructor
 * =================================================================== */

spl_driver* spl_driver_create_uring(int64_t queue_depth)
{
    if (queue_depth <= 0)
        queue_depth = 256;

    /* Clamp to a reasonable range */
    if (queue_depth < 16)
        queue_depth = 16;
    if (queue_depth > 32768)
        queue_depth = 32768;

    /* Round up to next power of 2 (io_uring requires this) */
    int64_t p = 1;
    while (p < queue_depth)
        p <<= 1;
    queue_depth = p;

    uring_driver* ud = (uring_driver*)calloc(1, sizeof(uring_driver));
    if (!ud) return NULL;

    /*
     * Prefer single-issuer + cooperative/deferred taskrun on modern Linux
     * kernels (6.1+), falling back cleanly to COOP_TASKRUN and then 0 on
     * older kernels or restricted seccomp profiles.
     */
    int ret = io_uring_queue_init(
        (unsigned)queue_depth, &ud->ring,
        IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_COOP_TASKRUN | IORING_SETUP_DEFER_TASKRUN);
    if (ret < 0) {
        ret = io_uring_queue_init(
            (unsigned)queue_depth, &ud->ring,
            IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_COOP_TASKRUN);
    }
    if (ret < 0) {
        ret = io_uring_queue_init((unsigned)queue_depth, &ud->ring, 0);
    }
    if (ret < 0) {
        free(ud);
        return NULL;  /* runtime detection: io_uring not available */
    }

    ud->base.vtable     = &uring_vtable;
    ud->base.next_op_id = 0;
    ud->bufs            = NULL;
    ud->bufs_cap        = 0;
    ud->bufs_count      = 0;
    ud->pending_submits = 0;
    ud->sf_ops          = NULL;
    ud->sf_count        = 0;
    ud->sf_cap          = 0;

    /* Pre-allocate the buffer hash table. A live driver must never have a
     * zero-capacity table because completion tracking owns submitted buffers. */
    if (!bufs_grow(ud)) {
        io_uring_queue_exit(&ud->ring);
        free(ud);
        return NULL;
    }

    return &ud->base;
}

#else /* !SPL_HAS_IO_URING */

/*
 * Stub: io_uring headers not available at compile time.
 * Returns NULL so the dispatch layer falls through to epoll.
 */
#include <stddef.h>
#include "async_driver.h"

spl_driver* spl_driver_create_uring(int64_t q)
{
    (void)q;
    return NULL;
}

#endif /* SPL_HAS_IO_URING */

#endif /* __linux__ */
