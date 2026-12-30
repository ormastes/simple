/*
 * Linux epoll backend for spl_driver
 *
 * Emulates a completion-based (proactor) API on top of epoll's readiness model.
 * Network operations are dispatched directly via epoll_wait + syscall on ready.
 * File I/O operations (open, read, write, close, fsync) are offloaded to a
 * bounded/growable threadpool with eventfd wakeup into epoll_wait.
 * Timeouts use timerfd for seamless integration with the epoll event loop.
 *
 * See async_driver.h for the interface contract.
 */

#if defined(__linux__)

/* Required for pread/pwrite, strdup, accept4, SOCK_NONBLOCK, etc. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include "../runtime_oom_private.h"
#include "async_driver.h"

#include <sys/epoll.h>
#include <sys/eventfd.h>
#include <sys/timerfd.h>
#include <sys/sendfile.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <time.h>
#include <sched.h>

/* Forward declarations for SplArray. spl_array_new (not the runtime.c-only
 * spl_array_new_i64 alias) so the core-C bundle, which excludes runtime.c,
 * defines everything this file references. */
typedef struct SplArray SplArray;
SplArray* spl_array_new(void);
void      spl_array_push_i64(SplArray* a, int64_t n);

/* ===== Internal Constants ===== */

#define EPOLL_MAX_EVENTS  256
#define HASH_LOAD_LIMIT   70   /* percent — rehash above this */
#define FD_TABLE_MAX_CAP  (1024 * 1024)

/* epoll_event.data.u64 tag bits (low 2 bits) */
#define EP_TAG_MASK       3ULL
#define EP_TAG_NET_FD     0ULL
#define EP_TAG_TIMER_ID   1ULL
#define EP_TAG_WAKE_EFD   2ULL
#define EP_TAG_PIDFD_ID   3ULL   /* OP_CHILD_EXIT: payload is the op id */

/* ===== Op Types ===== */

enum {
    OP_ACCEPT   = 1,
    OP_CONNECT  = 2,
    OP_RECV     = 3,
    OP_SEND     = 4,
    OP_SENDFILE = 5,
    OP_READ     = 6,
    OP_WRITE    = 7,
    OP_OPEN     = 8,
    OP_CLOSE    = 9,
    OP_FSYNC    = 10,
    OP_TIMEOUT  = 11,
    OP_CHILD_EXIT = 12
};

/* ===== Pending Operation ===== */

typedef struct pending_op {
    int64_t  op_id;       /* 0 = empty slot, -1 = tombstone */
    int      op_type;
    int      fd;
    char*    buf;         /* heap-allocated for recv/send net ops */
    int64_t  buf_len;
    int64_t  offset;
    char*    addr;        /* strdup'd for connect */
    int64_t  port;
    int      file_fd;     /* source fd for sendfile */
    int      timerfd;     /* fd from timerfd_create, -1 if unused */
    int      pidfd;       /* OP_CHILD_EXIT: pidfd_open fd, -1 if unused */
    int64_t  child_pid;   /* OP_CHILD_EXIT: pid for the WNOWAIT status peek */
    int64_t  next_fd_op_id; /* intrusive FIFO link for same-fd queued ops */
} pending_op;

/* Value-copied work item for the file I/O threadpool (immune to ops rehash). */
typedef struct file_work_item {
    int64_t  op_id;
    int      op_type;
    int      fd;
    char*    buf;         /* owned by worker until completion */
    int64_t  buf_len;
    int64_t  offset;
    char*    path;        /* owned by worker for OP_OPEN */
    int64_t  flags;
    int64_t  mode;
} file_work_item;

/* O(1) per-fd state: avoids O(ops_cap) scans and preserves EPOLLIN|EPOLLOUT. */
typedef struct fd_slot {
    int64_t  read_head_id;   /* FIFO head of OP_ACCEPT / OP_RECV */
    int64_t  read_tail_id;   /* FIFO tail */
    int64_t  write_head_id;  /* FIFO head of OP_CONNECT / OP_SEND / OP_SENDFILE */
    int64_t  write_tail_id;  /* FIFO tail */
    uint32_t events;         /* currently armed epoll interest */
} fd_slot;

/* ===== Driver Structure ===== */

typedef struct {
    spl_driver      base;
    int             epoll_fd;
    int             wake_efd;

    /* Open-addressing hash table of pending ops (keyed by op_id) */
    pending_op*     ops;
    int64_t         ops_cap;
    int64_t         ops_count;

    /* O(1) fd -> active read/write op_id & epoll mask */
    fd_slot*        fd_table;
    int             fd_cap;

    /* Threadpool for file I/O */
    pthread_t*      pool_threads;
    int             pool_size;

    /* Work queue: value items pushed here for pool threads */
    file_work_item* work_queue;
    int64_t         work_head;
    int64_t         work_tail;
    int64_t         work_cap;
    pthread_mutex_t work_mutex;
    pthread_cond_t  work_cond;

    /* Done queue: completed file-I/O results */
    spl_completion* done_queue;
    int64_t         done_head;
    int64_t         done_tail;
    int64_t         done_cap;
    pthread_mutex_t done_mutex;

    volatile int    shutdown;
} epoll_driver;

/* ===== Hash Table Helpers ===== */

static inline int64_t hash_id(int64_t id, int64_t cap) {
    /* Fibonacci hashing */
    uint64_t h = (uint64_t)id * 11400714819323198485ULL;
    return (int64_t)(h >> (64 - 20)) & (cap - 1);  /* cap is power-of-2 */
}

static pending_op* map_find(epoll_driver* ed, int64_t op_id) {
    if (op_id <= 0) return NULL;
    int64_t idx = hash_id(op_id, ed->ops_cap);
    for (int64_t i = 0; i < ed->ops_cap; i++) {
        pending_op* slot = &ed->ops[(idx + i) & (ed->ops_cap - 1)];
        if (slot->op_id == 0) return NULL;         /* empty — not found */
        if (slot->op_id == op_id) return slot;      /* found */
        /* tombstone (-1) or collision — keep probing */
    }
    return NULL;
}

static bool map_rehash(epoll_driver* ed);

static pending_op* map_insert(epoll_driver* ed, int64_t op_id) {
    if (ed->ops_count * 100 / ed->ops_cap >= HASH_LOAD_LIMIT) {
        if (!map_rehash(ed) && ed->ops_count >= ed->ops_cap - 1)
            return NULL;
    }
    int64_t idx = hash_id(op_id, ed->ops_cap);
    for (int64_t i = 0; i < ed->ops_cap; i++) {
        pending_op* slot = &ed->ops[(idx + i) & (ed->ops_cap - 1)];
        if (slot->op_id <= 0) {  /* empty (0) or tombstone (-1) */
            memset(slot, 0, sizeof(*slot));
            slot->op_id   = op_id;
            slot->timerfd = -1;
            slot->pidfd   = -1;
            ed->ops_count++;
            return slot;
        }
    }
    return NULL;
}

static void map_remove(epoll_driver* ed, pending_op* op) {
    if (op->addr)  { free(op->addr);  op->addr = NULL; }
    if (op->buf)   { free(op->buf);   op->buf  = NULL; }
    op->op_id = -1;  /* tombstone */
    ed->ops_count--;
}

static bool map_rehash(epoll_driver* ed) {
    int64_t old_cap = ed->ops_cap;
    pending_op* old_ops = ed->ops;

    int64_t new_cap = old_cap * 2;
    pending_op* new_ops = (pending_op*)calloc((size_t)new_cap, sizeof(pending_op));
    if (!new_ops) return false;  /* out of memory — keep old table */

    ed->ops       = new_ops;
    ed->ops_cap   = new_cap;
    ed->ops_count = 0;

    for (int64_t i = 0; i < old_cap; i++) {
        if (old_ops[i].op_id > 0) {
            pending_op* dst = map_insert(ed, old_ops[i].op_id);
            if (dst) {
                int64_t saved_id = dst->op_id;
                *dst = old_ops[i];
                dst->op_id = saved_id;
            }
        }
    }
    free(old_ops);
    return true;
}

/* ===== O(1) fd Table + Combined EPOLLIN|EPOLLOUT Management ===== */

static fd_slot* fd_slot_ensure(epoll_driver* ed, int fd) {
    if (fd < 0 || fd >= FD_TABLE_MAX_CAP)
        return NULL;
    if (fd >= ed->fd_cap) {
        int new_cap = ed->fd_cap ? ed->fd_cap : 256;
        while (new_cap <= fd) {
            if (new_cap >= FD_TABLE_MAX_CAP / 2) {
                new_cap = FD_TABLE_MAX_CAP;
                break;
            }
            new_cap *= 2;
        }
        fd_slot* grown = (fd_slot*)realloc(
            ed->fd_table, (size_t)new_cap * sizeof(fd_slot));
        if (!grown) return NULL;
        memset(grown + ed->fd_cap, 0,
               (size_t)(new_cap - ed->fd_cap) * sizeof(fd_slot));
        ed->fd_table = grown;
        ed->fd_cap = new_cap;
    }
    return &ed->fd_table[fd];
}

static fd_slot* fd_slot_get(epoll_driver* ed, int fd) {
    if (fd < 0 || fd >= ed->fd_cap)
        return NULL;
    return &ed->fd_table[fd];
}

static void fd_queue_push(epoll_driver* ed, fd_slot* fs, bool is_write, int64_t op_id) {
    int64_t* head = is_write ? &fs->write_head_id : &fs->read_head_id;
    int64_t* tail = is_write ? &fs->write_tail_id : &fs->read_tail_id;
    if (*tail > 0) {
        pending_op* prev = map_find(ed, *tail);
        if (prev) prev->next_fd_op_id = op_id;
    } else {
        *head = op_id;
    }
    *tail = op_id;
}

static void fd_queue_pop_head(epoll_driver* ed, fd_slot* fs, bool is_write, pending_op* head_op) {
    int64_t* head = is_write ? &fs->write_head_id : &fs->read_head_id;
    int64_t* tail = is_write ? &fs->write_tail_id : &fs->read_tail_id;
    int64_t next_id_val = head_op ? head_op->next_fd_op_id : 0;
    (void)ed;
    *head = next_id_val;
    if (next_id_val == 0) *tail = 0;
}

static void fd_queue_remove_id(epoll_driver* ed, fd_slot* fs, bool is_write, int64_t op_id) {
    int64_t* head = is_write ? &fs->write_head_id : &fs->read_head_id;
    int64_t* tail = is_write ? &fs->write_tail_id : &fs->read_tail_id;
    int64_t prev_id = 0;
    int64_t cur_id = *head;
    while (cur_id > 0) {
        pending_op* cur = map_find(ed, cur_id);
        if (!cur) break;
        if (cur_id == op_id) {
            if (prev_id > 0) {
                pending_op* prev = map_find(ed, prev_id);
                if (prev) prev->next_fd_op_id = cur->next_fd_op_id;
            } else {
                *head = cur->next_fd_op_id;
            }
            if (*tail == op_id) {
                *tail = prev_id;
            }
            cur->next_fd_op_id = 0;
            return;
        }
        prev_id = cur_id;
        cur_id = cur->next_fd_op_id;
    }
}

static int ep_update_fd_interest(epoll_driver* ed, int fd, fd_slot* fs) {
    uint32_t want = 0;
    if (fs->read_head_id > 0)  want |= EPOLLIN;
    if (fs->write_head_id > 0) want |= EPOLLOUT;

    if (want == fs->events)
        return 0;

    if (want == 0) {
        if (fs->events != 0) {
            int rc = epoll_ctl(ed->epoll_fd, EPOLL_CTL_DEL, fd, NULL);
            if (rc < 0 && errno != ENOENT && errno != EBADF)
                return -errno;
            fs->events = 0;
        }
        return 0;
    }

    struct epoll_event ev;
    ev.events   = want;
    ev.data.u64 = ((uint64_t)(uint32_t)fd << 2) | EP_TAG_NET_FD;

    if (fs->events == 0) {
        if (epoll_ctl(ed->epoll_fd, EPOLL_CTL_ADD, fd, &ev) < 0) {
            if (errno == EEXIST) {
                if (epoll_ctl(ed->epoll_fd, EPOLL_CTL_MOD, fd, &ev) < 0)
                    return -errno;
            } else {
                return -errno;
            }
        }
    } else {
        if (epoll_ctl(ed->epoll_fd, EPOLL_CTL_MOD, fd, &ev) < 0) {
            if (errno == ENOENT) {
                if (epoll_ctl(ed->epoll_fd, EPOLL_CTL_ADD, fd, &ev) < 0)
                    return -errno;
            } else {
                return -errno;
            }
        }
    }
    fs->events = want;
    return 0;
}

/* ===== Threadpool Worker & Bounded/Growable Queues ===== */

static bool done_queue_push_locked(epoll_driver* ed, spl_completion c) {
    int64_t used = ed->done_tail - ed->done_head;
    if (used >= ed->done_cap) {
        int64_t new_cap = ed->done_cap * 2;
        /* A dropped completion would leave its waiter waiting for ever. */
        spl_completion* next = (spl_completion*)rt_oom_malloc(
            "completion queue", (size_t)new_cap * sizeof(spl_completion));
        int64_t mask = ed->done_cap - 1;
        for (int64_t i = 0; i < used; i++) {
            next[i] = ed->done_queue[(ed->done_head + i) & mask];
        }
        free(ed->done_queue);
        ed->done_queue = next;
        ed->done_cap   = new_cap;
        ed->done_head  = 0;
        ed->done_tail  = used;
    }
    ed->done_queue[ed->done_tail & (ed->done_cap - 1)] = c;
    ed->done_tail++;
    return true;
}

static void signal_wake_efd(epoll_driver* ed) {
    if (ed->wake_efd < 0)
        return;
    uint64_t one = 1;
    ssize_t wr;
    do {
        wr = write(ed->wake_efd, &one, sizeof(one));
    } while (wr < 0 && errno == EINTR);
    (void)wr;
}

static void* pool_worker(void* arg) {
    epoll_driver* ed = (epoll_driver*)arg;

    while (1) {
        pthread_mutex_lock(&ed->work_mutex);
        while (ed->work_head == ed->work_tail && !ed->shutdown) {
            pthread_cond_wait(&ed->work_cond, &ed->work_mutex);
        }
        if (ed->shutdown && ed->work_head == ed->work_tail) {
            pthread_mutex_unlock(&ed->work_mutex);
            break;
        }
        file_work_item item = ed->work_queue[ed->work_head & (ed->work_cap - 1)];
        ed->work_head++;
        pthread_mutex_unlock(&ed->work_mutex);

        /* Execute the file I/O syscall */
        spl_completion c;
        c.id       = item.op_id;
        c.flags    = 0;
        c.data     = NULL;
        c.data_len = 0;

        switch (item.op_type) {
        case OP_OPEN: {
            int fd = open(item.path, (int)item.flags, (mode_t)item.mode);
            c.result = (fd >= 0) ? fd : -errno;
            free(item.path);
            item.path = NULL;
            break;
        }
        case OP_READ: {
            ssize_t n = pread(item.fd, item.buf, (size_t)item.buf_len,
                              (off_t)item.offset);
            c.result = (n >= 0) ? n : -errno;
            if (n > 0) {
                c.data     = item.buf;
                c.data_len = n;
                item.buf   = NULL;
            } else {
                free(item.buf);
                item.buf = NULL;
            }
            break;
        }
        case OP_WRITE: {
            ssize_t n = pwrite(item.fd, item.buf, (size_t)item.buf_len,
                               (off_t)item.offset);
            c.result = (n >= 0) ? n : -errno;
            free(item.buf);
            item.buf = NULL;
            break;
        }
        case OP_CLOSE: {
            int rc = close(item.fd);
            c.result = (rc == 0) ? 0 : -errno;
            break;
        }
        case OP_FSYNC: {
            int rc = fsync(item.fd);
            c.result = (rc == 0) ? 0 : -errno;
            break;
        }
        default:
            c.result = -ENOTSUP;
            free(item.buf);
            free(item.path);
            break;
        }

        /* Push completion onto done queue and wake epoll_wait if needed */
        pthread_mutex_lock(&ed->done_mutex);
        bool pushed = done_queue_push_locked(ed, c);
        bool should_wake = pushed && ((ed->done_tail - ed->done_head) == 1);
        pthread_mutex_unlock(&ed->done_mutex);

        if (!pushed) {
            free(c.data);
            c.data = NULL;
            c.data_len = 0;
        } else if (should_wake) {
            signal_wake_efd(ed);
        }
    }
    return NULL;
}

static bool pool_submit(epoll_driver* ed, file_work_item item) {
    pthread_mutex_lock(&ed->work_mutex);
    int64_t used = ed->work_tail - ed->work_head;
    if (used >= ed->work_cap) {
        int64_t new_cap = ed->work_cap * 2;
        file_work_item* next = (file_work_item*)malloc(
            (size_t)new_cap * sizeof(file_work_item));
        if (!next) {
            pthread_mutex_unlock(&ed->work_mutex);
            return false;
        }
        int64_t mask = ed->work_cap - 1;
        for (int64_t i = 0; i < used; i++) {
            next[i] = ed->work_queue[(ed->work_head + i) & mask];
        }
        free(ed->work_queue);
        ed->work_queue = next;
        ed->work_cap   = new_cap;
        ed->work_head  = 0;
        ed->work_tail  = used;
    }
    ed->work_queue[ed->work_tail & (ed->work_cap - 1)] = item;
    ed->work_tail++;
    pthread_cond_signal(&ed->work_cond);
    pthread_mutex_unlock(&ed->work_mutex);
    return true;
}

/* ===== Helper: next op_id ===== */

static int64_t next_id(epoll_driver* ed) {
    return ++ed->base.next_op_id;
}

/* ===== Helper: set fd non-blocking ===== */

static int set_nonblocking(int fd) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags < 0) return -errno;
    if ((flags & O_NONBLOCK) == 0) {
        if (fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0) return -errno;
    }
    return 0;
}

/* ===== vtable Implementations ===== */

static void ep_destroy(spl_driver* d) {
    epoll_driver* ed = (epoll_driver*)d;

    /* Signal threadpool shutdown */
    pthread_mutex_lock(&ed->work_mutex);
    ed->shutdown = 1;
    pthread_cond_broadcast(&ed->work_cond);
    pthread_mutex_unlock(&ed->work_mutex);

    for (int i = 0; i < ed->pool_size; i++) {
        pthread_join(ed->pool_threads[i], NULL);
    }
    free(ed->pool_threads);

    /* Free any uncompleted file items remaining in queues */
    while (ed->work_head != ed->work_tail) {
        file_work_item* it = &ed->work_queue[ed->work_head & (ed->work_cap - 1)];
        free(it->buf);
        free(it->path);
        ed->work_head++;
    }
    while (ed->done_head != ed->done_tail) {
        spl_completion* c = &ed->done_queue[ed->done_head & (ed->done_cap - 1)];
        free(c->data);
        c->data = NULL;
        c->data_len = 0;
        ed->done_head++;
    }

    /* Clean up pending ops */
    for (int64_t i = 0; i < ed->ops_cap; i++) {
        pending_op* op = &ed->ops[i];
        if (op->op_id > 0) {
            if (op->timerfd >= 0) close(op->timerfd);
            if (op->pidfd >= 0) close(op->pidfd);
            free(op->addr);
            free(op->buf);
        }
    }
    free(ed->ops);
    free(ed->fd_table);

    /* Destroy synchronization */
    pthread_mutex_destroy(&ed->work_mutex);
    pthread_cond_destroy(&ed->work_cond);
    pthread_mutex_destroy(&ed->done_mutex);

    free(ed->work_queue);
    free(ed->done_queue);

    if (ed->wake_efd >= 0) close(ed->wake_efd);
    close(ed->epoll_fd);
    free(ed);
}

/* --- Network submit --- */

static int64_t ep_submit_accept(spl_driver* d, int64_t listen_fd) {
    epoll_driver* ed = (epoll_driver*)d;
    if (listen_fd < 0 || listen_fd > INT_MAX) return -EINVAL;
    int fd = (int)listen_fd;

    fd_slot* fs = fd_slot_ensure(ed, fd);
    if (!fs) return -ENOMEM;

    int64_t id = next_id(ed);
    pending_op* op = map_insert(ed, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_ACCEPT;
    op->fd      = fd;

    fd_queue_push(ed, fs, false, id);
    int rc = ep_update_fd_interest(ed, fd, fs);
    if (rc < 0) {
        fd_queue_remove_id(ed, fs, false, id);
        map_remove(ed, op);
        return rc;
    }

    return id;
}

static int64_t ep_submit_connect(spl_driver* d, int64_t fd,
                                  const char* addr, int64_t port) {
    epoll_driver* ed = (epoll_driver*)d;
    if (fd < 0 || fd > INT_MAX || !addr) return -EINVAL;
    int sfd = (int)fd;

    int nb_rc = set_nonblocking(sfd);
    if (nb_rc < 0) return nb_rc;

    struct sockaddr_in sa;
    memset(&sa, 0, sizeof(sa));
    sa.sin_family = AF_INET;
    sa.sin_port   = htons((uint16_t)port);
    if (inet_pton(AF_INET, addr, &sa.sin_addr) != 1)
        return -EINVAL;

    int rc = connect(sfd, (struct sockaddr*)&sa, sizeof(sa));
    if (rc < 0 && errno != EINPROGRESS) {
        return -errno;
    }

    fd_slot* fs = fd_slot_ensure(ed, sfd);
    if (!fs) return -ENOMEM;

    int64_t id = next_id(ed);
    pending_op* op = map_insert(ed, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_CONNECT;
    op->fd      = sfd;
    op->addr    = strdup(addr);
    op->port    = port;
    if (!op->addr) { map_remove(ed, op); return -ENOMEM; }

    fd_queue_push(ed, fs, true, id);
    int ep_rc = ep_update_fd_interest(ed, sfd, fs);
    if (ep_rc < 0) {
        fd_queue_remove_id(ed, fs, true, id);
        map_remove(ed, op);
        return ep_rc;
    }

    return id;
}

static int64_t ep_submit_recv(spl_driver* d, int64_t fd, int64_t buf_size) {
    epoll_driver* ed = (epoll_driver*)d;
    if (fd < 0 || fd > INT_MAX || buf_size <= 0) return -EINVAL;
    int rfd = (int)fd;

    fd_slot* fs = fd_slot_ensure(ed, rfd);
    if (!fs) return -ENOMEM;

    int64_t id = next_id(ed);
    pending_op* op = map_insert(ed, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_RECV;
    op->fd      = rfd;
    op->buf     = (char*)malloc((size_t)buf_size);
    op->buf_len = buf_size;
    if (!op->buf) { map_remove(ed, op); return -ENOMEM; }

    fd_queue_push(ed, fs, false, id);
    int ep_rc = ep_update_fd_interest(ed, rfd, fs);
    if (ep_rc < 0) {
        fd_queue_remove_id(ed, fs, false, id);
        map_remove(ed, op);
        return ep_rc;
    }

    return id;
}

static int64_t ep_submit_send(spl_driver* d, int64_t fd,
                               const char* data, int64_t len) {
    epoll_driver* ed = (epoll_driver*)d;
    if (fd < 0 || fd > INT_MAX || len < 0 || (len > 0 && !data)) return -EINVAL;
    int sfd = (int)fd;

    fd_slot* fs = fd_slot_ensure(ed, sfd);
    if (!fs) return -ENOMEM;

    int64_t id = next_id(ed);
    pending_op* op = map_insert(ed, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_SEND;
    op->fd      = sfd;
    op->buf     = (char*)malloc((size_t)(len > 0 ? len : 1));
    op->buf_len = len;
    if (!op->buf) { map_remove(ed, op); return -ENOMEM; }
    if (len > 0) memcpy(op->buf, data, (size_t)len);

    fd_queue_push(ed, fs, true, id);
    int ep_rc = ep_update_fd_interest(ed, sfd, fs);
    if (ep_rc < 0) {
        fd_queue_remove_id(ed, fs, true, id);
        map_remove(ed, op);
        return ep_rc;
    }

    return id;
}

static int64_t ep_submit_sendfile(spl_driver* d, int64_t sock_fd,
                                   int64_t file_fd,
                                   int64_t offset, int64_t len) {
    epoll_driver* ed = (epoll_driver*)d;
    if (sock_fd < 0 || sock_fd > INT_MAX || file_fd < 0 || offset < 0 || len < 0)
        return -EINVAL;
    int sfd = (int)sock_fd;

    fd_slot* fs = fd_slot_ensure(ed, sfd);
    if (!fs) return -ENOMEM;

    int64_t id = next_id(ed);
    pending_op* op = map_insert(ed, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_SENDFILE;
    op->fd      = sfd;
    op->file_fd = (int)file_fd;
    op->offset  = offset;
    op->buf_len = len;

    fd_queue_push(ed, fs, true, id);
    int ep_rc = ep_update_fd_interest(ed, sfd, fs);
    if (ep_rc < 0) {
        fd_queue_remove_id(ed, fs, true, id);
        map_remove(ed, op);
        return ep_rc;
    }

    return id;
}

/* --- File I/O submit (offloaded to threadpool) --- */

static int64_t ep_submit_read(spl_driver* d, int64_t fd,
                               int64_t buf_size, int64_t offset) {
    epoll_driver* ed = (epoll_driver*)d;
    if (buf_size <= 0 || offset < 0) return -EINVAL;

    char* buf = (char*)malloc((size_t)buf_size);
    if (!buf) return -ENOMEM;

    int64_t id = next_id(ed);
    pending_op* op = map_insert(ed, id);
    if (!op) { free(buf); return -ENOMEM; }
    op->op_type = OP_READ;
    op->fd      = (int)fd;

    file_work_item item = {
        .op_id   = id,
        .op_type = OP_READ,
        .fd      = (int)fd,
        .buf     = buf,
        .buf_len = buf_size,
        .offset  = offset,
        .path    = NULL,
        .flags   = 0,
        .mode    = 0
    };
    if (!pool_submit(ed, item)) {
        free(buf);
        map_remove(ed, op);
        return -ENOMEM;
    }
    return id;
}

static int64_t ep_submit_write(spl_driver* d, int64_t fd,
                                const char* data, int64_t len, int64_t offset) {
    epoll_driver* ed = (epoll_driver*)d;
    if (len <= 0 || !data || offset < 0) return -EINVAL;

    char* copy = (char*)malloc((size_t)len);
    if (!copy) return -ENOMEM;
    memcpy(copy, data, (size_t)len);

    int64_t id = next_id(ed);
    pending_op* op = map_insert(ed, id);
    if (!op) { free(copy); return -ENOMEM; }
    op->op_type = OP_WRITE;
    op->fd      = (int)fd;

    file_work_item item = {
        .op_id   = id,
        .op_type = OP_WRITE,
        .fd      = (int)fd,
        .buf     = copy,
        .buf_len = len,
        .offset  = offset,
        .path    = NULL,
        .flags   = 0,
        .mode    = 0
    };
    if (!pool_submit(ed, item)) {
        free(copy);
        map_remove(ed, op);
        return -ENOMEM;
    }
    return id;
}

static int64_t ep_submit_open(spl_driver* d, const char* path,
                               int64_t flags, int64_t mode) {
    epoll_driver* ed = (epoll_driver*)d;
    if (!path) return -EINVAL;

    char* path_copy = strdup(path);
    if (!path_copy) return -ENOMEM;

    int64_t id = next_id(ed);
    pending_op* op = map_insert(ed, id);
    if (!op) { free(path_copy); return -ENOMEM; }
    op->op_type = OP_OPEN;

    file_work_item item = {
        .op_id   = id,
        .op_type = OP_OPEN,
        .fd      = -1,
        .buf     = NULL,
        .buf_len = 0,
        .offset  = 0,
        .path    = path_copy,
        .flags   = flags,
        .mode    = mode
    };
    if (!pool_submit(ed, item)) {
        free(path_copy);
        map_remove(ed, op);
        return -ENOMEM;
    }
    return id;
}

static int64_t ep_submit_close(spl_driver* d, int64_t fd) {
    epoll_driver* ed = (epoll_driver*)d;
    int64_t id = next_id(ed);

    pending_op* op = map_insert(ed, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_CLOSE;
    op->fd      = (int)fd;

    file_work_item item = {
        .op_id   = id,
        .op_type = OP_CLOSE,
        .fd      = (int)fd,
        .buf     = NULL,
        .buf_len = 0,
        .offset  = 0,
        .path    = NULL,
        .flags   = 0,
        .mode    = 0
    };
    if (!pool_submit(ed, item)) {
        map_remove(ed, op);
        return -ENOMEM;
    }
    return id;
}

static int64_t ep_submit_fsync(spl_driver* d, int64_t fd) {
    epoll_driver* ed = (epoll_driver*)d;
    int64_t id = next_id(ed);

    pending_op* op = map_insert(ed, id);
    if (!op) return -ENOMEM;
    op->op_type = OP_FSYNC;
    op->fd      = (int)fd;

    file_work_item item = {
        .op_id   = id,
        .op_type = OP_FSYNC,
        .fd      = (int)fd,
        .buf     = NULL,
        .buf_len = 0,
        .offset  = 0,
        .path    = NULL,
        .flags   = 0,
        .mode    = 0
    };
    if (!pool_submit(ed, item)) {
        map_remove(ed, op);
        return -ENOMEM;
    }
    return id;
}

/* --- Timer --- */

static int64_t ep_submit_timeout(spl_driver* d, int64_t timeout_ms) {
    epoll_driver* ed = (epoll_driver*)d;
    if (timeout_ms < 0) return -EINVAL;

    int tfd = timerfd_create(CLOCK_MONOTONIC, TFD_NONBLOCK | TFD_CLOEXEC);
    if (tfd < 0) return -errno;

    struct itimerspec ts;
    memset(&ts, 0, sizeof(ts));
    ts.it_value.tv_sec  = timeout_ms / 1000;
    ts.it_value.tv_nsec = (timeout_ms % 1000) * 1000000L;
    /* One-shot: it_interval stays zero */

    if (timerfd_settime(tfd, 0, &ts, NULL) < 0) {
        int err = errno;
        close(tfd);
        return -err;
    }

    int64_t id = next_id(ed);
    pending_op* op = map_insert(ed, id);
    if (!op) { close(tfd); return -ENOMEM; }
    op->op_type = OP_TIMEOUT;
    op->timerfd = tfd;

    struct epoll_event ev;
    ev.events   = EPOLLIN;
    ev.data.u64 = ((uint64_t)id << 2) | EP_TAG_TIMER_ID;
    if (epoll_ctl(ed->epoll_fd, EPOLL_CTL_ADD, tfd, &ev) < 0) {
        int err = errno;
        map_remove(ed, op);
        close(tfd);
        return -err;
    }

    return id;
}

/* --- Child exit: pidfd registered like a one-shot timerfd --- */

#ifndef SYS_pidfd_open
#define SYS_pidfd_open 434
#endif

static int64_t ep_submit_child_exit(spl_driver* d, int64_t pid) {
    epoll_driver* ed = (epoll_driver*)d;
    if (pid <= 0 || pid > INT_MAX) return -EINVAL;
    int pidfd = (int)syscall(SYS_pidfd_open, (pid_t)pid, 0);
    if (pidfd < 0) {
        int err = errno;
        return (err == ENOSYS) ? -ENOTSUP : -err;
    }
    int64_t id = next_id(ed);
    pending_op* op = map_insert(ed, id);
    if (!op) { close(pidfd); return -ENOMEM; }
    op->op_type = OP_CHILD_EXIT;
    op->pidfd = pidfd;
    op->child_pid = pid;
    struct epoll_event ev;
    ev.events   = EPOLLIN;
    ev.data.u64 = ((uint64_t)id << 2) | EP_TAG_PIDFD_ID;
    if (epoll_ctl(ed->epoll_fd, EPOLL_CTL_ADD, pidfd, &ev) < 0) {
        int err = errno;
        map_remove(ed, op);
        close(pidfd);
        return -err;
    }
    return id;
}

/* --- Batch control --- */

static int64_t ep_flush(spl_driver* d) {
    (void)d;
    /* epoll operations are registered immediately in submit_*; nothing to flush. */
    return 0;
}

/* --- Poll --- */

static int64_t ep_drain_done_queue(epoll_driver* ed, spl_completion* out,
                                   int64_t count, int64_t max) {
    while (count < max) {
        spl_completion batch[64];
        int64_t n = 0;
        int64_t want = max - count;
        if (want > 64) want = 64;

        pthread_mutex_lock(&ed->done_mutex);
        while (ed->done_head != ed->done_tail && n < want) {
            batch[n++] = ed->done_queue[ed->done_head & (ed->done_cap - 1)];
            ed->done_head++;
        }
        pthread_mutex_unlock(&ed->done_mutex);

        if (n == 0)
            break;

        for (int64_t i = 0; i < n; i++) {
            pending_op* op = map_find(ed, batch[i].id);
            if (op) {
                map_remove(ed, op);
                out[count++] = batch[i];
            } else {
                /* Cancelled while in-flight in threadpool: discard payload. */
                free(batch[i].data);
                batch[i].data = NULL;
                batch[i].data_len = 0;
            }
        }
    }
    return count;
}

/* A network op finished on `fd`: pop it from its direction FIFO, update fd
 * interest (MOD if opposite direction or more ops remain, DEL only when idle),
 * retire the op, and emit `c`. */
static void ep_finish_net_op(epoll_driver* ed, int fd, fd_slot* fs,
                             bool is_write, pending_op* op,
                             spl_completion c, spl_completion* out,
                             int64_t* count) {
    if (fs) {
        fd_queue_pop_head(ed, fs, is_write, op);
        (void)ep_update_fd_interest(ed, fd, fs);
    }
    map_remove(ed, op);
    out[(*count)++] = c;
}

static int64_t ep_poll(spl_driver* d, spl_completion* out,
                        int64_t max, int64_t timeout_ms) {
    epoll_driver* ed = (epoll_driver*)d;
    if (max <= 0) return 0;

    int64_t count = ep_drain_done_queue(ed, out, 0, max);
    if (count >= max) return count;

    /* 2. epoll_wait for network/timer/eventfd completions */
    int epoll_timeout;
    if (count > 0) {
        epoll_timeout = 0;  /* already have results, don't block */
    } else if (timeout_ms < 0) {
        epoll_timeout = -1;
    } else {
        epoll_timeout = (int)timeout_ms;
    }

    struct epoll_event events[EPOLL_MAX_EVENTS];
    int remaining = (int)(max - count);
    if (remaining > EPOLL_MAX_EVENTS) remaining = EPOLL_MAX_EVENTS;

    int nfds = epoll_wait(ed->epoll_fd, events, remaining, epoll_timeout);
    if (nfds < 0) {
        if (errno == EINTR) return count;
        return (count > 0) ? count : -errno;
    }

    bool wake_signaled = false;
    for (int i = 0; i < nfds && count < max; i++) {
        uint64_t raw_data = events[i].data.u64;
        uint64_t tag      = raw_data & EP_TAG_MASK;
        uint32_t ev       = events[i].events;

        if (tag == EP_TAG_WAKE_EFD) {
            uint64_t val = 0;
            ssize_t r;
            do { r = read(ed->wake_efd, &val, sizeof(val)); } while (r < 0 && errno == EINTR);
            (void)r;
            wake_signaled = true;
            continue;
        }

        spl_completion c;
        c.flags    = 0;
        c.data     = NULL;
        c.data_len = 0;

        if (tag == EP_TAG_TIMER_ID) {
            int64_t op_id = (int64_t)(raw_data >> 2);
            pending_op* top = map_find(ed, op_id);
            if (top && top->op_type == OP_TIMEOUT && top->timerfd >= 0) {
                int tfd = top->timerfd;
                uint64_t expirations;
                ssize_t r = read(tfd, &expirations, sizeof(expirations));
                (void)r;
                c.id     = top->op_id;
                c.result = 0;  /* timeout completed successfully */
                epoll_ctl(ed->epoll_fd, EPOLL_CTL_DEL, tfd, NULL);
                close(tfd);
                map_remove(ed, top);
                out[count++] = c;
            }
            continue;
        }

        if (tag == EP_TAG_PIDFD_ID) {
            int64_t op_id = (int64_t)(raw_data >> 2);
            pending_op* cop = map_find(ed, op_id);
            if (cop && cop->op_type == OP_CHILD_EXIT && cop->pidfd >= 0) {
                int64_t peek = spl_posix_child_exit_peek(cop->child_pid);
                if (peek == -EAGAIN) continue;  /* spurious; stay registered */
                c.id     = cop->op_id;
                c.result = peek;
                epoll_ctl(ed->epoll_fd, EPOLL_CTL_DEL, cop->pidfd, NULL);
                close(cop->pidfd);
                cop->pidfd = -1;
                map_remove(ed, cop);
                out[count++] = c;
            }
            continue;
        }

        int fd = (int)(uint32_t)(raw_data >> 2);
        fd_slot* fs = fd_slot_get(ed, fd);
        if (!fs) {
            if (ev & (EPOLLERR | EPOLLHUP)) {
                epoll_ctl(ed->epoll_fd, EPOLL_CTL_DEL, fd, NULL);
            }
            continue;
        }

        /* Write-side operations (checked first so combined EPOLLIN|EPOLLOUT
         * completes write ops per fd event while keeping read_head_id armed). */
        if (fs->write_head_id > 0 && (ev & (EPOLLOUT | EPOLLERR | EPOLLHUP))) {
            bool did_write = false;
            while (fs->write_head_id > 0 && count < max) {
                pending_op* wop = map_find(ed, fs->write_head_id);
                if (!wop) {
                    fs->write_head_id = 0;
                    fs->write_tail_id = 0;
                    (void)ep_update_fd_interest(ed, fd, fs);
                    break;
                }
                if (wop->op_type == OP_CONNECT) {
                    int err = 0;
                    socklen_t elen = sizeof(err);
                    getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &elen);
                    c.id     = wop->op_id;
                    c.result = (err == 0) ? 0 : -err;
                    ep_finish_net_op(ed, fd, fs, true, wop, c, out, &count);
                    did_write = true;
                    break;
                }
                if (wop->op_type == OP_SEND) {
                    ssize_t n = send(fd, wop->buf, (size_t)wop->buf_len, MSG_NOSIGNAL);
                    if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK) && did_write)
                        break;
                    c.id     = wop->op_id;
                    c.result = (n >= 0) ? n : -errno;
                    ep_finish_net_op(ed, fd, fs, true, wop, c, out, &count);
                    did_write = true;
                    if (n < 0) break;
                    continue;
                }
                if (wop->op_type == OP_SENDFILE) {
                    off_t off = (off_t)wop->offset;
                    ssize_t n = sendfile(fd, wop->file_fd, &off, (size_t)wop->buf_len);
                    if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK) && did_write)
                        break;
                    c.id     = wop->op_id;
                    c.result = (n >= 0) ? n : -errno;
                    ep_finish_net_op(ed, fd, fs, true, wop, c, out, &count);
                    did_write = true;
                    if (n < 0) break;
                    continue;
                }
                break;
            }
            if (did_write) continue;
        }

        /* Read-side operations */
        if (fs->read_head_id > 0 && (ev & (EPOLLIN | EPOLLERR | EPOLLHUP))) {
            bool did_read = false;
            while (fs->read_head_id > 0 && count < max) {
                pending_op* rop = map_find(ed, fs->read_head_id);
                if (!rop) {
                    fs->read_head_id = 0;
                    fs->read_tail_id = 0;
                    (void)ep_update_fd_interest(ed, fd, fs);
                    break;
                }
                if (rop->op_type == OP_ACCEPT) {
                    struct sockaddr_in peer;
                    socklen_t plen = sizeof(peer);
                    int client = accept4(fd, (struct sockaddr*)&peer, &plen,
                                         SOCK_NONBLOCK | SOCK_CLOEXEC);
                    if (client < 0 && (errno == EAGAIN || errno == EWOULDBLOCK) && did_read)
                        break;
                    c.id     = rop->op_id;
                    c.result = (client >= 0) ? client : -errno;
                    ep_finish_net_op(ed, fd, fs, false, rop, c, out, &count);
                    did_read = true;
                    if (client < 0) break;
                    continue;
                }
                if (rop->op_type == OP_RECV) {
                    ssize_t n = recv(fd, rop->buf, (size_t)rop->buf_len, 0);
                    if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK) && did_read)
                        break;
                    c.id       = rop->op_id;
                    c.result   = (n >= 0) ? n : -errno;
                    c.data     = NULL;
                    c.data_len = 0;
                    if (n > 0) {
                        c.data     = rop->buf;
                        c.data_len = n;
                        rop->buf   = NULL;
                    }
                    ep_finish_net_op(ed, fd, fs, false, rop, c, out, &count);
                    did_read = true;
                    if (n <= 0) break;
                    continue;
                }
                break;
            }
            if (did_read) continue;
        }

        /* Stale error/hup with no matching op */
        if (fs->read_head_id == 0 && fs->write_head_id == 0 && (ev & (EPOLLERR | EPOLLHUP))) {
            (void)ep_update_fd_interest(ed, fd, fs);
        }
    }

    if (wake_signaled && count < max) {
        count = ep_drain_done_queue(ed, out, count, max);
    }

    return count;
}

/* --- Cancel --- */

static bool ep_cancel(spl_driver* d, int64_t op_id) {
    epoll_driver* ed = (epoll_driver*)d;
    pending_op* op = map_find(ed, op_id);
    if (!op) return false;

    /* Remove from epoll if it's a network op or timer */
    switch (op->op_type) {
    case OP_ACCEPT:
    case OP_RECV: {
        fd_slot* fs = fd_slot_get(ed, op->fd);
        if (fs) {
            fd_queue_remove_id(ed, fs, false, op_id);
            (void)ep_update_fd_interest(ed, op->fd, fs);
        }
        break;
    }
    case OP_CONNECT:
    case OP_SEND:
    case OP_SENDFILE: {
        fd_slot* fs = fd_slot_get(ed, op->fd);
        if (fs) {
            fd_queue_remove_id(ed, fs, true, op_id);
            (void)ep_update_fd_interest(ed, op->fd, fs);
        }
        break;
    }
    case OP_CHILD_EXIT:
        if (op->pidfd >= 0) {
            epoll_ctl(ed->epoll_fd, EPOLL_CTL_DEL, op->pidfd, NULL);
            close(op->pidfd);
            op->pidfd = -1;
        }
        break;
    case OP_TIMEOUT:
        if (op->timerfd >= 0) {
            epoll_ctl(ed->epoll_fd, EPOLL_CTL_DEL, op->timerfd, NULL);
            close(op->timerfd);
        }
        break;
    default:
        /* File I/O ops in the threadpool cannot be cancelled mid-flight,
         * but removing from `ops` makes ep_poll discard their completion. */
        break;
    }

    map_remove(ed, op);
    return true;
}

/* --- Query --- */

static const char* ep_backend_name(spl_driver* d) {
    (void)d;
    return "epoll";
}

static spl_backend_type ep_backend_type_fn(spl_driver* d) {
    (void)d;
    return SPL_BACKEND_EPOLL;
}

static bool ep_supports_sendfile(spl_driver* d) {
    (void)d;
    return true;
}

static bool ep_supports_zero_copy(spl_driver* d) {
    (void)d;
    return false;
}

/* ===== vtable ===== */

static const spl_driver_vtable epoll_vtable = {
    .destroy           = ep_destroy,
    .submit_accept     = ep_submit_accept,
    .submit_connect    = ep_submit_connect,
    .submit_recv       = ep_submit_recv,
    .submit_send       = ep_submit_send,
    .submit_sendfile   = ep_submit_sendfile,
    .submit_read       = ep_submit_read,
    .submit_write      = ep_submit_write,
    .submit_open       = ep_submit_open,
    .submit_close      = ep_submit_close,
    .submit_fsync      = ep_submit_fsync,
    .submit_timeout    = ep_submit_timeout,
    .flush             = ep_flush,
    .poll              = ep_poll,
    .cancel            = ep_cancel,
    .backend_name      = ep_backend_name,
    .backend_type_fn   = ep_backend_type_fn,
    .supports_sendfile = ep_supports_sendfile,
    .supports_zero_copy = ep_supports_zero_copy,
    .submit_child_exit = ep_submit_child_exit
};

/* ===== Constructor ===== */

static int get_cpu_count(void) {
    int n = (int)sysconf(_SC_NPROCESSORS_ONLN);
    return (n > 0) ? n : 1;
}

spl_driver* spl_driver_create_epoll(int64_t queue_depth) {
    epoll_driver* ed = (epoll_driver*)calloc(1, sizeof(epoll_driver));
    if (!ed) return NULL;

    ed->base.vtable     = &epoll_vtable;
    ed->base.next_op_id = 0;
    ed->wake_efd        = -1;

    ed->epoll_fd = epoll_create1(EPOLL_CLOEXEC);
    if (ed->epoll_fd < 0) {
        free(ed);
        return NULL;
    }

    ed->wake_efd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
    if (ed->wake_efd >= 0) {
        struct epoll_event wev;
        wev.events   = EPOLLIN;
        wev.data.u64 = EP_TAG_WAKE_EFD;
        if (epoll_ctl(ed->epoll_fd, EPOLL_CTL_ADD, ed->wake_efd, &wev) < 0) {
            close(ed->wake_efd);
            ed->wake_efd = -1;
        }
    }

    /* Hash table — round queue_depth up to next power of 2, minimum 256 */
    int64_t cap = 256;
    while (cap < queue_depth * 2) cap *= 2;
    ed->ops = (pending_op*)calloc((size_t)cap, sizeof(pending_op));
    if (!ed->ops) {
        if (ed->wake_efd >= 0) close(ed->wake_efd);
        close(ed->epoll_fd);
        free(ed);
        return NULL;
    }
    ed->ops_cap   = cap;
    ed->ops_count = 0;

    /* Per-fd table */
    ed->fd_cap   = 256;
    ed->fd_table = (fd_slot*)calloc((size_t)ed->fd_cap, sizeof(fd_slot));

    /* Work queue for file I/O threadpool */
    ed->work_cap = (queue_depth > 64) ? queue_depth : 64;
    {
        int64_t wc = 64;
        while (wc < ed->work_cap) wc *= 2;
        ed->work_cap = wc;
    }
    ed->work_queue = (file_work_item*)calloc((size_t)ed->work_cap, sizeof(file_work_item));
    ed->work_head  = 0;
    ed->work_tail  = 0;
    pthread_mutex_init(&ed->work_mutex, NULL);
    pthread_cond_init(&ed->work_cond, NULL);

    /* Done queue for completed file I/O */
    ed->done_cap = ed->work_cap;
    ed->done_queue = (spl_completion*)calloc((size_t)ed->done_cap, sizeof(spl_completion));
    ed->done_head  = 0;
    ed->done_tail  = 0;
    pthread_mutex_init(&ed->done_mutex, NULL);

    if (!ed->fd_table || !ed->work_queue || !ed->done_queue) {
        free(ed->fd_table);
        free(ed->work_queue);
        free(ed->done_queue);
        free(ed->ops);
        if (ed->wake_efd >= 0) close(ed->wake_efd);
        close(ed->epoll_fd);
        free(ed);
        return NULL;
    }

    ed->shutdown = 0;

    /* Start threadpool: min(cpu_count, 8) workers */
    int ncpu = get_cpu_count();
    ed->pool_size = (ncpu < 8) ? ncpu : 8;
    ed->pool_threads = (pthread_t*)calloc((size_t)ed->pool_size, sizeof(pthread_t));
    if (!ed->pool_threads) {
        free(ed->fd_table);
        free(ed->work_queue);
        free(ed->done_queue);
        free(ed->ops);
        if (ed->wake_efd >= 0) close(ed->wake_efd);
        close(ed->epoll_fd);
        free(ed);
        return NULL;
    }
    for (int i = 0; i < ed->pool_size; i++) {
        if (pthread_create(&ed->pool_threads[i], NULL, pool_worker, ed) != 0) {
            /* Partial thread creation — shut down what we started */
            pthread_mutex_lock(&ed->work_mutex); /* or a worker misses the wakeup */
            ed->shutdown = 1;
            pthread_cond_broadcast(&ed->work_cond);
            pthread_mutex_unlock(&ed->work_mutex);
            for (int j = 0; j < i; j++) {
                pthread_join(ed->pool_threads[j], NULL);
            }
            free(ed->pool_threads);
            free(ed->fd_table);
            free(ed->work_queue);
            free(ed->done_queue);
            free(ed->ops);
            if (ed->wake_efd >= 0) close(ed->wake_efd);
            close(ed->epoll_fd);
            free(ed);
            return NULL;
        }
    }

    return &ed->base;
}

/* ===== Legacy epoll FFI (used by event_loop.spl) ===== */

int64_t rt_epoll_create(void) {
    int fd = epoll_create1(EPOLL_CLOEXEC);
    return (fd >= 0) ? (int64_t)fd : -(int64_t)errno;
}

int64_t rt_epoll_ctl(int64_t epfd, int64_t op, int64_t fd, int64_t events) {
    struct epoll_event ev;
    ev.events  = (uint32_t)events;
    ev.data.fd = (int)fd;
    int rc = epoll_ctl((int)epfd, (int)op, (int)fd, &ev);
    return (rc == 0) ? 0 : -(int64_t)errno;
}

SplArray* rt_epoll_wait(int64_t epfd, int64_t max_events, int64_t timeout_ms) {
    SplArray* result = spl_array_new();

    int n = (int)max_events;
    if (n > EPOLL_MAX_EVENTS) n = EPOLL_MAX_EVENTS;

    struct epoll_event events[EPOLL_MAX_EVENTS];
    int nfds = epoll_wait((int)epfd, events, n, (int)timeout_ms);

    for (int i = 0; i < nfds; i++) {
        spl_array_push_i64(result, (int64_t)events[i].data.fd);
        spl_array_push_i64(result, (int64_t)events[i].events);
    }

    return result;
}

#endif /* defined(__linux__) */
