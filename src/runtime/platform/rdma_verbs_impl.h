#ifndef SPL_RDMA_VERBS_IMPL_H
#define SPL_RDMA_VERBS_IMPL_H
/*
 * Opt-in RDMA Verbs SFFI Backend (dlopen libibverbs.so.1 / librdmacm.so.1)
 *
 * Zero compile-time header or link dependency on libibverbs/librdmacm.
 * Probes libibverbs.so.1 and librdmacm.so.1 dynamically at runtime:
 *   - When an active HCA device/port is present and opened, dispatches PD/MR/CQ/QP
 *     and post_send/post_recv/poll_cq through libibverbs.
 *   - When no active HCA is present (or libibverbs is absent), provides a
 *     software zero-copy ring loopback transport under mode "sffi-host".
 *
 * Hardware readiness honesty: spl_rdma_pd_is_hardware() returns 1 only when
 * backed by an actual opened ibv_context on an active HCA, never for loopback.
 */

#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>

#if defined(__linux__) || defined(__APPLE__) || defined(__FreeBSD__)
#include <dlfcn.h>
#include <pthread.h>
#define SPL_RDMA_POSIX 1
#elif defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#define SPL_RDMA_POSIX 0
#else
#define SPL_RDMA_POSIX 0
#endif

/* ===== Minimal ABI-compatible libibverbs layout (Linux) ===== */

struct spl_ibv_device;
struct spl_ibv_context;
struct spl_ibv_pd;
struct spl_ibv_cq;
struct spl_ibv_qp;
struct spl_ibv_srq;
struct spl_ibv_ah;
struct spl_ibv_comp_channel;
struct spl_ibv_recv_wr;

typedef struct spl_ibv_mr {
    struct spl_ibv_context* context;
    struct spl_ibv_pd*      pd;
    void*                   addr;
    size_t                  length;
    uint32_t                handle;
    uint32_t                lkey;
    uint32_t                rkey;
} spl_ibv_mr;

typedef struct spl_ibv_sge {
    uint64_t addr;
    uint32_t length;
    uint32_t lkey;
} spl_ibv_sge;

typedef struct spl_ibv_send_wr {
    uint64_t                wr_id;
    struct spl_ibv_send_wr* next;
    spl_ibv_sge*            sg_list;
    int                     num_sge;
    int                     opcode;
    unsigned int            send_flags;
    union {
        uint32_t imm_data;
        uint32_t invalidate_rkey;
    };
    union {
        struct {
            uint64_t remote_addr;
            uint32_t rkey;
        } rdma;
        struct {
            uint64_t remote_addr;
            uint64_t compare_add;
            uint64_t swap;
            uint32_t rkey;
        } atomic;
        struct {
            struct spl_ibv_ah* ah;
            uint32_t           remote_qpn;
            uint32_t           remote_qkey;
        } ud;
    } wr;
    uint32_t xrc_remote_srq_num;
} spl_ibv_send_wr;

typedef struct spl_ibv_recv_wr {
    uint64_t                wr_id;
    struct spl_ibv_recv_wr* next;
    spl_ibv_sge*            sg_list;
    int                     num_sge;
} spl_ibv_recv_wr;

typedef struct spl_ibv_wc {
    uint64_t     wr_id;
    int          status;
    int          opcode;
    uint32_t     vendor_err;
    uint32_t     byte_len;
    uint32_t     imm_data;
    uint32_t     qp_num;
    uint32_t     src_qp;
    unsigned int wc_flags;
    uint16_t     pkey_index;
    uint16_t     slid;
    uint8_t      sl;
    uint8_t      dlid_path_bits;
} spl_ibv_wc;

typedef struct spl_ibv_qp_cap {
    uint32_t max_send_wr;
    uint32_t max_recv_wr;
    uint32_t max_send_sge;
    uint32_t max_recv_sge;
    uint32_t max_inline_data;
} spl_ibv_qp_cap;

typedef struct spl_ibv_qp_init_attr {
    void*             qp_context;
    struct spl_ibv_cq* send_cq;
    struct spl_ibv_cq* recv_cq;
    struct spl_ibv_srq* srq;
    spl_ibv_qp_cap    cap;
    int               qp_type; /* 2 = IBV_QPT_RC */
    int               sq_sig_all;
} spl_ibv_qp_init_attr;

typedef struct spl_ibv_context_ops {
    void* _compat_query_device;
    void* _compat_query_port;
    void* _compat_alloc_pd;
    void* _compat_dealloc_pd;
    void* _compat_reg_mr;
    void* _compat_rereg_mr;
    void* _compat_dereg_mr;
    void* alloc_mw;
    void* bind_mw;
    void* dealloc_mw;
    void* _compat_create_cq;
    int   (*poll_cq)(struct spl_ibv_cq* cq, int num_entries, spl_ibv_wc* wc);
    void* req_notify_cq;
    void* _compat_cq_event;
    void* _compat_resize_cq;
    void* _compat_destroy_cq;
    void* _compat_create_srq;
    void* _compat_modify_srq;
    void* _compat_query_srq;
    void* _compat_destroy_srq;
    void* post_srq_recv;
    void* _compat_create_qp;
    void* _compat_query_qp;
    void* _compat_modify_qp;
    void* _compat_destroy_qp;
    int   (*post_send)(struct spl_ibv_qp* qp, spl_ibv_send_wr* wr, spl_ibv_send_wr** bad_wr);
    int   (*post_recv)(struct spl_ibv_qp* qp, spl_ibv_recv_wr* wr, spl_ibv_recv_wr** bad_wr);
    void* _compat_create_ah;
    void* _compat_destroy_ah;
    void* _compat_attach_mcast;
    void* _compat_detach_mcast;
    void* _compat_async_event;
} spl_ibv_context_ops;

typedef struct spl_ibv_context {
    struct spl_ibv_device*  device;
    spl_ibv_context_ops     ops;
    int                     cmd_fd;
    int                     async_fd;
    int                     num_comp_vectors;
} spl_ibv_context;

/* ===== Dynamic Library Function Table ===== */

typedef struct {
    bool initialized;
    void* ibv_dl;
    void* cm_dl;
    struct spl_ibv_device** (*get_device_list)(int* num_devices);
    void                    (*free_device_list)(struct spl_ibv_device** list);
    struct spl_ibv_context* (*open_device)(struct spl_ibv_device* device);
    int                     (*close_device)(struct spl_ibv_context* context);
    struct spl_ibv_pd*      (*alloc_pd)(struct spl_ibv_context* context);
    int                     (*dealloc_pd)(struct spl_ibv_pd* pd);
    spl_ibv_mr*             (*reg_mr)(struct spl_ibv_pd* pd, void* addr, size_t length, int access);
    spl_ibv_mr*             (*reg_mr_iova2)(struct spl_ibv_pd* pd, void* addr, size_t length,
                                            uint64_t iova, unsigned int access);
    int                     (*dereg_mr)(spl_ibv_mr* mr);
    struct spl_ibv_cq*      (*create_cq)(struct spl_ibv_context* context, int cqe,
                                         void* cq_context, struct spl_ibv_comp_channel* channel,
                                         int comp_vector);
    int                     (*destroy_cq)(struct spl_ibv_cq* cq);
    struct spl_ibv_qp*      (*create_qp)(struct spl_ibv_pd* pd, spl_ibv_qp_init_attr* attr);
    int                     (*destroy_qp)(struct spl_ibv_qp* qp);
    void*                   (*rdma_create_event_channel)(void);
    void                    (*rdma_destroy_event_channel)(void* ch);
} rdma_dl_api;

static rdma_dl_api g_rdma_dl;

#if SPL_RDMA_POSIX
static pthread_mutex_t g_rdma_lock = PTHREAD_MUTEX_INITIALIZER;
#define RDMA_LOCK()   pthread_mutex_lock(&g_rdma_lock)
#define RDMA_UNLOCK() pthread_mutex_unlock(&g_rdma_lock)
#elif defined(_WIN32)
static SRWLOCK g_rdma_lock = SRWLOCK_INIT;
#define RDMA_LOCK()   AcquireSRWLockExclusive(&g_rdma_lock)
#define RDMA_UNLOCK() ReleaseSRWLockExclusive(&g_rdma_lock)
#else
#define RDMA_LOCK()   ((void)0)
#define RDMA_UNLOCK() ((void)0)
#endif

static void rdma_dl_init_locked(void) {
    if (g_rdma_dl.initialized) return;
    g_rdma_dl.initialized = true;
#if SPL_RDMA_POSIX
    g_rdma_dl.ibv_dl = dlopen("libibverbs.so.1", RTLD_LAZY | RTLD_LOCAL);
    if (g_rdma_dl.ibv_dl) {
        g_rdma_dl.get_device_list  = dlsym(g_rdma_dl.ibv_dl, "ibv_get_device_list");
        g_rdma_dl.free_device_list = dlsym(g_rdma_dl.ibv_dl, "ibv_free_device_list");
        g_rdma_dl.open_device      = dlsym(g_rdma_dl.ibv_dl, "ibv_open_device");
        g_rdma_dl.close_device     = dlsym(g_rdma_dl.ibv_dl, "ibv_close_device");
        g_rdma_dl.alloc_pd         = dlsym(g_rdma_dl.ibv_dl, "ibv_alloc_pd");
        g_rdma_dl.dealloc_pd       = dlsym(g_rdma_dl.ibv_dl, "ibv_dealloc_pd");
        g_rdma_dl.reg_mr           = dlsym(g_rdma_dl.ibv_dl, "ibv_reg_mr");
        g_rdma_dl.reg_mr_iova2     = dlsym(g_rdma_dl.ibv_dl, "ibv_reg_mr_iova2");
        g_rdma_dl.dereg_mr         = dlsym(g_rdma_dl.ibv_dl, "ibv_dereg_mr");
        g_rdma_dl.create_cq        = dlsym(g_rdma_dl.ibv_dl, "ibv_create_cq");
        g_rdma_dl.destroy_cq       = dlsym(g_rdma_dl.ibv_dl, "ibv_destroy_cq");
        g_rdma_dl.create_qp        = dlsym(g_rdma_dl.ibv_dl, "ibv_create_qp");
        g_rdma_dl.destroy_qp       = dlsym(g_rdma_dl.ibv_dl, "ibv_destroy_qp");
    }
    g_rdma_dl.cm_dl = dlopen("librdmacm.so.1", RTLD_LAZY | RTLD_LOCAL);
    if (g_rdma_dl.cm_dl) {
        g_rdma_dl.rdma_create_event_channel  = dlsym(g_rdma_dl.cm_dl, "rdma_create_event_channel");
        g_rdma_dl.rdma_destroy_event_channel = dlsym(g_rdma_dl.cm_dl, "rdma_destroy_event_channel");
    }
#endif
}

/* ===== Handle Tables (PD / MR / CQ / QP) ===== */

#define RDMA_MAX_PDS 64
#define RDMA_MAX_MRS 512
#define RDMA_MAX_CQS 128
#define RDMA_MAX_QPS 128
#define RDMA_POLL_SNAP_MAX 256

typedef struct {
    bool                    used;
    bool                    is_hardware;
    struct spl_ibv_context* ctx;
    struct spl_ibv_pd*      pd;
    uint32_t                next_key;
} rdma_pd_slot;

typedef struct {
    bool        used;
    bool        is_hardware;
    int64_t     pd_handle;
    uintptr_t   addr;
    int64_t     len;
    uint32_t    lkey;
    uint32_t    rkey;
    spl_ibv_mr* hw_mr;
} rdma_mr_slot;

typedef struct {
    int64_t wr_id;
    int64_t byte_len;
    int64_t status;
} rdma_sw_cqe;

typedef struct {
    bool               used;
    bool               is_hardware;
    int64_t            pd_handle;
    struct spl_ibv_cq* hw_cq;
    rdma_sw_cqe*       ring;
    int64_t            cap;
    int64_t            head;
    int64_t            tail;
    rdma_sw_cqe        snap[RDMA_POLL_SNAP_MAX];
    int64_t            snap_count;
} rdma_cq_slot;

typedef struct {
    int64_t wr_id;
    int64_t mr_handle;
    int64_t offset;
    int64_t len;
} rdma_sw_rx_desc;

typedef struct {
    bool               used;
    bool               is_hardware;
    int64_t            pd_handle;
    int64_t            send_cq;
    int64_t            recv_cq;
    int64_t            peer_qp;
    struct spl_ibv_qp* hw_qp;
    rdma_sw_rx_desc*   rx_ring;
    int64_t            rx_cap;
    int64_t            rx_head;
    int64_t            rx_tail;
} rdma_qp_slot;

static rdma_pd_slot g_pds[RDMA_MAX_PDS];
static rdma_mr_slot g_mrs[RDMA_MAX_MRS];
static rdma_cq_slot g_cqs[RDMA_MAX_CQS];
static rdma_qp_slot g_qps[RDMA_MAX_QPS];

static void cq_push_sw_locked(rdma_cq_slot* cq, int64_t wr_id, int64_t byte_len, int64_t status) {
    if (!cq || !cq->used || cq->is_hardware) return;
    if (cq->tail - cq->head >= cq->cap) return; /* ring full */
    cq->ring[cq->tail % cq->cap] = (rdma_sw_cqe){
        .wr_id = wr_id,
        .byte_len = byte_len,
        .status = status
    };
    cq->tail++;
}

/* ===== Public Runtime ABI ===== */

int64_t spl_rdma_probe_devices(void) {
    RDMA_LOCK();
    rdma_dl_init_locked();
    int count = 0;
    if (g_rdma_dl.get_device_list) {
        struct spl_ibv_device** list = g_rdma_dl.get_device_list(&count);
        if (list && g_rdma_dl.free_device_list) {
            g_rdma_dl.free_device_list(list);
        }
        if (!list) count = 0;
    }
    RDMA_UNLOCK();
    return (int64_t)count;
}

int64_t spl_rdma_has_verbs_library(void) {
    RDMA_LOCK();
    rdma_dl_init_locked();
    int64_t ok = g_rdma_dl.ibv_dl != NULL ? 1 : 0;
    RDMA_UNLOCK();
    return ok;
}

int64_t spl_rdma_has_rdmacm_library(void) {
    RDMA_LOCK();
    rdma_dl_init_locked();
    int64_t ok = g_rdma_dl.cm_dl != NULL ? 1 : 0;
    RDMA_UNLOCK();
    return ok;
}

int64_t spl_rdma_alloc_pd(int64_t dev_index) {
    RDMA_LOCK();
    rdma_dl_init_locked();

    int slot_idx = -1;
    for (int i = 1; i < RDMA_MAX_PDS; i++) {
        if (!g_pds[i].used) {
            slot_idx = i;
            break;
        }
    }
    if (slot_idx < 0) {
        RDMA_UNLOCK();
        return -ENOMEM;
    }

    struct spl_ibv_context* ctx = NULL;
    struct spl_ibv_pd* hw_pd = NULL;
    bool is_hw = false;

    // TODO: [rdma][P2] rdma-hw: hardware PD path (ibv_open_device/ibv_alloc_pd) is unverified without an HCA (devs>0); see test/03_system/os/rdma_hardware_acceptance_spec.spl
    if (dev_index >= 0 && g_rdma_dl.get_device_list && g_rdma_dl.open_device &&
        g_rdma_dl.alloc_pd) {
        int num = 0;
        struct spl_ibv_device** list = g_rdma_dl.get_device_list(&num);
        if (list && dev_index < num && list[dev_index]) {
            ctx = g_rdma_dl.open_device(list[dev_index]);
            if (ctx) {
                hw_pd = g_rdma_dl.alloc_pd(ctx);
                if (hw_pd) {
                    is_hw = true;
                } else if (g_rdma_dl.close_device) {
                    g_rdma_dl.close_device(ctx);
                    ctx = NULL;
                }
            }
        }
        if (list && g_rdma_dl.free_device_list) {
            g_rdma_dl.free_device_list(list);
        }
    }

    memset(&g_pds[slot_idx], 0, sizeof(g_pds[slot_idx]));
    g_pds[slot_idx].used        = true;
    g_pds[slot_idx].is_hardware = is_hw;
    g_pds[slot_idx].ctx         = ctx;
    g_pds[slot_idx].pd          = hw_pd;
    g_pds[slot_idx].next_key    = 0x1000u;

    RDMA_UNLOCK();
    return (int64_t)slot_idx;
}

bool spl_rdma_dealloc_pd(int64_t pd_handle) {
    RDMA_LOCK();
    if (pd_handle <= 0 || pd_handle >= RDMA_MAX_PDS || !g_pds[pd_handle].used) {
        RDMA_UNLOCK();
        return false;
    }
    rdma_pd_slot* p = &g_pds[pd_handle];
    if (p->is_hardware) {
        if (p->pd && g_rdma_dl.dealloc_pd) g_rdma_dl.dealloc_pd(p->pd);
        if (p->ctx && g_rdma_dl.close_device) g_rdma_dl.close_device(p->ctx);
    }
    memset(p, 0, sizeof(*p));
    RDMA_UNLOCK();
    return true;
}

int64_t spl_rdma_pd_is_hardware(int64_t pd_handle) {
    RDMA_LOCK();
    int64_t hw = 0;
    if (pd_handle > 0 && pd_handle < RDMA_MAX_PDS && g_pds[pd_handle].used) {
        hw = g_pds[pd_handle].is_hardware ? 1 : 0;
    }
    RDMA_UNLOCK();
    return hw;
}

int64_t spl_rdma_reg_mr(int64_t pd_handle, int64_t addr, int64_t len, int64_t access) {
    if (addr == 0 || len <= 0) return -EINVAL;
    RDMA_LOCK();
    if (pd_handle <= 0 || pd_handle >= RDMA_MAX_PDS || !g_pds[pd_handle].used) {
        RDMA_UNLOCK();
        return -EINVAL;
    }
    int slot_idx = -1;
    for (int i = 1; i < RDMA_MAX_MRS; i++) {
        if (!g_mrs[i].used) {
            slot_idx = i;
            break;
        }
    }
    if (slot_idx < 0) {
        RDMA_UNLOCK();
        return -ENOMEM;
    }

    rdma_pd_slot* p = &g_pds[pd_handle];
    rdma_mr_slot* m = &g_mrs[slot_idx];
    memset(m, 0, sizeof(*m));

    if (p->is_hardware) {
        spl_ibv_mr* hw = NULL;
        int eff_access = access ? (int)access : 1; /* IBV_ACCESS_LOCAL_WRITE */
        if (g_rdma_dl.reg_mr_iova2) {
            hw = g_rdma_dl.reg_mr_iova2(p->pd, (void*)(uintptr_t)addr, (size_t)len,
                                        (uint64_t)addr, (unsigned int)eff_access);
        } else if (g_rdma_dl.reg_mr) {
            hw = g_rdma_dl.reg_mr(p->pd, (void*)(uintptr_t)addr, (size_t)len, eff_access);
        }
        if (!hw) {
            RDMA_UNLOCK();
            return -EIO;
        }
        m->is_hardware = true;
        m->hw_mr       = hw;
        m->lkey        = hw->lkey;
        m->rkey        = hw->rkey;
    } else {
        uint32_t key = ++p->next_key;
        m->is_hardware = false;
        m->lkey        = key;
        m->rkey        = key ^ 0x80000000u;
    }

    m->used      = true;
    m->pd_handle = pd_handle;
    m->addr      = (uintptr_t)addr;
    m->len       = len;

    RDMA_UNLOCK();
    return (int64_t)slot_idx;
}

bool spl_rdma_dereg_mr(int64_t mr_handle) {
    RDMA_LOCK();
    if (mr_handle <= 0 || mr_handle >= RDMA_MAX_MRS || !g_mrs[mr_handle].used) {
        RDMA_UNLOCK();
        return false;
    }
    rdma_mr_slot* m = &g_mrs[mr_handle];
    if (m->is_hardware && m->hw_mr && g_rdma_dl.dereg_mr) {
        g_rdma_dl.dereg_mr(m->hw_mr);
    }
    memset(m, 0, sizeof(*m));
    RDMA_UNLOCK();
    return true;
}

int64_t spl_rdma_mr_lkey(int64_t mr_handle) {
    RDMA_LOCK();
    int64_t v = 0;
    if (mr_handle > 0 && mr_handle < RDMA_MAX_MRS && g_mrs[mr_handle].used) {
        v = (int64_t)g_mrs[mr_handle].lkey;
    }
    RDMA_UNLOCK();
    return v;
}

int64_t spl_rdma_mr_rkey(int64_t mr_handle) {
    RDMA_LOCK();
    int64_t v = 0;
    if (mr_handle > 0 && mr_handle < RDMA_MAX_MRS && g_mrs[mr_handle].used) {
        v = (int64_t)g_mrs[mr_handle].rkey;
    }
    RDMA_UNLOCK();
    return v;
}

int64_t spl_rdma_create_cq(int64_t pd_handle, int64_t cqe) {
    if (cqe <= 0) cqe = 64;
    if (cqe > 65536) cqe = 65536;

    RDMA_LOCK();
    if (pd_handle <= 0 || pd_handle >= RDMA_MAX_PDS || !g_pds[pd_handle].used) {
        RDMA_UNLOCK();
        return -EINVAL;
    }
    int slot_idx = -1;
    for (int i = 1; i < RDMA_MAX_CQS; i++) {
        if (!g_cqs[i].used) {
            slot_idx = i;
            break;
        }
    }
    if (slot_idx < 0) {
        RDMA_UNLOCK();
        return -ENOMEM;
    }

    rdma_pd_slot* p = &g_pds[pd_handle];
    rdma_cq_slot* cq = &g_cqs[slot_idx];
    memset(cq, 0, sizeof(*cq));

    if (p->is_hardware && g_rdma_dl.create_cq) {
        struct spl_ibv_cq* hw_cq = g_rdma_dl.create_cq(p->ctx, (int)cqe, NULL, NULL, 0);
        if (!hw_cq) {
            RDMA_UNLOCK();
            return -EIO;
        }
        cq->is_hardware = true;
        cq->hw_cq       = hw_cq;
    } else {
        cq->ring = (rdma_sw_cqe*)calloc((size_t)cqe, sizeof(rdma_sw_cqe));
        if (!cq->ring) {
            RDMA_UNLOCK();
            return -ENOMEM;
        }
        cq->is_hardware = false;
        cq->cap         = cqe;
    }

    cq->used      = true;
    cq->pd_handle = pd_handle;

    RDMA_UNLOCK();
    return (int64_t)slot_idx;
}

bool spl_rdma_destroy_cq(int64_t cq_handle) {
    RDMA_LOCK();
    if (cq_handle <= 0 || cq_handle >= RDMA_MAX_CQS || !g_cqs[cq_handle].used) {
        RDMA_UNLOCK();
        return false;
    }
    rdma_cq_slot* cq = &g_cqs[cq_handle];
    if (cq->is_hardware && cq->hw_cq && g_rdma_dl.destroy_cq) {
        g_rdma_dl.destroy_cq(cq->hw_cq);
    }
    free(cq->ring);
    memset(cq, 0, sizeof(*cq));
    RDMA_UNLOCK();
    return true;
}

int64_t spl_rdma_create_qp(int64_t pd_handle, int64_t send_cq, int64_t recv_cq, int64_t max_wr) {
    if (max_wr <= 0) max_wr = 64;
    if (max_wr > 4096) max_wr = 4096;

    RDMA_LOCK();
    if (pd_handle <= 0 || pd_handle >= RDMA_MAX_PDS || !g_pds[pd_handle].used ||
        send_cq <= 0 || send_cq >= RDMA_MAX_CQS || !g_cqs[send_cq].used ||
        recv_cq <= 0 || recv_cq >= RDMA_MAX_CQS || !g_cqs[recv_cq].used ||
        g_cqs[send_cq].pd_handle != pd_handle || g_cqs[recv_cq].pd_handle != pd_handle) {
        RDMA_UNLOCK();
        return -EINVAL;
    }
    int slot_idx = -1;
    for (int i = 1; i < RDMA_MAX_QPS; i++) {
        if (!g_qps[i].used) {
            slot_idx = i;
            break;
        }
    }
    if (slot_idx < 0) {
        RDMA_UNLOCK();
        return -ENOMEM;
    }

    rdma_pd_slot* p = &g_pds[pd_handle];
    rdma_qp_slot* qp = &g_qps[slot_idx];
    memset(qp, 0, sizeof(*qp));

    if (p->is_hardware && g_rdma_dl.create_qp) {
        spl_ibv_qp_init_attr attr;
        memset(&attr, 0, sizeof(attr));
        attr.send_cq             = g_cqs[send_cq].hw_cq;
        attr.recv_cq             = g_cqs[recv_cq].hw_cq;
        attr.qp_type             = 2; /* IBV_QPT_RC */
        attr.sq_sig_all          = 1;
        attr.cap.max_send_wr     = (uint32_t)max_wr;
        attr.cap.max_recv_wr     = (uint32_t)max_wr;
        attr.cap.max_send_sge    = 1;
        attr.cap.max_recv_sge    = 1;
        // TODO: [rdma][P2] rdma-hw: ibv_create_qp is never moved RESET->INIT->RTR->RTS (no modify_qp); verify on a real HCA; see test/03_system/os/rdma_hardware_acceptance_spec.spl
        struct spl_ibv_qp* hw_qp = g_rdma_dl.create_qp(p->pd, &attr);
        if (!hw_qp) {
            RDMA_UNLOCK();
            return -EIO;
        }
        qp->is_hardware = true;
        qp->hw_qp       = hw_qp;
    } else {
        qp->rx_ring = (rdma_sw_rx_desc*)calloc((size_t)max_wr, sizeof(rdma_sw_rx_desc));
        if (!qp->rx_ring) {
            RDMA_UNLOCK();
            return -ENOMEM;
        }
        qp->is_hardware = false;
        qp->rx_cap      = max_wr;
    }

    qp->used      = true;
    qp->pd_handle = pd_handle;
    qp->send_cq   = send_cq;
    qp->recv_cq   = recv_cq;
    qp->peer_qp   = (int64_t)slot_idx; /* self-loopback by default */

    RDMA_UNLOCK();
    return (int64_t)slot_idx;
}

bool spl_rdma_destroy_qp(int64_t qp_handle) {
    RDMA_LOCK();
    if (qp_handle <= 0 || qp_handle >= RDMA_MAX_QPS || !g_qps[qp_handle].used) {
        RDMA_UNLOCK();
        return false;
    }
    rdma_qp_slot* qp = &g_qps[qp_handle];
    if (qp->is_hardware && qp->hw_qp && g_rdma_dl.destroy_qp) {
        g_rdma_dl.destroy_qp(qp->hw_qp);
    }
    free(qp->rx_ring);
    memset(qp, 0, sizeof(*qp));
    RDMA_UNLOCK();
    return true;
}

bool spl_rdma_connect_loopback(int64_t qp_a, int64_t qp_b) {
    RDMA_LOCK();
    if (qp_a <= 0 || qp_a >= RDMA_MAX_QPS || !g_qps[qp_a].used ||
        qp_b <= 0 || qp_b >= RDMA_MAX_QPS || !g_qps[qp_b].used ||
        g_qps[qp_a].is_hardware || g_qps[qp_b].is_hardware) {
        RDMA_UNLOCK();
        return false;
    }
    g_qps[qp_a].peer_qp = qp_b;
    g_qps[qp_b].peer_qp = qp_a;
    RDMA_UNLOCK();
    return true;
}

int64_t spl_rdma_post_recv(int64_t qp_handle, int64_t wr_id,
                          int64_t mr_handle, int64_t offset, int64_t len) {
    if (offset < 0 || len < 0) return -EINVAL;
    RDMA_LOCK();
    if (qp_handle <= 0 || qp_handle >= RDMA_MAX_QPS || !g_qps[qp_handle].used ||
        mr_handle <= 0 || mr_handle >= RDMA_MAX_MRS || !g_mrs[mr_handle].used) {
        RDMA_UNLOCK();
        return -EINVAL;
    }
    rdma_qp_slot* qp = &g_qps[qp_handle];
    rdma_mr_slot* mr = &g_mrs[mr_handle];
    if (mr->pd_handle != qp->pd_handle || mr->len < 0 || offset > mr->len || len > mr->len - offset) {
        RDMA_UNLOCK();
        return -EINVAL;
    }

    if (qp->is_hardware) {
        rdma_pd_slot* p = &g_pds[qp->pd_handle];
        if (!p->ctx || !p->ctx->ops.post_recv) {
            RDMA_UNLOCK();
            return -ENOTSUP;
        }
        spl_ibv_sge sge = {
            .addr   = (uint64_t)(mr->addr + (uintptr_t)offset),
            .length = (uint32_t)len,
            .lkey   = mr->lkey
        };
        spl_ibv_recv_wr wr = {
            .wr_id   = (uint64_t)wr_id,
            .next    = NULL,
            .sg_list = &sge,
            .num_sge = 1
        };
        spl_ibv_recv_wr* bad = NULL;
        // TODO: [rdma][P2] rdma-hw: hardware post_recv path unverified without an HCA; see test/03_system/os/rdma_hardware_acceptance_spec.spl
        int rc = p->ctx->ops.post_recv(qp->hw_qp, &wr, &bad);
        RDMA_UNLOCK();
        return (rc == 0) ? 0 : -(int64_t)(rc > 0 ? rc : -rc);
    }

    if (qp->rx_tail - qp->rx_head >= qp->rx_cap) {
        RDMA_UNLOCK();
        return -EAGAIN;
    }
    qp->rx_ring[qp->rx_tail % qp->rx_cap] = (rdma_sw_rx_desc){
        .wr_id     = wr_id,
        .mr_handle = mr_handle,
        .offset    = offset,
        .len       = len
    };
    qp->rx_tail++;
    RDMA_UNLOCK();
    return 0;
}

int64_t spl_rdma_post_send(int64_t qp_handle, int64_t wr_id,
                          int64_t mr_handle, int64_t offset, int64_t len) {
    if (offset < 0 || len < 0) return -EINVAL;
    RDMA_LOCK();
    if (qp_handle <= 0 || qp_handle >= RDMA_MAX_QPS || !g_qps[qp_handle].used ||
        mr_handle <= 0 || mr_handle >= RDMA_MAX_MRS || !g_mrs[mr_handle].used) {
        RDMA_UNLOCK();
        return -EINVAL;
    }
    rdma_qp_slot* qp = &g_qps[qp_handle];
    rdma_mr_slot* mr = &g_mrs[mr_handle];
    if (mr->pd_handle != qp->pd_handle || mr->len < 0 || offset > mr->len || len > mr->len - offset) {
        RDMA_UNLOCK();
        return -EINVAL;
    }

    if (qp->is_hardware) {
        rdma_pd_slot* p = &g_pds[qp->pd_handle];
        if (!p->ctx || !p->ctx->ops.post_send) {
            RDMA_UNLOCK();
            return -ENOTSUP;
        }
        spl_ibv_sge sge = {
            .addr   = (uint64_t)(mr->addr + (uintptr_t)offset),
            .length = (uint32_t)len,
            .lkey   = mr->lkey
        };
        spl_ibv_send_wr wr;
        memset(&wr, 0, sizeof(wr));
        wr.wr_id      = (uint64_t)wr_id;
        wr.sg_list    = &sge;
        wr.num_sge    = 1;
        wr.opcode     = 2; /* IBV_WR_SEND */
        wr.send_flags = 2; /* IBV_SEND_SIGNALED */
        spl_ibv_send_wr* bad = NULL;
        // TODO: [rdma][P2] rdma-hw: only IBV_WR_SEND is posted; add RDMA_WRITE/READ opcodes and measure latency on a real HCA; see test/03_system/os/rdma_hardware_acceptance_spec.spl
        int rc = p->ctx->ops.post_send(qp->hw_qp, &wr, &bad);
        RDMA_UNLOCK();
        return (rc == 0) ? 0 : -(int64_t)(rc > 0 ? rc : -rc);
    }

    /* Software zero-copy ring loopback: deliver directly into peer's posted MR */
    rdma_qp_slot* dst_qp = (qp->peer_qp > 0 && qp->peer_qp < RDMA_MAX_QPS && g_qps[qp->peer_qp].used)
                               ? &g_qps[qp->peer_qp]
                               : qp;
    int64_t send_status = 0;
    if (dst_qp->rx_head < dst_qp->rx_tail) {
        rdma_sw_rx_desc rdesc = dst_qp->rx_ring[dst_qp->rx_head % dst_qp->rx_cap];
        dst_qp->rx_head++;
        if (rdesc.mr_handle > 0 && rdesc.mr_handle < RDMA_MAX_MRS && g_mrs[rdesc.mr_handle].used) {
            rdma_mr_slot* dst_mr = &g_mrs[rdesc.mr_handle];
            if (len <= rdesc.len && rdesc.offset >= 0 && dst_mr->len >= 0 &&
                rdesc.offset <= dst_mr->len && len <= dst_mr->len - rdesc.offset) {
                if (len > 0) {
                    const void* src_ptr = (const void*)(mr->addr + (uintptr_t)offset);
                    void* dst_ptr       = (void*)(dst_mr->addr + (uintptr_t)rdesc.offset);
                    if (src_ptr != dst_ptr) {
                        memcpy(dst_ptr, src_ptr, (size_t)len);
                    }
                }
                cq_push_sw_locked(&g_cqs[dst_qp->recv_cq], rdesc.wr_id, len, 0);
            } else {
                send_status = -EMSGSIZE;
                cq_push_sw_locked(&g_cqs[dst_qp->recv_cq], rdesc.wr_id, 0, -EMSGSIZE);
            }
        }
    }
    cq_push_sw_locked(&g_cqs[qp->send_cq], wr_id, (send_status == 0) ? len : 0, send_status);
    RDMA_UNLOCK();
    return 0;
}

int64_t spl_rdma_poll_cq(int64_t cq_handle, int64_t max_entries) {
    if (max_entries <= 0) return 0;
    if (max_entries > RDMA_POLL_SNAP_MAX) max_entries = RDMA_POLL_SNAP_MAX;

    RDMA_LOCK();
    if (cq_handle <= 0 || cq_handle >= RDMA_MAX_CQS || !g_cqs[cq_handle].used) {
        RDMA_UNLOCK();
        return -EINVAL;
    }
    rdma_cq_slot* cq = &g_cqs[cq_handle];
    cq->snap_count = 0;

    if (cq->is_hardware) {
        rdma_pd_slot* p = &g_pds[cq->pd_handle];
        if (!p->ctx || !p->ctx->ops.poll_cq) {
            RDMA_UNLOCK();
            return -ENOTSUP;
        }
        spl_ibv_wc wcs[RDMA_POLL_SNAP_MAX];
        int n = p->ctx->ops.poll_cq(cq->hw_cq, (int)max_entries, wcs);
        if (n < 0) {
            RDMA_UNLOCK();
            return -EIO;
        }
        for (int i = 0; i < n && i < RDMA_POLL_SNAP_MAX; i++) {
            cq->snap[i].wr_id    = (int64_t)wcs[i].wr_id;
            cq->snap[i].byte_len = (int64_t)wcs[i].byte_len;
            cq->snap[i].status   = (int64_t)wcs[i].status;
            cq->snap_count++;
        }
        int64_t out = cq->snap_count;
        RDMA_UNLOCK();
        return out;
    }

    while (cq->head < cq->tail && cq->snap_count < max_entries) {
        cq->snap[cq->snap_count++] = cq->ring[cq->head % cq->cap];
        cq->head++;
    }
    int64_t out = cq->snap_count;
    RDMA_UNLOCK();
    return out;
}

int64_t spl_rdma_poll_wr_id(int64_t cq_handle, int64_t index) {
    RDMA_LOCK();
    int64_t v = 0;
    if (cq_handle > 0 && cq_handle < RDMA_MAX_CQS && g_cqs[cq_handle].used &&
        index >= 0 && index < g_cqs[cq_handle].snap_count) {
        v = g_cqs[cq_handle].snap[index].wr_id;
    }
    RDMA_UNLOCK();
    return v;
}

int64_t spl_rdma_poll_byte_len(int64_t cq_handle, int64_t index) {
    RDMA_LOCK();
    int64_t v = 0;
    if (cq_handle > 0 && cq_handle < RDMA_MAX_CQS && g_cqs[cq_handle].used &&
        index >= 0 && index < g_cqs[cq_handle].snap_count) {
        v = g_cqs[cq_handle].snap[index].byte_len;
    }
    RDMA_UNLOCK();
    return v;
}

int64_t spl_rdma_poll_status(int64_t cq_handle, int64_t index) {
    RDMA_LOCK();
    int64_t v = -EINVAL;
    if (cq_handle > 0 && cq_handle < RDMA_MAX_CQS && g_cqs[cq_handle].used &&
        index >= 0 && index < g_cqs[cq_handle].snap_count) {
        v = g_cqs[cq_handle].snap[index].status;
    }
    RDMA_UNLOCK();
    return v;
}

#endif /* SPL_RDMA_VERBS_IMPL_H */
