/* Runtime-owned synchronous process capsule used by the registered language
 * ABI. Focused C selfchecks cover provider and receipt failure paths; deployed
 * qualification still requires source-matched Stage2/native facade evidence. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "runtime.h"
#include "runtime_nonnull.h"

/* The `*_value` wrappers answer the Simple facade's `-> (text, text, [i64])`.
 * Native codegen destructures that result with rt_tuple_get, which requires a
 * REGISTERED tuple (an RtCoreArray carrying the TUPLE flag, see rt_tuple_new in
 * runtime_native.c). Until 2026-10-20 every branch below returned a raw
 * rt_alloc'd 3-word block instead: rt_core_as_array refused it, each element
 * read answered nil, the facade saw `fields.len() != 30`, and the self-hosted
 * test runner reported every spawn as `Resource limit exceeded
 * (infrastructure)` while the interpreter twin (a real tuple) passed. The
 * returned pointer is the tuple HANDLE, never to be freed with rt_free. */
#ifndef RT_PROCESS_OWNED_CORE_ONLY
static int64_t* owned_tuple3_value(int64_t stdout_value, int64_t stderr_value, SplArray* fields) {
    int64_t handle = rt_tuple_new(3);
    if (!rt_tuple_set(handle, 0, stdout_value) ||
        !rt_tuple_set(handle, 1, stderr_value) ||
        !rt_tuple_set(handle, 2, (int64_t)(uintptr_t)fields)) {
        rt_array_free((SplArray*)(uintptr_t)handle); /* no-op on a nil handle */
        return NULL;
    }
    return (int64_t*)(uintptr_t)handle;
}
#endif

/* Every value this file releases via rt_free_deep is an rt_string_new result
 * (stdout/stderr capture strings on the error-cleanup paths), so a plain
 * rt_string_free is semantically exact. The general rt_free_deep lives in
 * runtime_native.c, which the Rust seed runtime crate deliberately does NOT
 * compile (duplicate rt_host_gpu_* symbols — see compiler_rust/runtime/build.rs).
 * The seed build defines SIMPLE_RUNTIME_PROCESS_OWNED_STRING_FREE to swap in
 * rt_string_free (implemented in Rust there); the native product build keeps
 * the real rt_free_deep. Mirrors the SIMPLE_RUNTIME_AUDIO_STUB_SPLARRAY
 * precedent in that build.rs. */
#ifdef SIMPLE_RUNTIME_PROCESS_OWNED_STRING_FREE
#define RT_OWNED_FREE_VALUE(v) rt_string_free(v)
#else
#define RT_OWNED_FREE_VALUE(v) rt_free_deep(v)
#endif

#include <errno.h>
#include <string.h>

static _Thread_local int rt_owned_v2_has_pending_limits = 0;
static _Thread_local RtOwnedProcessLimitsV2 rt_owned_v2_pending_limits;
static _Thread_local int rt_owned_v2_has_last_observation = 0;
static _Thread_local RtOwnedProcessObservationV2 rt_owned_v2_last_observation;

int64_t rt_process_owned_v2_set_pending_limits(int64_t max_process_memory_bytes,
                                                 int64_t max_job_memory_bytes,
                                                 int64_t max_active_processes,
                                                 int64_t max_cpu_ms,
                                                 int64_t cancel_after_ms) {
    rt_owned_v2_has_last_observation = 0;
    if (max_process_memory_bytes < 0 || max_job_memory_bytes < 0 ||
        max_active_processes < 0 || max_cpu_ms < 0 || cancel_after_ms < 0) {
        rt_owned_v2_has_pending_limits = 0;
        return -EINVAL;
    }
    memset(&rt_owned_v2_pending_limits, 0, sizeof(rt_owned_v2_pending_limits));
    rt_owned_v2_pending_limits.version = RT_OWNED_PROCESS_LIMITS_VERSION;
    rt_owned_v2_pending_limits.max_process_memory_bytes = max_process_memory_bytes;
    rt_owned_v2_pending_limits.max_job_memory_bytes = max_job_memory_bytes;
    rt_owned_v2_pending_limits.max_active_processes = max_active_processes;
    rt_owned_v2_pending_limits.max_cpu_ms = max_cpu_ms;
    rt_owned_v2_pending_limits.cancel_after_ms = cancel_after_ms;
    rt_owned_v2_has_pending_limits = 1;
    return 0;
}

static int rt_owned_v2_take_pending_limits(RtOwnedProcessLimitsV2* out_limits) {
    if (!rt_owned_v2_has_pending_limits) return 0;
    *out_limits = rt_owned_v2_pending_limits;
    rt_owned_v2_has_pending_limits = 0;
    return 1;
}

static void rt_owned_v2_store_last(const RtOwnedProcessObservationV2* obs) {
    if (!obs) return;
    rt_owned_v2_last_observation = *obs;
    rt_owned_v2_has_last_observation = 1;
}

static void rt_owned_v2_copy_to_v1(const RtOwnedProcessObservationV2* v2,
                                    RtOwnedProcessObservationV1* v1) {
    if (!v2 || !v1) return;
    memset(v1, 0, sizeof(*v1));
    v1->version = RT_OWNED_PROCESS_OBSERVATION_VERSION;
    v1->evidence_flags = v2->evidence_flags;
    v1->user_cpu_ms = v2->user_cpu_ms;
    v1->system_cpu_ms = v2->system_cpu_ms;
    v1->peak_direct_child_rss_bytes = v2->peak_direct_child_rss_bytes;
    v1->peak_tree_charge_bytes = v2->peak_tree_charge_bytes;
    v1->io_read_bytes = v2->io_read_bytes;
    v1->io_write_bytes = v2->io_write_bytes;
    v1->pids_peak = v2->pids_peak;
    v1->termination_signal = v2->termination_signal;
    v1->runtime_error = v2->runtime_error;
}

#ifndef RT_PROCESS_OWNED_CORE_ONLY
SplArray* rt_process_owned_v2_last_receipt_value(void) {
    SplArray* fields = rt_array_new(15);
    if (!fields) return SIMPLE_RT_NONNULL("rt_process_owned_v2_last_receipt_value", NULL);
    RtOwnedProcessObservationV2 obs;
    if (rt_owned_v2_has_last_observation) {
        obs = rt_owned_v2_last_observation;
    } else {
        memset(&obs, 0, sizeof(obs));
        obs.version = RT_OWNED_PROCESS_OBSERVATION_V2_VERSION;
        obs.runtime_error = ENOENT;
    }
    const int64_t values[15] = {
        (int64_t)obs.version,
        (int64_t)obs.evidence_flags,
        obs.user_cpu_ms,
        obs.system_cpu_ms,
        obs.peak_direct_child_rss_bytes,
        obs.peak_tree_charge_bytes,
        obs.io_read_bytes,
        obs.io_write_bytes,
        obs.pids_peak,
        obs.termination_signal,
        (int64_t)obs.runtime_error,
        (int64_t)obs.limit_violations,
        obs.total_processes,
        obs.active_processes_at_exit,
        (int64_t)obs.applied_limits_mask,
    };
    for (int i = 0; i < 15; i++) {
        if (!rt_array_push(fields, rt_value_int(values[i]))) {
            rt_array_free(fields);
            return SIMPLE_RT_NONNULL("rt_process_owned_v2_last_receipt_value", NULL);
        }
    }
    return SIMPLE_RT_NONNULL("rt_process_owned_v2_last_receipt_value", fields);
}

static int rt_owned_v2_decode_limits_array(SplArray* limits_arr, RtOwnedProcessLimitsV2* out_limits) {
    memset(out_limits, 0, sizeof(*out_limits));
    out_limits->version = RT_OWNED_PROCESS_LIMITS_VERSION;
    if (!limits_arr) return 1;
    int64_t n = rt_array_len(limits_arr);
    if (n < 0) return 0;
    if (n >= 1) {
        int64_t ver = rt_value_as_int(rt_array_get(limits_arr, 0));
        if (ver != RT_OWNED_PROCESS_LIMITS_VERSION && ver != 0) return 0;
    }
    if (n >= 2) out_limits->max_process_memory_bytes = rt_value_as_int(rt_array_get(limits_arr, 1));
    if (n >= 3) out_limits->max_job_memory_bytes = rt_value_as_int(rt_array_get(limits_arr, 2));
    if (n >= 4) out_limits->max_active_processes = rt_value_as_int(rt_array_get(limits_arr, 3));
    if (n >= 5) out_limits->max_cpu_ms = rt_value_as_int(rt_array_get(limits_arr, 4));
    if (n >= 6) out_limits->max_fds = rt_value_as_int(rt_array_get(limits_arr, 5));
    if (n >= 7) out_limits->cancel_after_ms = rt_value_as_int(rt_array_get(limits_arr, 6));
    if (out_limits->max_process_memory_bytes < 0 || out_limits->max_job_memory_bytes < 0 ||
        out_limits->max_active_processes < 0 || out_limits->max_cpu_ms < 0 ||
        out_limits->max_fds < 0 || out_limits->cancel_after_ms < 0) return 0;
    return 1;
}
#endif

/* Darwin compiles the POSIX owner below for V4, V2, and sync bounded
 * observation families (`RT_OWNED_DARWIN_V4`). V3 opaque/input families keep
 * their explicit ENOTSUP answer on Darwin. */
#if defined(__APPLE__) && !defined(_WIN32)
#define RT_OWNED_DARWIN_V4 1
#endif

#if !defined(_WIN32) && (defined(__unix__) || defined(__APPLE__))

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include "runtime_process_submission_admission_v5.h"
#include "runtime_capture_splice_private.h"
#include <unistd.h>
#ifdef __linux__
#include <dirent.h>
#include <ctype.h>
#include <sys/ptrace.h>
#include <sys/syscall.h>
#endif
#ifdef RT_OWNED_DARWIN_V4
#include <CommonCrypto/CommonDigest.h>
#include <crt_externs.h>
#include <libproc.h>
#include <spawn.h>
#include <sys/clonefile.h>
#include <sys/proc_info.h>
#include <sys/sysctl.h>
#else
extern char** environ;
#endif
#if defined(__GNUC__) || defined(__clang__)
#define RT_OWNED_MAYBE_UNUSED __attribute__((unused))
#else
#define RT_OWNED_MAYBE_UNUSED
#endif
#ifdef RT_OWNED_DARWIN_V4
static uint64_t owned_darwin_pin_retain(int fd, char *const *environment);
static void owned_darwin_pin_release(uint64_t ref);
#endif

#define RT_OWNED_PROCESS_SLOTS 16
#define RT_OWNED_TERM_GRACE_MS 100
#define RT_OWNED_POST_REAP_DRAIN_MS 100
#define RT_OWNED_DRAIN_QUANTUM (64U * 1024U)
#define RT_OWNED_ABI_MAX_TIMEOUT_MS 3600000
#define RT_OWNED_ABI_MAX_OUTPUT_BYTES (16U * 1024U * 1024U)

/* Host allocator hooks are used on every POSIX host (FreeBSD included). */
#ifndef RT_OWNED_HOST_MALLOC
#define RT_OWNED_HOST_MALLOC malloc
#define RT_OWNED_HOST_CALLOC calloc
#define RT_OWNED_HOST_FREE free
#endif
#if defined(__linux__) || defined(RT_OWNED_DARWIN_V4)
typedef struct RtOwnedTreeSample {
    int64_t charge_bytes;
    int64_t io_read_bytes;
    int64_t io_write_bytes;
    int64_t pids;
} RtOwnedTreeSample;
#endif

#ifdef __linux__
static int64_t owned_proc_counter(pid_t member, const char* file, const char* key,
                                  uint64_t multiplier) {
    char path[96];
    int path_len = snprintf(path, sizeof(path), "/proc/%ld/%s", (long)member, file);
    if (path_len <= 0 || (size_t)path_len >= sizeof(path)) return 0;
    FILE* stream = fopen(path, "r");
    if (!stream) return 0;
    char line[256];
    int64_t value = 0;
    size_t key_len = strlen(key);
    while (fgets(line, sizeof(line), stream)) {
        if (strncmp(line, key, key_len) == 0) {
            unsigned long long parsed = 0;
            if (sscanf(line + key_len, "%llu", &parsed) == 1 &&
                multiplier > 0 && parsed <= (unsigned long long)INT64_MAX / multiplier)
                value = (int64_t)(parsed * multiplier);
            break;
        }
    }
    fclose(stream);
    return value;
}

static RtOwnedTreeSample owned_sample_process_group(pid_t pgid) {
    RtOwnedTreeSample sample = {0, 0, 0, 0};
    DIR* proc = opendir("/proc");
    if (!proc) return sample;
    struct dirent* entry;
    while ((entry = readdir(proc)) != NULL) {
        if (!isdigit((unsigned char)entry->d_name[0])) continue;
        char* end = NULL;
        long raw_pid = strtol(entry->d_name, &end, 10);
        if (!end || *end != '\0' || raw_pid <= 0 || raw_pid > INT_MAX) continue;
        pid_t member = (pid_t)raw_pid;
        if (getpgid(member) != pgid) continue;
        sample.pids++;
        sample.charge_bytes += owned_proc_counter(member, "status", "VmRSS:", 1024);
        sample.io_read_bytes += owned_proc_counter(member, "io", "read_bytes:", 1);
        sample.io_write_bytes += owned_proc_counter(member, "io", "write_bytes:", 1);
    }
    closedir(proc);
    return sample;
}
#elif defined(RT_OWNED_DARWIN_V4)
static int64_t owned_saturating_add_u64(int64_t acc, uint64_t delta) {
    if (acc < 0) acc = 0;
    uint64_t room = (uint64_t)(INT64_MAX - acc);
    return delta > room ? INT64_MAX : acc + (int64_t)delta;
}

static RtOwnedTreeSample owned_sample_process_group(pid_t pgid) {
    RtOwnedTreeSample sample = {0, 0, 0, 0};
    if (pgid <= 0) return sample;
    int mib[4] = {CTL_KERN, KERN_PROC, KERN_PROC_PGRP, pgid};
    struct kinfo_proc* processes = NULL;
    size_t bytes = 0;
    for (int attempt = 0; attempt < 3; attempt++) {
        size_t need = 0;
        if (sysctl(mib, 4, NULL, &need, NULL, 0) != 0) return sample;
        if (need == 0) return sample;
        if (need > 16U * 1024U * 1024U) return sample;
        size_t capacity = need + 32U * sizeof(struct kinfo_proc);
        processes = (struct kinfo_proc*)RT_OWNED_HOST_MALLOC(capacity);
        if (!processes) return sample;
        bytes = capacity;
        if (sysctl(mib, 4, processes, &bytes, NULL, 0) == 0) break;
        int error = errno;
        RT_OWNED_HOST_FREE(processes);
        processes = NULL;
        if (error != ENOMEM) return sample;
    }
    if (!processes || bytes % sizeof(*processes) != 0) {
        RT_OWNED_HOST_FREE(processes);
        return sample;
    }
    size_t count = bytes / sizeof(*processes);
    for (size_t i = 0; i < count; i++) {
        pid_t member = processes[i].kp_proc.p_pid;
        if (member <= 0 || processes[i].kp_proc.p_stat == SZOMB) continue;
        sample.pids++;
        struct proc_taskinfo ti;
        memset(&ti, 0, sizeof(ti));
        int ti_ok = proc_pidinfo(member, PROC_PIDTASKINFO, 0, &ti, (int)sizeof(ti)) == (int)sizeof(ti);
        uint64_t mem_bytes = ti_ok ? (uint64_t)ti.pti_resident_size : 0;
        struct rusage_info_v2 ri;
        memset(&ri, 0, sizeof(ri));
        if (proc_pid_rusage(member, RUSAGE_INFO_V2, (rusage_info_t*)&ri) == 0) {
            if ((uint64_t)ri.ri_phys_footprint > mem_bytes) {
                mem_bytes = (uint64_t)ri.ri_phys_footprint;
            }
            sample.io_read_bytes = owned_saturating_add_u64(sample.io_read_bytes, ri.ri_diskio_bytesread);
            sample.io_write_bytes = owned_saturating_add_u64(sample.io_write_bytes, ri.ri_diskio_byteswritten);
        }
        if (mem_bytes > 0) {
            sample.charge_bytes = owned_saturating_add_u64(sample.charge_bytes, mem_bytes);
        }
    }
    RT_OWNED_HOST_FREE(processes);
    return sample;
}
#endif

/* Output is owned by the lease, never by a transient poll caller.  A single
 * bounded record array preserves the interleaving source while separate read
 * cursors let stdout/stderr consumers drain their own stream exactly once. */
typedef struct RtOwnedCapturedByte {
    unsigned char byte;
    unsigned char stream; /* 0 stdout, 1 stderr */
} RtOwnedCapturedByte;

#ifndef RT_OWNED_TOKEN_FILL
#if defined(__linux__) && defined(SYS_getrandom)
#define RT_OWNED_TOKEN_FILL(dst, len) syscall(SYS_getrandom, (dst), (len), 0)
#elif defined(__APPLE__)
#define RT_OWNED_TOKEN_FILL(dst, len) (arc4random_buf((dst), (len)), (ssize_t)(len))
#endif
#endif
#ifndef RT_OWNED_SIGNAL_GROUP
#define RT_OWNED_SIGNAL_GROUP(pid, pgid, pidfd, sig) owned_signal_group((pid), (pgid), (pidfd), (sig))
#endif

typedef struct RtOwnedSlot {
    pid_t pid;
    pid_t pgid;
    int pidfd;
    uint64_t start_identity;
    uint64_t generation;
    int cancel_requested;
    uint64_t token_high;
    uint64_t token_low;
    int state; /* 0 free, 1 live, 2 terminal */
    int out_fd;
    int err_fd;
    int out_open;
    int err_open;
    int in_fd;
    int in_open;
    uint8_t* input;
    uint64_t input_len;
    uint64_t input_written;
    uint8_t input_sha256[32];
    int input_contract_v3;
    int64_t started_ms;
    int64_t finished_ms;
    int64_t request_started_ns;
    int64_t prepared_ns;
    int64_t process_started_ns;
    int64_t exec_confirmed_ns;
    /* V6 only: native-owned unresolved ptrace launch, never exposed as V4. */
    int launch_exec_fd, launch_phase, launch_failure, launch_failure_class;
    int launch_error_count; uint8_t launch_error_bytes[sizeof(int)];
    int64_t launch_confirm_deadline_ns, launch_event_ns;
    int64_t leader_waited_ns;
    int64_t tree_empty_ns;
    int64_t execution_deadline_ns;
    int64_t kill_deadline_ns;
    int64_t cleanup_deadline_ns;
    int64_t unlimited_term_grace_ns;
    int64_t unlimited_cleanup_budget_ns;
    int64_t timeout_ms;
    int64_t term_grace_ms;
    int64_t term_at_ms;
    int64_t drain_deadline_ms;
    int status;
    int output_incomplete;
    int stdout_read_error;
    int stderr_read_error;
    int stdout_deadline_closed;
    int stderr_deadline_closed;
    uint64_t output_limit;
    uint64_t stdout_limit;
    uint64_t stderr_limit;
    uint64_t stdout_seen;
    uint64_t stderr_seen;
    uint64_t stdout_kept;
    uint64_t stderr_kept;
    uint64_t stdout_delivered;
    uint64_t stderr_delivered;
    uint64_t eintr_retries;
    uint64_t stdout_scan;
    uint64_t stderr_scan;
    uint64_t retained_count;
    RtOwnedCapturedByte* retained;
    int stdout_truncated;
    int stderr_truncated;
    int timed_out;
    int term_sent;
    int kill_sent;
    int term_attempted;
    int kill_attempted;
    int identity_revalidated;
    int reaped;
    int clock_failed;
    int runtime_error;
    struct rusage child_usage;
    int child_usage_available;
    int64_t next_tree_sample_ms;
    uint32_t sample_evidence_flags;
    int64_t sample_peak_tree_charge_bytes;
    int64_t sample_io_read_bytes;
    int64_t sample_io_write_bytes;
    int64_t sample_pids_peak;
    int retired;
    int op_refs;
    int collecting;
    /* V4 ProcessGroup policy (Darwin only): the leader is reaped only after a
     * zero-live sample of its still-pinned process group. */
    int group_retire;
    int group_incomplete;    /* cleanup deadline passed with live members */
    int group_sample_error;  /* transient sampling error owned by retirement */
    uint64_t darwin_pin_ref; /* executable snapshot kept alive for this child */
    pthread_mutex_t* state_lock;
} RtOwnedSlot;

#include "runtime_process_owned_sha256_private.h"

typedef struct RtOwnedCleanup {
    uint32_t slot;
    uint64_t generation;
    pid_t pid;
    pid_t pgid;
    int pidfd;
    int out_fd;
    int err_fd;
    int reserved;
    int reaped;
} RtOwnedCleanup;

static RtOwnedSlot rt_owned_slots[RT_OWNED_PROCESS_SLOTS];
static pthread_mutex_t rt_owned_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t rt_owned_state_locks[RT_OWNED_PROCESS_SLOTS];
static pthread_once_t rt_owned_state_once = PTHREAD_ONCE_INIT;
#if defined(RT_PROCESS_OWNED_TESTING) || defined(RT_PROCESS_OWNED_CORE_ONLY)
static int rt_owned_test_collision_count;
static RtOwnedProcessTokenV2 rt_owned_test_collision_token;
static int rt_owned_test_signal_fail_count;
static int rt_owned_test_read_fail_count;
void rt_process_owned_test_force_collision(RtOwnedProcessTokenV2 token, int count) {
    rt_owned_test_collision_token = token; rt_owned_test_collision_count = count;
}
void rt_process_owned_test_force_signal_failure(int count) { rt_owned_test_signal_fail_count = count; }
void rt_process_owned_test_force_read_failure(int count) { rt_owned_test_read_fail_count = count; }
#endif
#ifdef RT_PROCESS_OBSERVATION_V4_TESTING
static _Thread_local int pov4_test_exec_failure_count;
static _Thread_local int pov4_test_exec_failure_errno = EIO;
static _Thread_local int pov4_test_signal_gone_count;
static _Thread_local int pov4_test_reconcile_eintr_count;
void rt_process_observation_v4_test_force_exec_failure(int error, int count) {
    pov4_test_exec_failure_errno = error > 0 ? error : EIO;
    pov4_test_exec_failure_count = count > 0 ? count : 0;
}
void rt_process_observation_v4_test_force_signal_gone(int count) {
    pov4_test_signal_gone_count = count > 0 ? count : 0;
}
void rt_process_observation_v4_test_force_reconcile_eintr(int count) {
    pov4_test_reconcile_eintr_count = count > 0 ? count : 0;
}
#endif

static void owned_state_locks_init(void) {
    for (uint32_t i = 0; i < RT_OWNED_PROCESS_SLOTS; i++)
        (void)pthread_mutex_init(&rt_owned_state_locks[i], NULL);
}

/* Saturating seconds*per_sec + nsec/nsec_div; per_sec/nsec_div select ms or ns. */
static int64_t owned_timespec_scaled(const struct timespec* ts, int64_t per_sec,
                                     int64_t nsec_div) {
    if (ts->tv_sec > INT64_MAX / per_sec) return INT64_MAX;
    return (int64_t)ts->tv_sec * per_sec + ts->tv_nsec / nsec_div;
}

static int64_t owned_now_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return -1;
    return owned_timespec_scaled(&ts, 1000, 1000000);
}

static int64_t owned_now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return -1;
    return owned_timespec_scaled(&ts, 1000000000LL, 1);
}

static int64_t owned_clock_resolution_ns(clockid_t clock_id) {
    struct timespec ts;
    if (clock_getres(clock_id, &ts) != 0 || ts.tv_sec < 0 || ts.tv_nsec < 0)
        return -1;
    return owned_timespec_scaled(&ts, 1000000000LL, 1);
}

RT_OWNED_MAYBE_UNUSED static int owned_deadline_reached_ns(int64_t deadline_ns) {
    int64_t now = owned_now_ns();
    return now < 0 || now >= deadline_ns;
}

/* Zero disables useful-work expiry, not owned teardown. Arm cleanup once,
 * on cancellation or reap; repeated polls/cancellation never extend it. */
static void owned_arm_unlimited_cleanup(RtOwnedSlot* slot, int64_t now_ns,
                                         int cancelling) {
    if (slot->request_started_ns < 0 || slot->execution_deadline_ns != 0 ||
        slot->kill_deadline_ns != 0) return;
    if (now_ns < 0) { slot->clock_failed = 1; return; }
    int64_t grace = cancelling ? slot->unlimited_term_grace_ns : 0;
    slot->kill_deadline_ns = now_ns > INT64_MAX - grace
        ? INT64_MAX : now_ns + grace;
    slot->cleanup_deadline_ns = slot->kill_deadline_ns > INT64_MAX - slot->unlimited_cleanup_budget_ns
        ? INT64_MAX : slot->kill_deadline_ns + slot->unlimited_cleanup_budget_ns;
}

static uint64_t owned_add_sat(uint64_t a, uint64_t b) {
    return UINT64_MAX - a < b ? UINT64_MAX : a + b;
}

RT_OWNED_MAYBE_UNUSED static int64_t owned_timeval_ms(struct timeval value) {
    if (value.tv_sec > INT64_MAX / 1000) return INT64_MAX;
    return (int64_t)value.tv_sec * 1000 + value.tv_usec / 1000;
}

static int64_t owned_direct_child_rss_bytes(const struct rusage* usage) {
#if defined(__APPLE__)
    return usage->ru_maxrss < 0 ? 0 : (int64_t)usage->ru_maxrss;
#else
    if (usage->ru_maxrss <= 0) return 0;
    if ((uint64_t)usage->ru_maxrss > (uint64_t)INT64_MAX / 1024U) return INT64_MAX;
    return (int64_t)usage->ru_maxrss * 1024;
#endif
}

/* Birth identity for the pid-reuse guard. The per-OS arms are owned by
 * rt_proc_start_time (runtime_process_tree.c), shared with
 * rt_process_start_identity in runtime_process.c. 0 means "cannot verify". */
static uint64_t owned_start_identity(pid_t pid) {
    int64_t identity = rt_proc_start_time((int64_t)pid);
    return identity > 0 ? (uint64_t)identity : 0;
}

RT_OWNED_MAYBE_UNUSED static int owned_pidfd_open(pid_t pid) {
#if defined(__linux__) && defined(SYS_pidfd_open)
    return (int)syscall(SYS_pidfd_open, pid, 0);
#else
    (void)pid;
    errno = ENOTSUP;
    return -1;
#endif
}

static int owned_pipe_cloexec(int fds[2]) {
#if defined(__linux__) && defined(SYS_pipe2)
    if (syscall(SYS_pipe2, fds, O_CLOEXEC) != 0) return -1;
#else
    if (pipe(fds) != 0) return -1;
    if (fcntl(fds[0], F_SETFD, FD_CLOEXEC) != 0 ||
        fcntl(fds[1], F_SETFD, FD_CLOEXEC) != 0) {
        int saved = errno;
        close(fds[0]); close(fds[1]);
        fds[0] = -1; fds[1] = -1;
        errno = saved;
        return -1;
    }
#endif
    for (int i = 0; i < 2; i++) {
        if (fds[i] <= STDERR_FILENO) {
            int moved = fcntl(fds[i], F_DUPFD_CLOEXEC, STDERR_FILENO + 1);
            if (moved < 0) {
                int saved = errno;
                close(fds[0]); close(fds[1]);
                fds[0] = -1; fds[1] = -1; errno = saved; return -1;
            }
            close(fds[i]); fds[i] = moved;
        }
    }
    return 0;
}

RT_OWNED_MAYBE_UNUSED static int owned_child_close_inherited_except2(int keep_a, int keep_b) {
#if defined(__linux__) && defined(SYS_close_range)
    int low = keep_a < keep_b ? keep_a : keep_b;
    int high = keep_a < keep_b ? keep_b : keep_a;
    if (low > STDERR_FILENO + 1 &&
        syscall(SYS_close_range, (unsigned int)(STDERR_FILENO + 1),
                (unsigned int)low - 1U, 0U) != 0) return 0;
    if (high > low + 1 &&
        syscall(SYS_close_range, (unsigned int)low + 1U,
                (unsigned int)high - 1U, 0U) != 0) return 0;
    if (syscall(SYS_close_range, (unsigned int)high + 1U, ~0U, 0U) != 0)
        return 0;
    return 1;
#else
    (void)keep_a; (void)keep_b;
    return 0;
#endif
}

RT_OWNED_MAYBE_UNUSED static void owned_child_exec_failed(int error_fd, int error) {
    ssize_t written;
    do written = write(error_fd, &error, sizeof(error));
    while (written < 0 && errno == EINTR);
    (void)written;
    _exit(127);
}

RT_OWNED_MAYBE_UNUSED static int owned_pidfd_live(int pidfd) {
    struct pollfd pfd = {pidfd, POLLIN, 0};
    int rc;
    do rc = poll(&pfd, 1, 0); while (rc < 0 && errno == EINTR);
    return rc == 0;
}

RT_OWNED_MAYBE_UNUSED static int owned_pidfd_valid(int pidfd) {
    int rc;
    do rc = fcntl(pidfd, F_GETFD); while (rc < 0 && errno == EINTR);
    return rc >= 0;
}

static int owned_reserve(uint32_t* index, uint64_t* generation) {
    (void)pthread_once(&rt_owned_state_once, owned_state_locks_init);
    if (pthread_mutex_lock(&rt_owned_lock) != 0) return 0;
    for (uint32_t i = 0; i < RT_OWNED_PROCESS_SLOTS; i++) {
        if (rt_owned_slots[i].pid == 0 && !rt_owned_slots[i].retired) {
            uint64_t next = rt_owned_slots[i].generation + 1;
            if (next == 0) { rt_owned_slots[i].retired = 1; continue; }
            rt_owned_slots[i].pid = -1;
            rt_owned_slots[i].pidfd = -1;
            rt_owned_slots[i].launch_exec_fd = -1;
            rt_owned_slots[i].launch_phase = 0;
            rt_owned_slots[i].generation = next;
            rt_owned_slots[i].state_lock = &rt_owned_state_locks[i];
            *index = i;
            *generation = rt_owned_slots[i].generation;
            pthread_mutex_unlock(&rt_owned_lock);
            return 1;
        }
    }
    pthread_mutex_unlock(&rt_owned_lock);
    return 0;
}

static void owned_release(uint32_t index, uint64_t generation) {
    if (pthread_mutex_lock(&rt_owned_lock) != 0) return;
    if (index < RT_OWNED_PROCESS_SLOTS && rt_owned_slots[index].generation == generation) {
        uint64_t keep_generation = rt_owned_slots[index].generation;
        int keep_retired = rt_owned_slots[index].retired;
        pthread_mutex_t* keep_lock = rt_owned_slots[index].state_lock;
        memset(&rt_owned_slots[index], 0, sizeof(rt_owned_slots[index]));
        rt_owned_slots[index].generation = keep_generation;
        rt_owned_slots[index].retired = keep_retired;
        rt_owned_slots[index].state_lock = keep_lock;
    }
    pthread_mutex_unlock(&rt_owned_lock);
}

/* A live pidfd pins the leader PID, so the process-group id cannot be reused
 * between this validation and kill(-pgid).  Platforms without pidfds fail
 * closed rather than relying on a racy /proc identity check. */
static int owned_signal_group(pid_t pid, pid_t pgid, int pidfd, int sig) {
#ifdef __linux__
    if (pid <= 0 || pgid != pid || pidfd < 0 || !owned_pidfd_live(pidfd)) {
        errno = ESTALE;
        return 0;
    }
    if (getpgid(pid) != pgid) { errno = ESTALE; return 0; }
    if (kill(-pgid, sig) == 0 || errno == ESRCH) return 1;
    return 0;
#elif defined(RT_OWNED_DARWIN_V4)
    (void)pidfd;
    if (pid <= 0 || pgid != pid || getpgid(pid) != pgid) {
        errno = ESTALE;
        return 0;
    }
    if (kill(pid, 0) != 0 && errno != EPERM) {
        errno = ESTALE;
        return 0;
    }
    if (kill(-pgid, sig) == 0 || errno == ESRCH || (sig == SIGKILL && errno == EPERM)) return 1;
    return 0;
#else
    (void)pid; (void)pgid; (void)pidfd; (void)sig; errno = ENOTSUP; return 0;
#endif
}

/* Internal callers retain an unreaped direct child.  That zombie pins both its
 * PID and the process-group id even after the pidfd becomes readable, so group
 * cleanup remains safe until waitpid consumes the leader. */
static int owned_signal_group_pinned(pid_t pid, pid_t pgid, int pidfd, int sig) {
#ifdef RT_OWNED_DARWIN_V4
    (void)pidfd;
    if (pid <= 0 || pgid != pid) {
        errno = ESTALE;
        return 0;
    }
    if (kill(-pgid, sig) == 0 || errno == ESRCH || (sig == SIGKILL && errno == EPERM)) return 1;
    return 0;
#else
    if (pid <= 0 || pgid != pid || pidfd < 0 || !owned_pidfd_valid(pidfd)) {
        errno = ESTALE;
        return 0;
    }
    if (kill(-pgid, sig) == 0 || errno == ESRCH) return 1;
    return 0;
#endif
}

RT_OWNED_MAYBE_UNUSED static int owned_signal_leader_pinned(pid_t pid, int pidfd, int sig) {
#ifdef __linux__
    if (pid <= 0 || pidfd < 0 || !owned_pidfd_valid(pidfd)) {
        errno = ESTALE; return 0;
    }
#ifdef SYS_pidfd_send_signal
    if (syscall(SYS_pidfd_send_signal, pidfd, sig, NULL, 0) == 0 || errno == ESRCH)
        return 1;
#else
    (void)sig; errno = ENOTSUP;
#endif
#else
    (void)pid; (void)pidfd; (void)sig; errno = ENOTSUP;
#endif
    return 0;
}

bool rt_process_owned_cancel(uint64_t requested_slot, uint64_t requested_generation,
                             int64_t requested_pid, uint64_t identity,
                             RtOwnedProcessCancelReceipt* receipt) {
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_CANCEL_RECEIPT_VERSION;
    receipt->slot = requested_slot;
    receipt->generation = requested_generation;
    receipt->pid = requested_pid;
    receipt->start_identity = identity;
    receipt->runtime_error = ESTALE;
    if (requested_pid <= 0 || identity == 0 || requested_slot >= RT_OWNED_PROCESS_SLOTS ||
        requested_generation == 0) return false;
    int pidfd = -1;
    if (pthread_mutex_lock(&rt_owned_lock) != 0) return false;
    RtOwnedSlot* slot = &rt_owned_slots[requested_slot];
    int matched = slot->state == 0 && slot->pid == (pid_t)requested_pid &&
                  slot->generation == requested_generation &&
                  slot->start_identity == identity;
    if (matched) {
        pidfd = slot->pidfd;
    }
#ifdef RT_OWNED_DARWIN_V4
    (void)pidfd;
    int ok = matched;
#else
    int ok = matched && pidfd >= 0;
#endif
    if (ok) {
        slot->cancel_requested = 1;
        receipt->accepted = 1;
        receipt->runtime_error = 0;
    }
    pthread_mutex_unlock(&rt_owned_lock);
    return ok != 0;
}

bool rt_process_owned_terminate(int64_t requested_pid, uint64_t identity) {
    /* A raw PID/identity pair is never sufficient authorization. */
    (void)requested_pid;
    (void)identity;
    return false;
}

bool rt_process_owned_cancel_value(uint64_t slot, uint64_t generation,
                                   int64_t pid, uint64_t identity) {
    RtOwnedProcessCancelReceipt receipt;
    return rt_process_owned_cancel(slot, generation, pid, identity, &receipt);
}

static int owned_set_nonblocking(int fd) {
    int flags;
    do flags = fcntl(fd, F_GETFL); while (flags < 0 && errno == EINTR);
    if (flags < 0) return 0;
    int rc;
    do rc = fcntl(fd, F_SETFL, flags | O_NONBLOCK); while (rc < 0 && errno == EINTR);
    return rc == 0;
}

typedef struct RtOwnedStreamCapture {
    char* dst;
    uint64_t capacity;
    uint64_t limit;
    size_t head_limit;
    size_t tail_limit;
    size_t head_len;
    size_t tail_start;
    size_t tail_len;
    uint64_t seen;
    uint64_t kept;
    int32_t truncated;
    int keep_head_tail;
    int open;
} RtOwnedStreamCapture;

RT_OWNED_MAYBE_UNUSED static void owned_capture_init(RtOwnedStreamCapture* cap, char* dst,
                                                     uint64_t capacity, uint64_t limit) {
    memset(cap, 0, sizeof(*cap));
    cap->dst = dst;
    cap->capacity = capacity;
    cap->limit = limit;
    cap->open = 1;
    uint64_t usable = 0;
    if (dst && capacity > 1 && limit > 0) {
        usable = capacity - 1;
        if (limit < usable) usable = limit;
    }
    if (usable >= 128U) {
        cap->keep_head_tail = 1;
        cap->head_limit = (size_t)(usable / 2U + usable % 2U);
        cap->tail_limit = (size_t)(usable / 2U);
    } else {
        cap->keep_head_tail = 0;
        cap->head_limit = (size_t)usable;
        cap->tail_limit = 0;
    }
}

RT_OWNED_MAYBE_UNUSED static void owned_capture(int fd, RtOwnedStreamCapture* cap) {
    char chunk[4096];
    uint64_t quantum = 0;
    while (quantum < RT_OWNED_DRAIN_QUANTUM) {
        ssize_t n = read(fd, chunk, sizeof(chunk));
        if (n > 0) {
            uint64_t count = (uint64_t)n;
            cap->seen = owned_add_sat(cap->seen, count);
            quantum = owned_add_sat(quantum, count);
            if (cap->head_limit + cap->tail_limit == 0) {
                cap->truncated = 1;
                continue;
            }
            if (!cap->keep_head_tail) {
                uint64_t room = cap->kept < (uint64_t)cap->head_limit
                                    ? (uint64_t)cap->head_limit - cap->kept : 0;
                uint64_t take = count < room ? count : room;
                if (take) memcpy(cap->dst + cap->kept, chunk, (size_t)take);
                cap->kept = owned_add_sat(cap->kept, take);
                cap->head_len = (size_t)cap->kept;
                if (take < count) cap->truncated = 1;
                continue;
            }
            size_t prev_total = cap->head_len + cap->tail_len;
            size_t total_limit = cap->head_limit + cap->tail_limit;
            if (count > (uint64_t)(total_limit - prev_total)) cap->truncated = 1;
            rt_capture_ring_append(cap->dst, &cap->head_len, cap->head_limit,
                                   cap->dst + cap->head_limit, cap->tail_limit,
                                   &cap->tail_start, &cap->tail_len, chunk, (size_t)count);
            cap->kept = (uint64_t)(cap->head_len + cap->tail_len);
            continue;
        }
        if (n == 0 || (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) {
            close(fd); cap->open = 0;
        }
        return;
    }
}

RT_OWNED_MAYBE_UNUSED static void owned_capture_finish(RtOwnedStreamCapture* cap,
                                                       uint64_t* seen_out,
                                                       uint64_t* kept_out,
                                                       int32_t* truncated_out) {
    if (cap->keep_head_tail && cap->dst && cap->capacity > 0) {
        char* tail = cap->dst + cap->head_limit;
        if (cap->tail_start != 0 && cap->tail_len != 0) {
            rt_capture_reverse_bytes(tail, cap->tail_start);
            rt_capture_reverse_bytes(tail + cap->tail_start, cap->tail_len - cap->tail_start);
            rt_capture_reverse_bytes(tail, cap->tail_len);
            cap->tail_start = 0;
        }
        if (cap->truncated) {
            uint64_t total_kept = (uint64_t)(cap->head_len + cap->tail_len);
            uint64_t est_omitted = cap->seen > total_kept ? cap->seen - total_kept : 0;
            char marker[96];
            int w = snprintf(marker, sizeof(marker),
                             "\n[output truncated: %llu bytes omitted]\n",
                             (unsigned long long)est_omitted);
            if (w > 0 && (size_t)w < total_kept) {
                size_t mlen = (size_t)w;
                uint64_t real_omitted = cap->seen > (total_kept - mlen)
                    ? cap->seen - (total_kept - mlen) : mlen;
                int w2 = snprintf(marker, sizeof(marker),
                                  "\n[output truncated: %llu bytes omitted]\n",
                                  (unsigned long long)real_omitted);
                if (w2 > 0 && (size_t)w2 < total_kept) mlen = (size_t)w2;
                size_t trim_head = mlen / 2U;
                size_t trim_tail = mlen - trim_head;
                if (trim_head > cap->head_len) {
                    trim_tail += trim_head - cap->head_len;
                    trim_head = cap->head_len;
                }
                if (trim_tail > cap->tail_len) {
                    size_t extra = trim_tail - cap->tail_len;
                    if (extra <= cap->head_len - trim_head) trim_head += extra;
                    trim_tail = cap->tail_len;
                }
                size_t new_head = cap->head_len - trim_head;
                size_t new_tail = cap->tail_len - trim_tail;
                memmove(cap->dst + new_head + mlen, tail + trim_tail, new_tail);
                memcpy(cap->dst + new_head, marker, mlen);
                cap->kept = (uint64_t)(new_head + mlen + new_tail);
            }
        } else {
            cap->kept = (uint64_t)(cap->head_len + cap->tail_len);
        }
    }
    *seen_out = cap->seen;
    *kept_out = cap->kept;
    *truncated_out = cap->truncated;
    if (cap->dst && cap->capacity > 0) {
        cap->dst[cap->kept < cap->capacity ? cap->kept : cap->capacity - 1] = '\0';
    }
}

RT_OWNED_MAYBE_UNUSED static void owned_cleanup(void* opaque) {
    RtOwnedCleanup* c = (RtOwnedCleanup*)opaque;
    if (c->pid > 0 && !c->reaped) {
        (void)owned_signal_group_pinned(c->pid, c->pgid, c->pidfd, SIGKILL);
        int status;
        pid_t rc;
        do rc = waitpid(c->pid, &status, 0); while (rc < 0 && errno == EINTR);
        if (rc == c->pid) c->reaped = 1;
    }
    if (c->out_fd >= 0) close(c->out_fd);
    if (c->err_fd >= 0) close(c->err_fd);
    /* Unpublish while the pidfd still identifies this slot.  Closing first
     * permits another thread to reuse the fd number while terminate() can
     * still discover the stale published entry. */
    if (c->reserved) {
        owned_release(c->slot, c->generation);
        c->reserved = 0;
    }
    if (c->pidfd >= 0) { close(c->pidfd); c->pidfd = -1; }
}

static int owned_token_random(RtOwnedProcessTokenV2* token) {
#if defined(RT_PROCESS_OWNED_TESTING) || defined(RT_PROCESS_OWNED_CORE_ONLY)
    if (rt_owned_test_collision_count > 0) {
        rt_owned_test_collision_count--;
        *token = rt_owned_test_collision_token;
        return 1;
    }
#endif
#if defined(__linux__) && defined(SYS_getrandom)
    uint8_t* dst = (uint8_t*)token;
    size_t done = 0;
    while (done < sizeof(*token)) {
        ssize_t n = RT_OWNED_TOKEN_FILL(dst + done, sizeof(*token) - done);
        if (n > 0) { done += (size_t)n; continue; }
        if (n < 0 && errno == EINTR) continue;
        return 0;
    }
    return token->high != 0 || token->low != 0;
#elif defined(RT_OWNED_DARWIN_V4)
    arc4random_buf(token, sizeof(*token));
    return token->high != 0 || token->low != 0;
#else
    (void)token;
    errno = ENOTSUP;
    return 0;
#endif
}

static int owned_token_equal(const RtOwnedSlot* slot, RtOwnedProcessTokenV2 token) {
    uint64_t diff = (slot->token_high ^ token.high) | (slot->token_low ^ token.low);
    return diff == 0 && (token.high != 0 || token.low != 0);
}

static RtOwnedSlot* owned_find_token_locked(RtOwnedProcessTokenV2 token,
                                             uint32_t* index) {
    RtOwnedSlot* match = NULL;
    uint32_t found = 0;
    for (uint32_t i = 0; i < RT_OWNED_PROCESS_SLOTS; i++) {
        int equal = rt_owned_slots[i].pid != 0 && owned_token_equal(&rt_owned_slots[i], token);
        if (equal) { match = &rt_owned_slots[i]; found = i; }
    }
    if (match && index) *index = found;
    return match;
}

static RtOwnedSlot* owned_token_acquire(RtOwnedProcessTokenV2 token,
                                        uint32_t* index) {
    if (pthread_mutex_lock(&rt_owned_lock) != 0) return NULL;
    RtOwnedSlot* slot = owned_find_token_locked(token, index);
    if (slot && !slot->collecting) slot->op_refs++;
    else slot = NULL;
    pthread_mutex_unlock(&rt_owned_lock);
    return slot;
}

static void owned_token_release(RtOwnedSlot* slot) {
    if (pthread_mutex_lock(&rt_owned_lock) != 0) return;
    if (slot->op_refs > 0) slot->op_refs--;
    pthread_mutex_unlock(&rt_owned_lock);
}

static int owned_token_mint_install_reserved(uint32_t index, uint64_t generation,
                                             RtOwnedProcessTokenV2* token) {
    for (int attempt = 0; attempt < 16; attempt++) {
        RtOwnedProcessTokenV2 candidate = {0, 0};
        if (!owned_token_random(&candidate)) return 0;
        if (pthread_mutex_lock(&rt_owned_lock) != 0) return 0;
        int collision = owned_find_token_locked(candidate, NULL) != NULL;
        int reserved = index < RT_OWNED_PROCESS_SLOTS &&
            rt_owned_slots[index].generation == generation && rt_owned_slots[index].pid == -1;
        if (!collision && reserved) {
            rt_owned_slots[index].token_high = candidate.high;
            rt_owned_slots[index].token_low = candidate.low;
        }
        pthread_mutex_unlock(&rt_owned_lock);
        if (!reserved) { errno = ESTALE; return 0; }
        if (!collision) { *token = candidate; return 1; }
    }
    errno = EEXIST;
    return 0;
}

static void owned_async_close_pipes(RtOwnedSlot* slot) {
    if (slot->out_open) { close(slot->out_fd); slot->out_open = 0; slot->out_fd = -1; }
    if (slot->err_open) { close(slot->err_fd); slot->err_open = 0; slot->err_fd = -1; }
}

static void owned_async_close_input(RtOwnedSlot* slot) {
    if (slot->in_open) { close(slot->in_fd); slot->in_open = 0; slot->in_fd = -1; }
    RT_OWNED_HOST_FREE(slot->input); slot->input = NULL;
}

static ssize_t owned_write_no_sigpipe(int fd, const uint8_t* data, size_t len) {
    sigset_t block, prior;
    sigemptyset(&block); sigaddset(&block, SIGPIPE);
    if (pthread_sigmask(SIG_BLOCK, &block, &prior) != 0) { errno = EIO; return -1; }
#ifdef __APPLE__
    /* Darwin has no sigtimedwait. F_SETNOSIGPIPE makes this descriptor report
     * EPIPE without generating SIGPIPE, so no pending signal must be consumed. */
    if (fcntl(fd, F_SETNOSIGPIPE, 1) != 0) {
        int failed = errno; (void)pthread_sigmask(SIG_SETMASK, &prior, NULL);
        errno = failed; return -1;
    }
    ssize_t result = write(fd, data, len);
    int saved = errno;
#else
    ssize_t result = write(fd, data, len);
    int saved = errno;
    if (result < 0 && saved == EPIPE && !sigismember(&prior, SIGPIPE)) {
        struct timespec zero = {0, 0};
        while (sigtimedwait(&block, NULL, &zero) < 0 && errno == EINTR) {}
    }
#endif
    (void)pthread_sigmask(SIG_SETMASK, &prior, NULL);
    errno = saved;
    return result;
}

static void owned_async_write_input(RtOwnedSlot* slot) {
    if (!slot->in_open) return;
    uint64_t budget = RT_OWNED_DRAIN_QUANTUM;
    while (slot->input_written < slot->input_len && budget > 0) {
        size_t remaining = (size_t)(slot->input_len - slot->input_written);
        if (remaining > budget) remaining = (size_t)budget;
        ssize_t n = owned_write_no_sigpipe(
            slot->in_fd, slot->input + slot->input_written, remaining);
        if (n > 0) {
            slot->input_written += (uint64_t)n;
            budget -= (uint64_t)n;
            continue;
        }
        if (n < 0 && errno == EINTR) continue;
        if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) return;
        if (slot->runtime_error == 0) slot->runtime_error = errno ? errno : EIO;
        owned_async_close_input(slot); return;
    }
    if (slot->input_written == slot->input_len) owned_async_close_input(slot);
}

/* A post-reap deadline exists only for descendants that retained an inherited
 * pipe forever.  Closing such a pipe is a deliberate bounded-loss policy, so
 * the receipt must say so; a terminal non-truncated receipt always drained
 * both pipes to EOF. */
static void owned_async_close_pipes_truncated(RtOwnedSlot* slot) {
    if (slot->out_open || slot->err_open) slot->output_incomplete = 1;
    if (slot->out_open) { slot->stdout_truncated = 1; slot->stdout_deadline_closed = 1; }
    if (slot->err_open) { slot->stderr_truncated = 1; slot->stderr_deadline_closed = 1; }
    owned_async_close_pipes(slot);
}

static void owned_async_capture_one(RtOwnedSlot* slot, int fd, int stream,
                                    int* open_flag, uint64_t* budget) {
    char chunk[4096];
    uint64_t* seen = stream ? &slot->stderr_seen : &slot->stdout_seen;
    uint64_t* kept = stream ? &slot->stderr_kept : &slot->stdout_kept;
    int* truncated = stream ? &slot->stderr_truncated : &slot->stdout_truncated;
    uint64_t quantum = 0;
    while (*open_flag && quantum < RT_OWNED_DRAIN_QUANTUM && *budget > 0) {
        size_t request = sizeof(chunk);
        if ((uint64_t)request > *budget) request = (size_t)*budget;
        ssize_t n;
#if defined(RT_PROCESS_OWNED_TESTING) || defined(RT_PROCESS_OWNED_CORE_ONLY)
        if (rt_owned_test_read_fail_count > 0) {
            rt_owned_test_read_fail_count--; errno = EIO; n = -1;
        } else
#endif
        n = read(fd, chunk, request);
        if (n > 0) {
            uint64_t count = (uint64_t)n;
            *seen = owned_add_sat(*seen, count);
            quantum = owned_add_sat(quantum, count);
            *budget -= count;
            uint64_t stream_limit = stream ? slot->stderr_limit : slot->stdout_limit;
            uint64_t stream_room = *kept < stream_limit ? stream_limit - *kept : 0;
            uint64_t total_room = slot->retained_count < slot->output_limit
                ? slot->output_limit - slot->retained_count : 0;
            uint64_t room = stream_room < total_room ? stream_room : total_room;
            uint64_t take = count < room ? count : room;
            for (uint64_t i = 0; i < take; i++) {
                slot->retained[slot->retained_count + i].byte = (unsigned char)chunk[i];
                slot->retained[slot->retained_count + i].stream = (unsigned char)stream;
            }
            slot->retained_count = owned_add_sat(slot->retained_count, take);
            *kept = owned_add_sat(*kept, take);
            if (take < count) *truncated = 1;
            continue;
        }
        if (n == 0) {
            close(fd); *open_flag = 0;
        } else if (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) {
            *truncated = 1;
            int read_error = errno ? errno : EIO;
            if (stream) slot->stderr_read_error = read_error;
            else slot->stdout_read_error = read_error;
            if (slot->runtime_error == 0) slot->runtime_error = read_error;
            close(fd); *open_flag = 0;
        }
        break;
    }
}

/* A zero-size caller buffer is an observation-only poll: it must not consume
 * any retained bytes.  The scan cursor therefore advances only while a byte
 * is copied into an actual caller buffer. */
static uint64_t owned_async_deliver(RtOwnedSlot* slot, int stream, char* dst,
                                    uint64_t cap) {
    if (cap) dst[0] = '\0';
    if (!dst || cap <= 1) return 0;
    uint64_t* scan = stream ? &slot->stderr_scan : &slot->stdout_scan;
    uint64_t* delivered = stream ? &slot->stderr_delivered : &slot->stdout_delivered;
    uint64_t copied = 0;
    while (*scan < slot->retained_count && copied < cap - 1) {
        RtOwnedCapturedByte* item = &slot->retained[*scan];
        (*scan)++;
        if (item->stream != (unsigned char)stream) continue;
        dst[copied++] = (char)item->byte;
        *delivered = owned_add_sat(*delivered, 1);
    }
    dst[copied] = '\0';
    return copied;
}

static void owned_async_fill_poll(const RtOwnedSlot* slot,
                                  RtOwnedProcessPollReceiptV2* receipt,
                                  uint64_t stdout_delivered,
                                  uint64_t stderr_delivered) {
    memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_ASYNC_VERSION;
    receipt->live = slot->state == 1;
    receipt->terminal = slot->state == 2;
    receipt->cancel_requested = slot->cancel_requested;
    receipt->timed_out = slot->timed_out;
    receipt->term_sent = slot->term_sent;
    receipt->kill_sent = slot->kill_sent;
    receipt->reaped = slot->reaped;
    receipt->stdout_truncated = slot->stdout_truncated;
    receipt->stderr_truncated = slot->stderr_truncated;
    receipt->stdout_bytes_seen = slot->stdout_seen;
    receipt->stderr_bytes_seen = slot->stderr_seen;
    receipt->stdout_bytes_kept = slot->stdout_kept;
    receipt->stderr_bytes_kept = slot->stderr_kept;
    receipt->stdout_bytes_delivered = stdout_delivered;
    receipt->stderr_bytes_delivered = stderr_delivered;
    receipt->runtime_error = slot->runtime_error;
}

static void owned_async_fill_result(const RtOwnedSlot* slot,
                                    RtOwnedProcessResultV2* result) {
    memset(result, 0, sizeof(*result));
    result->version = RT_OWNED_PROCESS_ASYNC_VERSION;
    result->pid = slot->pid;
    result->process_group_id = slot->pgid;
    result->start_identity = slot->start_identity;
    if (slot->reaped) {
        if (WIFEXITED(slot->status)) result->exit_code = WEXITSTATUS(slot->status);
        else if (WIFSIGNALED(slot->status)) result->exit_code = 128 + WTERMSIG(slot->status);
        else result->exit_code = -1;
    } else result->exit_code = -1;
    result->timed_out = slot->timed_out;
    result->cancel_requested = slot->cancel_requested;
    result->term_sent = slot->term_sent;
    result->kill_sent = slot->kill_sent;
    result->identity_revalidated = slot->identity_revalidated;
    result->reaped = slot->reaped;
    result->stdout_truncated = slot->stdout_truncated;
    result->stderr_truncated = slot->stderr_truncated;
    result->stdout_bytes_seen = slot->stdout_seen;
    result->stderr_bytes_seen = slot->stderr_seen;
    result->stdout_bytes_kept = slot->stdout_kept;
    result->stderr_bytes_kept = slot->stderr_kept;
    result->runtime_error = slot->runtime_error;
}

/* Reconcile a failed signal with an immediate non-reaping exit observation.
 * A concurrent natural exit is success and is reaped here; ESTALE is reserved
 * for a still-live process whose identity/group no longer matches. */
enum OwnedSignalOutcome { OWNED_SIGNAL_ERROR = 0, OWNED_SIGNAL_SENT = 1, OWNED_SIGNAL_REAPED = 2 };
static enum OwnedSignalOutcome owned_async_signal_or_reap(RtOwnedSlot* slot, int sig, int64_t now) {
    int signalled;
#if defined(RT_PROCESS_OWNED_TESTING) || defined(RT_PROCESS_OWNED_CORE_ONLY)
    if (rt_owned_test_signal_fail_count > 0) { rt_owned_test_signal_fail_count--; signalled = 0; errno = ESRCH; }
    else signalled = RT_OWNED_SIGNAL_GROUP(slot->pid, slot->pgid, slot->pidfd, sig);
#else
    signalled = RT_OWNED_SIGNAL_GROUP(slot->pid, slot->pgid, slot->pidfd, sig);
#endif
    if (signalled) return OWNED_SIGNAL_SENT;
    siginfo_t info; memset(&info, 0, sizeof(info));
    int rc; do rc = waitid(P_PID, (id_t)slot->pid, &info, WEXITED|WNOHANG|WNOWAIT);
    while (rc < 0 && errno == EINTR);
    if (rc == 0 && info.si_pid == slot->pid) {
        if (slot->request_started_ns < 0)
            (void)owned_signal_group_pinned(slot->pid, slot->pgid, slot->pidfd, SIGKILL);
        memset(&slot->child_usage, 0, sizeof(slot->child_usage));
        pid_t waited; do waited = wait4(slot->pid, &slot->status, 0, &slot->child_usage);
        while (waited < 0 && errno == EINTR);
        if (waited == slot->pid) {
            slot->child_usage_available = 1;
            slot->reaped = 1;
            slot->finished_ms = now;
            slot->leader_waited_ns = owned_now_ns();
            if (slot->leader_waited_ns < 0 && slot->request_started_ns >= 0)
                slot->clock_failed = 1;
            slot->tree_empty_ns = slot->leader_waited_ns;
            owned_arm_unlimited_cleanup(slot, slot->leader_waited_ns, 0);
            slot->drain_deadline_ms = slot->cleanup_deadline_ns >= 0
                ? (slot->cleanup_deadline_ns + 999999) / 1000000
                : now + RT_OWNED_POST_REAP_DRAIN_MS;
            return OWNED_SIGNAL_REAPED;
        }
        slot->runtime_error = errno ? errno : ECHILD;
        return OWNED_SIGNAL_ERROR;
    }
    slot->runtime_error = ESTALE;
    return OWNED_SIGNAL_ERROR;
}

typedef struct RtOwnedProcessStartConfigV4 {
    char* const* environment;
    int cwd_fd;
    int require_ptrace_exec;
    int64_t execution_deadline_ns;
    int64_t kill_deadline_ns;
    int64_t cleanup_deadline_ns;
    int64_t request_started_ns;
    int64_t prepared_ns;
    uint64_t memory_limit_bytes;
    int64_t* process_started_ns_out;
    int64_t* exec_confirmed_ns_out;
    uint64_t* eintr_retries_out;
} RtOwnedProcessStartConfigV4;

enum RtOwnedExecFailureClassV4 {
    RT_OWNED_EXEC_FAILURE_PROVIDER_V4 = 1,
    RT_OWNED_EXEC_FAILURE_DEADLINE_V4 = 2,
    RT_OWNED_EXEC_FAILURE_CLOCK_V4 = 3,
    RT_OWNED_EXEC_FAILURE_CHILD_V4 = 4
};

#ifdef __linux__
static pid_t owned_waitpid_before_deadline(pid_t pid, int* status, int options,
                                           int64_t deadline_ns,
                                           uint64_t* eintr_retries,
                                           int* failure_class) {
    for (;;) {
        pid_t waited = waitpid(pid, status, options | WNOHANG);
        if (waited == pid) return waited;
        if (waited < 0 && errno != EINTR) return waited;
        if (waited < 0 && errno == EINTR && eintr_retries)
            *eintr_retries = owned_add_sat(*eintr_retries, 1);
        int64_t now = owned_now_ns();
        if (now < 0) {
            if (failure_class) *failure_class = RT_OWNED_EXEC_FAILURE_CLOCK_V4;
            errno = EIO;
            return -1;
        }
        if (now >= deadline_ns) { errno = ETIMEDOUT; return 0; }
        int64_t remaining = deadline_ns - now;
        struct timespec pause = {0, remaining < 1000000 ? remaining : 1000000};
        while (nanosleep(&pause, &pause) != 0) {
            if (errno != EINTR) return -1;
            if (eintr_retries) *eintr_retries = owned_add_sat(*eintr_retries, 1);
            now = owned_now_ns();
            if (now < 0) {
                if (failure_class) *failure_class = RT_OWNED_EXEC_FAILURE_CLOCK_V4;
                errno = EIO;
                return -1;
            }
            if (now >= deadline_ns) { errno = ETIMEDOUT; return 0; }
        }
    }
}

static void owned_read_child_error_v4(
        int exec_error_fd, int64_t deadline_ns, uint64_t* eintr_retries,
        int* exec_error, int* failure_class) {
    int reported = 0;
    ssize_t count;
    for (;;) {
        count = read(exec_error_fd, &reported, sizeof(reported));
        if (count >= 0) break;
        int read_error = errno;
        if (read_error != EINTR && read_error != EAGAIN &&
                read_error != EWOULDBLOCK) break;
        if (read_error == EINTR && eintr_retries)
            *eintr_retries = owned_add_sat(*eintr_retries, 1);
        int64_t now = owned_now_ns();
        if (now < 0) {
            *exec_error = EIO;
            *failure_class = RT_OWNED_EXEC_FAILURE_CLOCK_V4;
            return;
        }
        if (now >= deadline_ns) {
            *exec_error = ETIMEDOUT;
            *failure_class = RT_OWNED_EXEC_FAILURE_DEADLINE_V4;
            return;
        }
        int64_t remaining_ns = deadline_ns - now;
        int64_t wait_ms = (remaining_ns + 999999) / 1000000;
        if (wait_ms > INT_MAX) wait_ms = INT_MAX;
        struct pollfd diagnostic = {exec_error_fd, POLLIN | POLLHUP | POLLERR, 0};
        int ready = poll(&diagnostic, 1, (int)wait_ms);
        if (ready > 0) continue;
        if (ready < 0 && errno == EINTR) {
            if (eintr_retries)
                *eintr_retries = owned_add_sat(*eintr_retries, 1);
            continue;
        }
        if (ready == 0) {
            *exec_error = ETIMEDOUT;
            *failure_class = RT_OWNED_EXEC_FAILURE_DEADLINE_V4;
        } else {
            *exec_error = errno ? errno : EIO;
            *failure_class = RT_OWNED_EXEC_FAILURE_PROVIDER_V4;
        }
        return;
    }
    if (count == (ssize_t)sizeof(reported) && reported > 0) {
        *exec_error = reported;
        *failure_class = RT_OWNED_EXEC_FAILURE_CHILD_V4;
    } else {
        *exec_error = count < 0 && errno ? errno : EPROTO;
        *failure_class = RT_OWNED_EXEC_FAILURE_PROVIDER_V4;
    }
}

/* PTRACE_EVENT_EXEC is the only success signal.  CLOEXEC-pipe EOF is useful
 * diagnostics but is not accepted as proof that the requested image ran. */
static int owned_confirm_exec_v4(pid_t pid, int exec_error_fd,
                                 int64_t deadline_ns, int64_t* confirmed_ns,
                                 uint64_t* eintr_retries, int* child_reaped,
                                 int* exec_error, int* failure_class,
                                 int* terminal_status) {
    int status = 0;
    *child_reaped = 0;
    *exec_error = 0;
    *failure_class = RT_OWNED_EXEC_FAILURE_PROVIDER_V4;
    if (terminal_status) *terminal_status = 0;
    pid_t waited = owned_waitpid_before_deadline(
        pid, &status, WUNTRACED, deadline_ns, eintr_retries, failure_class);
    if (waited != pid || !WIFSTOPPED(status) || WSTOPSIG(status) != SIGSTOP) {
        if (waited == pid && (WIFEXITED(status) || WIFSIGNALED(status))) {
            *child_reaped = 1;
            if (terminal_status) *terminal_status = status;
            owned_read_child_error_v4(exec_error_fd, deadline_ns,
                eintr_retries, exec_error, failure_class);
        }
        if (waited == 0) {
            *exec_error = ETIMEDOUT;
            *failure_class = RT_OWNED_EXEC_FAILURE_DEADLINE_V4;
        }
        else if (*exec_error == 0) *exec_error = errno ? errno : EPROTO;
        return 0;
    }
#ifdef RT_PROCESS_OBSERVATION_V4_TESTING
    if (pov4_test_exec_failure_count > 0) {
        pov4_test_exec_failure_count--;
        *exec_error = pov4_test_exec_failure_errno;
        *failure_class = RT_OWNED_EXEC_FAILURE_PROVIDER_V4;
        return 0;
    }
#endif
    if (ptrace(PTRACE_SETOPTIONS, pid, NULL,
               (void*)(uintptr_t)(PTRACE_O_TRACEEXEC | PTRACE_O_EXITKILL)) != 0 ||
        ptrace(PTRACE_CONT, pid, NULL, NULL) != 0) {
        *exec_error = errno ? errno : EIO;
        return 0;
    }
    for (;;) {
        waited = owned_waitpid_before_deadline(
            pid, &status, WUNTRACED, deadline_ns, eintr_retries, failure_class);
        if (waited == 0) {
            *exec_error = ETIMEDOUT;
            *failure_class = RT_OWNED_EXEC_FAILURE_DEADLINE_V4;
            return 0;
        }
        if (waited < 0) { *exec_error = errno ? errno : EIO; return 0; }
        if (WIFEXITED(status) || WIFSIGNALED(status)) {
            *child_reaped = 1;
            if (terminal_status) *terminal_status = status;
            owned_read_child_error_v4(exec_error_fd, deadline_ns,
                eintr_retries, exec_error, failure_class);
            return 0;
        }
        unsigned event = (unsigned)status >> 16;
        if (WIFSTOPPED(status) && WSTOPSIG(status) == SIGTRAP &&
            event == PTRACE_EVENT_EXEC) {
            int64_t now = owned_now_ns();
            if (now < 0 || now > deadline_ns) {
                *exec_error = now < 0 ? EIO : ETIMEDOUT;
                *failure_class = now < 0
                    ? RT_OWNED_EXEC_FAILURE_CLOCK_V4
                    : RT_OWNED_EXEC_FAILURE_DEADLINE_V4;
                return 0;
            }
            if (ptrace(PTRACE_DETACH, pid, NULL, NULL) != 0) {
                *exec_error = errno ? errno : EIO;
                return 0;
            }
            *confirmed_ns = now;
            return 1;
        }
        *exec_error = EPROTO;
        return 0;
    }
}
#else
RT_OWNED_MAYBE_UNUSED static int owned_confirm_exec_v4(pid_t pid, int exec_error_fd,
                                 int64_t deadline_ns, int64_t* confirmed_ns,
                                 uint64_t* eintr_retries, int* child_reaped,
                                 int* exec_error, int* failure_class,
                                 int* terminal_status) {
    (void)pid; (void)exec_error_fd; (void)deadline_ns; (void)confirmed_ns;
    (void)eintr_retries; (void)terminal_status;
    *child_reaped = 0; *exec_error = ENOTSUP;
    *failure_class = RT_OWNED_EXEC_FAILURE_PROVIDER_V4;
    errno = ENOTSUP;
    return 0;
}
#endif

/* A Linux pin may hold a system-loader dynamic image (runtime_process.c
 * hal_pinnable_elf_fd): its libraries resolve from the system loader paths
 * only. Any LD_* variable moves that resolution (LD_PRELOAD, LD_LIBRARY_PATH,
 * LD_AUDIT, ...), so a pinned launch environment carrying one is refused
 * before any slot or child exists, on every path that fexecve()s a pin. The
 * prefix rule is deliberate: glibc honours more than the three well-known
 * names. */
/* _SIMPLE_STACK_SET is internal stack plumbing: never hand it to an owned
 * child, matching owned_win_child_environment() and runtime_process.c. */
RT_OWNED_MAYBE_UNUSED static int owned_posix_is_stack_marker_entry(const char* entry) {
    static const char hidden[] = "_SIMPLE_STACK_SET=";
    return entry && strncmp(entry, hidden, sizeof(hidden) - 1) == 0;
}

RT_OWNED_MAYBE_UNUSED static char** owned_posix_environ_slot(void) {
#ifdef RT_OWNED_DARWIN_V4
    char*** slot = _NSGetEnviron();
    return slot ? *slot : NULL;
#else
    return environ;
#endif
}

RT_OWNED_MAYBE_UNUSED static void owned_posix_set_child_environ(char** child_envp) {
#ifdef RT_OWNED_DARWIN_V4
    char*** slot = _NSGetEnviron();
    if (slot) *slot = child_envp;
#else
    environ = child_envp;
#endif
}

/* Build a NULL-terminated shallow copy of `source` with every
 * `_SIMPLE_STACK_SET=` entry removed. Allocated before fork() so the child
 * swaps its environ pointer without calling malloc() or unsetenv() after
 * fork(). Fails closed with ENOMEM on allocation failure or overflow. */
RT_OWNED_MAYBE_UNUSED static char** owned_posix_filter_stack_marker_env(char* const* source) {
    size_t count = 0;
    while (source && source[count]) {
        if (count >= SIZE_MAX / sizeof(char*) - 1) {
            errno = ENOMEM;
            return NULL;
        }
        count++;
    }
    char** filtered = (char**)RT_OWNED_HOST_MALLOC((count + 1) * sizeof(*filtered));
    if (!filtered) {
        errno = ENOMEM;
        return NULL;
    }
    size_t out = 0;
    for (size_t i = 0; i < count; i++) {
        if (!owned_posix_is_stack_marker_entry(source[i]))
            filtered[out++] = source[i];
    }
    filtered[out] = NULL;
    return filtered;
}

RT_OWNED_MAYBE_UNUSED static int pov4_environment_steers_loader(char* const* environment) {
    for (size_t i = 0; environment && environment[i]; i++)
        if (strncmp(environment[i], "LD_", 3) == 0) return 1;
    return 0;
}

/* Private-library (dynlib) pin class, Linux (definitions beside the pin).
 * An owned pin of a thin executable whose DT_RUNPATH names only
 * $ORIGIN-relative directories also seals, at pin time, every DT_NEEDED
 * library it resolves inside its own directory. Under fexecve of the memfd,
 * $ORIGIN no longer names that directory, so a pinned launch preloads exactly
 * those sealed memfds (LD_PRELOAD=/proc/self/fd/N:..., set by the runtime
 * after the caller's own LD_* is refused); glibc then satisfies each DT_NEEDED
 * by the SONAME of the already-loaded object. `count == 0` for every other
 * pin, which launches exactly as before. */
#define RT_PIN_MAX_LIBS 16
typedef struct RtPinLaunchLibs {
    int count;
    int fds[RT_PIN_MAX_LIBS];
    char preload[16 + RT_PIN_MAX_LIBS * 26];
} RtPinLaunchLibs;
RT_OWNED_MAYBE_UNUSED static int rt_pin_launch_libs_for_fd(int executable_fd, RtPinLaunchLibs* out);
RT_OWNED_MAYBE_UNUSED static void rt_pin_launch_libs_release(RtPinLaunchLibs* libs);
RT_OWNED_MAYBE_UNUSED static char** rt_pin_launch_environment(char* const* environment,
                                                              const RtPinLaunchLibs* libs);
RT_OWNED_MAYBE_UNUSED static int rt_pin_launch_child_prepare(int executable_fd, int exec_error_fd,
                                                             const RtPinLaunchLibs* libs);

RT_OWNED_MAYBE_UNUSED static void rt_pin_launch_libs_release(RtPinLaunchLibs* libs) {
    for (int i = 0; libs && i < libs->count; i++) if (libs->fds[i] >= 0) close(libs->fds[i]);
    if (libs) libs->count = 0;
}

/* The pinned launch environment: the caller's entries (with internal
 * _SIMPLE_STACK_SET stripped), refused outright when any of them steers the
 * loader (LD_*), plus the runtime's own LD_PRELOAD naming the sealed private
 * libraries when the pin carries any. Only the array is allocated (free() it);
 * the strings are borrowed. */
RT_OWNED_MAYBE_UNUSED static char** rt_pin_launch_environment(char* const* environment,
                                                              const RtPinLaunchLibs* libs) {
    if (pov4_environment_steers_loader(environment)) { errno = EPERM; return NULL; }
    size_t count = 0;
    while (environment && environment[count]) {
        if (count >= SIZE_MAX / sizeof(char*) - 2) { errno = ENOMEM; return NULL; }
        count++;
    }
    char** result = (char**)malloc((count + 2) * sizeof(*result));
    if (!result) { errno = ENOMEM; return NULL; }
    size_t out = 0;
    for (size_t i = 0; i < count; i++) {
        if (!owned_posix_is_stack_marker_entry(environment[i]))
            result[out++] = environment[i];
    }
    if (libs && libs->count > 0) result[out++] = (char*)libs->preload;
    result[out] = NULL;
    return result;
}

/* Child side, after fork: close every inherited fd except the image, the exec
 * error pipe and the private library memfds, which must also survive exec. */
RT_OWNED_MAYBE_UNUSED static int rt_pin_launch_child_prepare(int executable_fd, int exec_error_fd,
                                                             const RtPinLaunchLibs* libs) {
#if defined(__linux__) && defined(SYS_close_range)
    int keep[RT_PIN_MAX_LIBS + 2], n = 0;
    keep[n++] = executable_fd; keep[n++] = exec_error_fd;
    for (int i = 0; libs && i < libs->count; i++) keep[n++] = libs->fds[i];
    for (int i = 1; i < n; i++)
        for (int j = i; j > 0 && keep[j - 1] > keep[j]; j--) { int t = keep[j]; keep[j] = keep[j - 1]; keep[j - 1] = t; }
    unsigned int next = STDERR_FILENO + 1;
    for (int i = 0; i < n; i++) {
        if (keep[i] <= STDERR_FILENO) { errno = EBADF; return 0; }
        if ((unsigned int)keep[i] > next &&
            syscall(SYS_close_range, next, (unsigned int)keep[i] - 1U, 0U) != 0) return 0;
        next = (unsigned int)keep[i] + 1U;
    }
    if (syscall(SYS_close_range, next, ~0U, 0U) != 0) return 0;
    for (int i = 0; libs && i < libs->count; i++)
        if (fcntl(libs->fds[i], F_SETFD, 0) != 0) return 0;
    return 1;
#else
    (void)executable_fd; (void)exec_error_fd; (void)libs;
    return 0;
#endif
}

static void owned_close_start_fds(int pinned_executable_fd, int configured_cwd_fd) {
    if (pinned_executable_fd >= 0) close(pinned_executable_fd);
    if (configured_cwd_fd >= 0) close(configured_cwd_fd);
}

RT_OWNED_MAYBE_UNUSED static bool owned_process_start(const char* cmd, const char* const* argv,
                               const uint8_t* input, uint64_t input_len, int pipe_stdin,
                               int pinned_executable_fd,
                               const RtOwnedProcessStartConfigV4* v4,
                               int64_t timeout_ms, int64_t term_grace_ms,
                               uint64_t max_output_bytes,
                               RtOwnedProcessTokenV2* token,
                               RtOwnedProcessStartReceiptV2* receipt) {
    int configured_cwd_fd = v4 ? v4->cwd_fd : -1;
    if (!token || !receipt) {
        owned_close_start_fds(pinned_executable_fd, configured_cwd_fd);
        return false;
    }
    if (pinned_executable_fd >= 0 && v4 && pov4_environment_steers_loader(v4->environment)) {
        close(pinned_executable_fd);
        if (configured_cwd_fd >= 0) close(configured_cwd_fd);
        errno = EPERM;
        return false;
    }
    memset(token, 0, sizeof(*token)); memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_ASYNC_VERSION;
#if !defined(__linux__) && !defined(RT_OWNED_DARWIN_V4)
    (void)cmd; (void)argv; (void)timeout_ms; (void)term_grace_ms; (void)max_output_bytes;
    (void)input; (void)input_len; (void)pipe_stdin;
    owned_close_start_fds(pinned_executable_fd, configured_cwd_fd);
    receipt->runtime_error = ENOTSUP; return false;
#else
#ifndef __linux__
    if (v4 || pinned_executable_fd >= 0 || configured_cwd_fd >= 0) {
        owned_close_start_fds(pinned_executable_fd, configured_cwd_fd);
        receipt->runtime_error = ENOTSUP;
        return false;
    }
#endif
    int64_t started = owned_now_ms();
    if (started < 0) {
        receipt->runtime_error = errno ? errno : EIO;
        owned_close_start_fds(pinned_executable_fd, configured_cwd_fd);
        return false;
    }
    if (!cmd || !argv || !argv[0] || timeout_ms < 0 ||
        timeout_ms > RT_OWNED_ABI_MAX_TIMEOUT_MS || term_grace_ms < 0 ||
        term_grace_ms > 30000 || max_output_bytes > RT_OWNED_ABI_MAX_OUTPUT_BYTES) {
        receipt->runtime_error = EINVAL;
        owned_close_start_fds(pinned_executable_fd, configured_cwd_fd);
        return false;
    }
    if (v4 && (!v4->environment || !v4->require_ptrace_exec ||
        pinned_executable_fd < 3 || configured_cwd_fd < 3 ||
        v4->execution_deadline_ns <= v4->prepared_ns ||
        v4->prepared_ns < v4->request_started_ns ||
        owned_deadline_reached_ns(v4->execution_deadline_ns))) {
        receipt->runtime_error = EINVAL;
        owned_close_start_fds(pinned_executable_fd, configured_cwd_fd);
        return false;
    }
    uint8_t* input_copy = NULL; uint8_t input_sha256[32] = {0};
    if (pipe_stdin && input_len) {
        if (input_len > RT_OWNED_PROCESS_MAX_INPUT_BYTES || !input) { receipt->runtime_error = EINVAL; owned_close_start_fds(pinned_executable_fd, configured_cwd_fd); return false; }
        input_copy = (uint8_t*)RT_OWNED_HOST_MALLOC((size_t)input_len);
        if (!input_copy) { receipt->runtime_error = ENOMEM; owned_close_start_fds(pinned_executable_fd, configured_cwd_fd); return false; }
        memcpy(input_copy, input, (size_t)input_len);
    }
    if (pipe_stdin) owned_sha256(input_copy, (size_t)input_len, input_sha256);
    uint32_t index = 0; uint64_t generation = 0;
    if (!owned_reserve(&index, &generation)) {
        receipt->runtime_error = errno == EOVERFLOW ? EOVERFLOW : EAGAIN; RT_OWNED_HOST_FREE(input_copy); owned_close_start_fds(pinned_executable_fd, configured_cwd_fd); return false;
    }
    RtOwnedProcessTokenV2 minted = {0, 0};
    if (!owned_token_mint_install_reserved(index, generation, &minted)) {
        receipt->runtime_error = errno; owned_release(index, generation); RT_OWNED_HOST_FREE(input_copy); owned_close_start_fds(pinned_executable_fd, configured_cwd_fd); return false;
    }
    int out_pipe[2] = {-1, -1}, err_pipe[2] = {-1, -1};
    int in_pipe[2] = {-1, -1}, exec_pipe[2] = {-1, -1};
    if (owned_pipe_cloexec(out_pipe) != 0 || owned_pipe_cloexec(err_pipe) != 0 ||
        (pipe_stdin && owned_pipe_cloexec(in_pipe) != 0) ||
        owned_pipe_cloexec(exec_pipe) != 0 ||
        (v4 && !owned_set_nonblocking(exec_pipe[0]))) {
        int saved = errno;
        if (out_pipe[0] >= 0) { close(out_pipe[0]); close(out_pipe[1]); }
        if (err_pipe[0] >= 0) { close(err_pipe[0]); close(err_pipe[1]); }
        if (in_pipe[0] >= 0) { close(in_pipe[0]); close(in_pipe[1]); }
        if (exec_pipe[0] >= 0) { close(exec_pipe[0]); close(exec_pipe[1]); }
        receipt->runtime_error = saved; owned_release(index, generation); RT_OWNED_HOST_FREE(input_copy); owned_close_start_fds(pinned_executable_fd, configured_cwd_fd); return false;
    }
#ifdef __linux__
    /* A private-library pin also carries its sealed libraries across exec. */
    static char* const owned_pinned_default_environment[] = {
        (char*)"LANG=C", (char*)"LC_ALL=C", (char*)"TZ=UTC", (char*)"PATH=/nonexistent", NULL};
    RtPinLaunchLibs launch_libs; memset(&launch_libs, 0, sizeof(launch_libs));
    char** launch_environment = NULL;
    if (pinned_executable_fd >= 0 &&
        (!rt_pin_launch_libs_for_fd(pinned_executable_fd, &launch_libs) ||
         !(launch_environment = rt_pin_launch_environment(
               v4 ? v4->environment : owned_pinned_default_environment, &launch_libs)))) {
        int saved = errno ? errno : ESTALE;
        rt_pin_launch_libs_release(&launch_libs);
        close(out_pipe[0]); close(out_pipe[1]); close(err_pipe[0]); close(err_pipe[1]);
        if (pipe_stdin) { close(in_pipe[0]); close(in_pipe[1]); }
        close(exec_pipe[0]); close(exec_pipe[1]);
        receipt->runtime_error = saved; owned_release(index, generation); RT_OWNED_HOST_FREE(input_copy); owned_close_start_fds(pinned_executable_fd, configured_cwd_fd); return false;
    }
#endif
    char** execvp_envp = NULL;
    if (pinned_executable_fd < 0) {
        execvp_envp = owned_posix_filter_stack_marker_env(owned_posix_environ_slot());
        if (!execvp_envp) {
            int saved = errno ? errno : ENOMEM;
            close(out_pipe[0]); close(out_pipe[1]); close(err_pipe[0]); close(err_pipe[1]);
            if (pipe_stdin) { close(in_pipe[0]); close(in_pipe[1]); }
            close(exec_pipe[0]); close(exec_pipe[1]);
            receipt->runtime_error = saved; owned_release(index, generation); RT_OWNED_HOST_FREE(input_copy); owned_close_start_fds(pinned_executable_fd, configured_cwd_fd); return false;
        }
    }
    pid_t pid = fork();
    if (pid == 0) {
        close(exec_pipe[0]);
        if (setpgid(0, 0) != 0)
            owned_child_exec_failed(exec_pipe[1], errno);
        close(out_pipe[0]); close(err_pipe[0]);
        if (pipe_stdin) close(in_pipe[1]);
        if (dup2(out_pipe[1], STDOUT_FILENO) < 0 || dup2(err_pipe[1], STDERR_FILENO) < 0 ||
            (pipe_stdin && dup2(in_pipe[0], STDIN_FILENO) < 0))
            owned_child_exec_failed(exec_pipe[1], errno);
        if (pipe_stdin && in_pipe[0] > STDERR_FILENO) close(in_pipe[0]);
        if (out_pipe[1] > STDERR_FILENO) close(out_pipe[1]);
        if (err_pipe[1] > STDERR_FILENO) close(err_pipe[1]);
#ifdef __linux__
        if (v4) {
            int null_fd = open("/dev/null", O_RDONLY | O_CLOEXEC);
            if (null_fd < 0 || dup2(null_fd, STDIN_FILENO) < 0)
                owned_child_exec_failed(exec_pipe[1], errno ? errno : EIO);
            if (null_fd > STDERR_FILENO) close(null_fd);
            if (fchdir(configured_cwd_fd) != 0)
                owned_child_exec_failed(exec_pipe[1], errno);
            close(configured_cwd_fd);
            if (v4->memory_limit_bytes > 0) {
                struct rlimit limit;
                limit.rlim_cur = (rlim_t)v4->memory_limit_bytes;
                limit.rlim_max = (rlim_t)v4->memory_limit_bytes;
                if ((uint64_t)limit.rlim_cur != v4->memory_limit_bytes ||
                    setrlimit(RLIMIT_AS, &limit) != 0)
                    owned_child_exec_failed(exec_pipe[1], errno ? errno : EOVERFLOW);
            }
            if (ptrace(PTRACE_TRACEME, 0, NULL, NULL) != 0)
                owned_child_exec_failed(exec_pipe[1], errno);
            if (raise(SIGSTOP) != 0)
                owned_child_exec_failed(exec_pipe[1], errno);
            if (!rt_pin_launch_child_prepare(
                    pinned_executable_fd, exec_pipe[1], &launch_libs))
                owned_child_exec_failed(exec_pipe[1], errno ? errno : EIO);
            fexecve(pinned_executable_fd, (char* const*)argv, launch_environment);
            owned_child_exec_failed(exec_pipe[1], errno);
        }
        if (pinned_executable_fd >= 0) {
            if (chdir("/") != 0) owned_child_exec_failed(exec_pipe[1], errno);
            if (!rt_pin_launch_child_prepare(
                    pinned_executable_fd, exec_pipe[1], &launch_libs))
                owned_child_exec_failed(exec_pipe[1], errno ? errno : EIO);
            fexecve(pinned_executable_fd, (char* const*)argv, launch_environment);
        } else {
            owned_posix_set_child_environ(execvp_envp);
            execvp(cmd, (char* const*)argv);
        }
#else
        owned_posix_set_child_environ(execvp_envp);
        execvp(cmd, (char* const*)argv);
#endif
        owned_child_exec_failed(exec_pipe[1], errno);
    }
    int fork_errno = pid < 0 ? errno : 0;
    RT_OWNED_HOST_FREE(execvp_envp);
#ifdef __linux__
    rt_pin_launch_libs_release(&launch_libs); free(launch_environment);
#endif
    close(exec_pipe[1]);
    close(out_pipe[1]); close(err_pipe[1]);
    if (pipe_stdin) close(in_pipe[0]);
    if (pinned_executable_fd >= 0) { close(pinned_executable_fd); pinned_executable_fd = -1; }
    if (configured_cwd_fd >= 0) { close(configured_cwd_fd); configured_cwd_fd = -1; }
    if (pid < 0) {
        int saved = fork_errno ? fork_errno : EAGAIN; close(exec_pipe[0]); close(out_pipe[0]); close(err_pipe[0]); if (pipe_stdin) close(in_pipe[1]);
        receipt->runtime_error = saved; owned_release(index, generation); RT_OWNED_HOST_FREE(input_copy); return false;
    }
    int64_t process_started_ns = owned_now_ns();
    if (v4 && process_started_ns < 0) {
        (void)kill(-pid, SIGKILL);
        int status; while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
        close(exec_pipe[0]); close(out_pipe[0]); close(err_pipe[0]);
        if (pipe_stdin) close(in_pipe[1]);
        receipt->runtime_error = EIO; owned_release(index, generation);
        RT_OWNED_HOST_FREE(input_copy); return false;
    }
    if (v4 && v4->process_started_ns_out)
        *v4->process_started_ns_out = process_started_ns;
    int pidfd = -1; uint64_t identity = 0; int error = 0;
    if (setpgid(pid, pid) != 0 && errno != EACCES && errno != EEXIST) error = errno;
    if (!error && getpgid(pid) != pid) error = EPERM;
#ifdef __linux__
    if (!error && (pidfd = owned_pidfd_open(pid)) < 0) error = errno ? errno : ENOTSUP;
#endif
    if (!error && (identity = owned_start_identity(pid)) == 0) error = ESRCH;
    if (error) {
        if (pidfd >= 0) (void)owned_signal_group_pinned(pid, pid, pidfd, SIGKILL);
        else (void)kill(-pid, SIGKILL);
        int status; while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
        close(exec_pipe[0]); close(out_pipe[0]); close(err_pipe[0]);
        if (pipe_stdin) close(in_pipe[1]);
        if (pidfd >= 0) close(pidfd);
        RT_OWNED_HOST_FREE(input_copy); receipt->runtime_error = error;
        owned_release(index, generation); return false;
    }
    int exec_error = 0;
#ifdef __linux__
    if (v4) {
        int child_reaped = 0;
        int64_t confirmed_ns = -1;
        uint64_t exec_eintr = 0;
        int failure_class = RT_OWNED_EXEC_FAILURE_PROVIDER_V4;
        int confirmed = owned_confirm_exec_v4(
            pid, exec_pipe[0], v4->execution_deadline_ns, &confirmed_ns,
            &exec_eintr, &child_reaped, &exec_error, &failure_class, NULL);
        if (v4->eintr_retries_out)
            *v4->eintr_retries_out = owned_add_sat(
                *v4->eintr_retries_out, exec_eintr);
        close(exec_pipe[0]);
        if (!confirmed) {
            if (!child_reaped) {
                (void)owned_signal_group_pinned(pid, pid, pidfd, SIGKILL);
                int status; while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
            }
            close(out_pipe[0]); close(err_pipe[0]);
            if (pipe_stdin) close(in_pipe[1]);
            if (pidfd >= 0) close(pidfd);
            RT_OWNED_HOST_FREE(input_copy);
            receipt->runtime_error = exec_error ? exec_error : EIO;
            owned_release(index, generation); return false;
        }
        if (v4->exec_confirmed_ns_out)
            *v4->exec_confirmed_ns_out = confirmed_ns;
    } else
#endif
    {
        ssize_t exec_bytes;
        do exec_bytes = read(exec_pipe[0], &exec_error, sizeof(exec_error));
        while (exec_bytes < 0 && errno == EINTR);
        close(exec_pipe[0]);
        if (exec_bytes != 0) {
            int saved = exec_bytes == (ssize_t)sizeof(exec_error)
                ? exec_error : (errno ? errno : EIO);
            (void)kill(-pid, SIGKILL);
            int status; while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
            close(out_pipe[0]); close(err_pipe[0]); if (pipe_stdin) close(in_pipe[1]);
            if (pidfd >= 0) close(pidfd);
            RT_OWNED_HOST_FREE(input_copy); receipt->runtime_error = saved;
            owned_release(index, generation); return false;
        }
    }
    RtOwnedCapturedByte* retained = NULL;
    if (max_output_bytes) {
        if (max_output_bytes > SIZE_MAX / sizeof(*retained)) error = EOVERFLOW;
        else if (!(retained = (RtOwnedCapturedByte*)RT_OWNED_HOST_MALLOC(
                         (size_t)max_output_bytes * sizeof(*retained)))) error = ENOMEM;
    }
    if (!error && (!owned_set_nonblocking(out_pipe[0]) || !owned_set_nonblocking(err_pipe[0]) ||
                   (pipe_stdin && !owned_set_nonblocking(in_pipe[1])))) error = errno ? errno : EIO;
    if (error) {
        if (pidfd >= 0) (void)owned_signal_group_pinned(pid, pid, pidfd, SIGKILL);
        else (void)kill(-pid, SIGKILL);
        int status; pid_t reaped; do reaped = waitpid(pid, &status, 0); while (reaped < 0 && errno == EINTR);
        (void)reaped;
        close(out_pipe[0]); close(err_pipe[0]); if (pipe_stdin) close(in_pipe[1]); if (pidfd >= 0) close(pidfd);
        RT_OWNED_HOST_FREE(retained); RT_OWNED_HOST_FREE(input_copy);
        receipt->runtime_error = error; owned_release(index, generation); return false;
    }
    pthread_mutex_lock(&rt_owned_lock);
    RtOwnedSlot* slot = &rt_owned_slots[index];
    if (slot->generation != generation || slot->pid != -1) {
        pthread_mutex_unlock(&rt_owned_lock);
        (void)owned_signal_group_pinned(pid, pid, pidfd, SIGKILL);
        int status; while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
        close(out_pipe[0]); close(err_pipe[0]); if (pipe_stdin) close(in_pipe[1]);
        if (pidfd >= 0) close(pidfd);
        RT_OWNED_HOST_FREE(retained); RT_OWNED_HOST_FREE(input_copy);
        receipt->runtime_error = ESTALE; owned_release(index, generation); return false;
    }
    slot->pid = pid; slot->pgid = pid; slot->pidfd = pidfd; slot->start_identity = identity;
    slot->token_high = minted.high; slot->token_low = minted.low; slot->state = 1;
    slot->out_fd = out_pipe[0]; slot->err_fd = err_pipe[0]; slot->out_open = 1; slot->err_open = 1;
    slot->in_fd = pipe_stdin ? in_pipe[1] : -1; slot->in_open = pipe_stdin;
    slot->input = input_copy; slot->input_len = input_len; slot->input_written = 0;
    memcpy(slot->input_sha256, input_sha256, sizeof(slot->input_sha256));
    slot->input_contract_v3 = pipe_stdin;
    if (pipe_stdin && input_len == 0) { close(slot->in_fd); slot->in_fd = -1; slot->in_open = 0; }
    slot->started_ms = started; slot->finished_ms = -1;
    slot->next_tree_sample_ms = started;
    slot->request_started_ns = v4 ? v4->request_started_ns : -1;
    slot->prepared_ns = v4 ? v4->prepared_ns : -1;
    slot->process_started_ns = v4 ? process_started_ns : -1;
    slot->exec_confirmed_ns = v4 && v4->exec_confirmed_ns_out
        ? *v4->exec_confirmed_ns_out : -1;
    slot->leader_waited_ns = -1; slot->tree_empty_ns = -1;
    slot->execution_deadline_ns = v4 ? v4->execution_deadline_ns : -1;
    slot->kill_deadline_ns = v4 ? v4->kill_deadline_ns : -1;
    slot->cleanup_deadline_ns = v4 ? v4->cleanup_deadline_ns : -1;
    if (v4 && v4->eintr_retries_out)
        slot->eintr_retries = *v4->eintr_retries_out;
    slot->timeout_ms = timeout_ms; slot->term_grace_ms = term_grace_ms;
    slot->term_at_ms = -1; slot->drain_deadline_ms = -1;
    slot->output_limit = max_output_bytes;
    /* Legacy V2/V3 callers retain the established combined ceiling.  The
     * observation adapter may narrow these two stream ceilings exactly once
     * before its first poll without increasing the preallocated total. */
    slot->stdout_limit = max_output_bytes;
    slot->stderr_limit = max_output_bytes;
    slot->retained = retained;
    pthread_mutex_unlock(&rt_owned_lock);
    *token = minted; receipt->accepted = 1; return true;
#endif
}

bool rt_process_owned_start_v2(const char* cmd, const char* const* argv,
                               int64_t timeout_ms, int64_t term_grace_ms,
                               uint64_t max_output_bytes, RtOwnedProcessTokenV2* token,
                               RtOwnedProcessStartReceiptV2* receipt) {
    return owned_process_start(cmd, argv, NULL, 0, 0, -1, NULL, timeout_ms, term_grace_ms,
                               max_output_bytes, token, receipt);
}

#ifndef RT_OWNED_DARWIN_V4 /* Darwin: shared V3 ENOTSUP stubs below. */
bool rt_process_owned_start_v3(const char* cmd, const char* const* argv,
                               const uint8_t* input, uint64_t input_len,
                               int64_t timeout_ms, int64_t term_grace_ms,
                               uint64_t max_output_bytes, RtOwnedProcessTokenV2* token,
                               RtOwnedProcessStartReceiptV2* receipt) {
    if (input_len > RT_OWNED_PROCESS_MAX_INPUT_BYTES || (input_len && !input)) {
        if (token) memset(token, 0, sizeof(*token));
        if (receipt) { memset(receipt, 0, sizeof(*receipt)); receipt->version = RT_OWNED_PROCESS_INPUT_VERSION; receipt->runtime_error = EINVAL; }
        return false;
    }
    bool ok = owned_process_start(cmd, argv, input, input_len, 1, -1, NULL, timeout_ms,
                                  term_grace_ms, max_output_bytes, token, receipt);
    if (receipt) receipt->version = RT_OWNED_PROCESS_INPUT_VERSION;
    return ok;
}

bool rt_process_owned_start_pinned_v3(int64_t executable_handle,
                                      const char* const* argv,
                                      const uint8_t* input, uint64_t input_len,
                                      int64_t timeout_ms, int64_t term_grace_ms,
                                      uint64_t max_output_bytes,
                                      RtOwnedProcessTokenV2* token,
                                      RtOwnedProcessStartReceiptV2* receipt) {
    int private_fd = (int)rt_process_acquire_pinned_executable(executable_handle);
    if (private_fd < 0) {
        if (token) memset(token, 0, sizeof(*token));
        if (receipt) { memset(receipt, 0, sizeof(*receipt)); receipt->version = RT_OWNED_PROCESS_INPUT_VERSION; receipt->runtime_error = ESTALE; }
        return false;
    }
    bool ok = owned_process_start("simple-pinned-executable", argv, input, input_len, 1,
                                  private_fd, NULL, timeout_ms, term_grace_ms, max_output_bytes,
                                  token, receipt);
    if (receipt) receipt->version = RT_OWNED_PROCESS_INPUT_VERSION;
    return ok;
}

#endif /* !RT_OWNED_DARWIN_V4 */

#ifdef RT_OWNED_DARWIN_V4
/* Live members of `group`, excluding zombies (they cannot run or hold capture
 * descriptors). Same rule as sosix_darwin_process_group_live, which lives in a
 * header this translation unit includes only after the owner. A sampling
 * failure never means absence. */
static int owned_darwin_group_live(pid_t group, size_t* live) {
    int mib[4] = {CTL_KERN, KERN_PROC, KERN_PROC_PGRP, group};
    for (int attempt = 0; attempt < 3; attempt++) {
        size_t bytes = 0;
        if (sysctl(mib, 4, NULL, &bytes, NULL, 0) != 0) return errno ? errno : EIO;
        if (bytes > 16U * 1024U * 1024U) return EOVERFLOW;
        size_t capacity = bytes + 32 * sizeof(struct kinfo_proc);
        struct kinfo_proc* processes = (struct kinfo_proc*)RT_OWNED_HOST_MALLOC(capacity);
        if (!processes) return ENOMEM;
        bytes = capacity;
        if (sysctl(mib, 4, processes, &bytes, NULL, 0) != 0) {
            int error = errno ? errno : EIO;
            RT_OWNED_HOST_FREE(processes);
            if (error == ENOMEM) continue;
            return error;
        }
        if (bytes % sizeof(*processes) != 0) { RT_OWNED_HOST_FREE(processes); return EPROTO; }
        size_t count = 0;
        for (size_t i = 0; i < bytes / sizeof(*processes); i++)
            if (processes[i].kp_proc.p_stat != SZOMB) count++;
        RT_OWNED_HOST_FREE(processes);
        *live = count;
        return 0;
    }
    return EAGAIN;
}
#endif

#ifdef __linux__
/* Live members of process group `group`, excluding zombies, from a /proc scan
 * (Linux has no KERN_PROC_PGRP). Each /proc/<pid>/stat is split at the LAST
 * ')' because comm may itself contain spaces and parentheses; the fields that
 * follow are state, ppid, pgrp. A process that exits mid-scan (ENOENT/ESRCH)
 * is absent; any other read failure is a sampling failure, never absence.
 * Called only for an exited, still-unreaped group leader (the retire check)
 * and at the cleanup deadline -- never on an ordinary poll tick. */
static int owned_linux_group_live(pid_t group, size_t* live) {
    DIR* proc = opendir("/proc");
    if (!proc) return errno ? errno : EIO;
    size_t count = 0;
    int failure = 0;
    struct dirent* entry;
    while ((entry = readdir(proc)) != NULL) {
        const char* name = entry->d_name;
        if (name[0] < '1' || name[0] > '9') continue;
        int numeric = 1;
        for (const char* c = name; *c; c++) if (*c < '0' || *c > '9') { numeric = 0; break; }
        if (!numeric) continue;
        char path[64];
        if (snprintf(path, sizeof(path), "/proc/%s/stat", name) >= (int)sizeof(path)) continue;
        int fd = open(path, O_RDONLY | O_CLOEXEC);
        if (fd < 0) {
            if (errno != ENOENT && errno != ESRCH && failure == 0) failure = errno;
            continue;
        }
        char line[1024];
        ssize_t length;
        do length = read(fd, line, sizeof(line) - 1); while (length < 0 && errno == EINTR);
        int read_error = length < 0 ? errno : 0;
        close(fd);
        if (length <= 0) {
            if (read_error != 0 && read_error != ESRCH && read_error != ENOENT && failure == 0)
                failure = read_error;
            continue;
        }
        line[length] = 0;
        char* close_paren = strrchr(line, ')');
        if (!close_paren) { if (failure == 0) failure = EPROTO; continue; }
        char state = 0; long parent = 0, pgrp = 0;
        if (sscanf(close_paren + 1, " %c %ld %ld", &state, &parent, &pgrp) != 3) {
            if (failure == 0) failure = EPROTO;
            continue;
        }
        if ((pid_t)pgrp == group && state != 'Z' && state != 'X' && state != 'x') count++;
    }
    closedir(proc);
    if (failure) return failure;
    *live = count;
    return 0;
}

/* Fail closed: ProcessGroup retirement is advertised and admitted on Linux
 * only when this process can read and parse its own /proc stat entry. */
static int owned_linux_group_retire_available(void) {
    size_t live = 0;
    return owned_linux_group_live(getpgrp(), &live) == 0 && live > 0;
}
#endif

/* Called with the slot lock held, only after waitid(WNOWAIT) observed the
 * exited but unreaped leader. Leader-only slots are always ready. A
 * ProcessGroup slot is ready only when its pinned group has no live member;
 * otherwise every remaining member is sent SIGKILL and the caller retries. */
static int owned_group_retire_ready(RtOwnedSlot* slot) {
    if (!slot->group_retire) return 1;
#if defined(RT_OWNED_DARWIN_V4) || defined(__linux__)
    int64_t now = owned_now_ns();
    if (now < 0) { slot->clock_failed = 1; return 0; }
    owned_arm_unlimited_cleanup(slot, now, 0);
    /* Bounded: a member that cannot be killed or that joined the group must
     * not strand the leader. Reap it, but never claim an empty tree. */
    if (slot->cleanup_deadline_ns > 0 && now >= slot->cleanup_deadline_ns) {
        slot->group_incomplete = 1;
        if (slot->runtime_error == 0 || slot->runtime_error == slot->group_sample_error)
            slot->runtime_error = ETIMEDOUT;
        return 1;
    }
    size_t live = 1;
    /* Scan first; signal only a group the scan found non-empty. The exited but
     * unreaped leader pins pgid == its pid, so the id cannot be recycled
     * between this scan and the kill below. */
#ifdef RT_OWNED_DARWIN_V4
    int error = owned_darwin_group_live(slot->pgid, &live);
#else
    int error = owned_linux_group_live(slot->pgid, &live);
#endif
    if (error) {
        if (slot->runtime_error == 0) { slot->runtime_error = error; slot->group_sample_error = error; }
        return 0;
    }
    if (slot->group_sample_error && slot->runtime_error == slot->group_sample_error)
        slot->runtime_error = 0;
    slot->group_sample_error = 0;
    if (live == 0) return 1;
    if (kill(-slot->pgid, SIGKILL) != 0 && errno != ESRCH && errno != EPERM &&
        slot->runtime_error == 0)
        slot->runtime_error = errno;
    return 0;
#else
    return 0;
#endif
}

/* The V2 poll engine. On Darwin only the observation V4 owner reaches it; the
 * public V2 entry point below keeps its explicit ENOTSUP answer there. */
static bool owned_poll_v2_core(RtOwnedProcessTokenV2 token, int64_t wait_ms,
                               char* out, uint64_t out_cap, char* err,
                               uint64_t err_cap,
                               RtOwnedProcessPollReceiptV2* receipt) {
    if (!receipt || (out_cap && !out) || (err_cap && !err) || wait_ms < 0 || wait_ms > 1000) return false;
    memset(receipt, 0, sizeof(*receipt)); receipt->version = RT_OWNED_PROCESS_ASYNC_VERSION;
#if !defined(__linux__) && !defined(RT_OWNED_DARWIN_V4)
    (void)token; (void)wait_ms; (void)out; (void)out_cap; (void)err; (void)err_cap;
    receipt->runtime_error = ENOTSUP; return false;
#else
    RtOwnedSlot* slot = owned_token_acquire(token, NULL);
    if (!slot) { receipt->runtime_error = ESTALE; return false; }
    pthread_mutex_lock(slot->state_lock);
    if (slot->state == 2) {
        uint64_t out_delivered = owned_async_deliver(slot, 0, out, out_cap);
        uint64_t err_delivered = owned_async_deliver(slot, 1, err, err_cap);
        owned_async_fill_poll(slot, receipt, out_delivered, err_delivered);
        pthread_mutex_unlock(slot->state_lock);
        owned_token_release(slot);
        return true;
    }
    int64_t poll_now_sample = owned_now_ms();
    if (!slot->reaped && !slot->group_retire && poll_now_sample >= 0 &&
        poll_now_sample >= slot->next_tree_sample_ms) {
        RtOwnedTreeSample sample = owned_sample_process_group(slot->pid);
        if (sample.pids > 0) {
            slot->sample_evidence_flags |= RT_PROCESS_EVIDENCE_SAMPLED_TREE;
            if (sample.charge_bytes > slot->sample_peak_tree_charge_bytes)
                slot->sample_peak_tree_charge_bytes = sample.charge_bytes;
            if (sample.io_read_bytes > slot->sample_io_read_bytes)
                slot->sample_io_read_bytes = sample.io_read_bytes;
            if (sample.io_write_bytes > slot->sample_io_write_bytes)
                slot->sample_io_write_bytes = sample.io_write_bytes;
            if (sample.pids > slot->sample_pids_peak)
                slot->sample_pids_peak = sample.pids;
        }
        slot->next_tree_sample_ms = poll_now_sample + 50;
    }
    int64_t before_poll = owned_now_ms();
    if (before_poll < 0 && slot->request_started_ns >= 0) {
        slot->clock_failed = 1;
        wait_ms = 0;
        before_poll = 0;
    }
    int64_t earliest = before_poll + 25;
    int64_t timeout_at = slot->started_ms + slot->timeout_ms;
    if (slot->timeout_ms > 0 && timeout_at < earliest) earliest = timeout_at;
    /* Once KILL was sent there is no remaining grace deadline.  Retaining the
     * expired TERM deadline would clamp every later caller poll to zero and
     * prevent bounded progress to the reaping observation. */
    if (slot->request_started_ns < 0 && slot->term_sent && !slot->kill_sent &&
        slot->term_at_ms + slot->term_grace_ms < earliest)
        earliest = slot->term_at_ms + slot->term_grace_ms;
    if (slot->reaped && slot->drain_deadline_ms >= 0 && slot->drain_deadline_ms < earliest)
        earliest = slot->drain_deadline_ms;
    int64_t deadline_wait = earliest > before_poll ? earliest - before_poll : 0;
    if (wait_ms > deadline_wait) wait_ms = deadline_wait;
    struct pollfd pfds[3]; nfds_t count = 0; int oi = -1, ei = -1, ii = -1;
    if (slot->out_open) { oi = (int)count; pfds[count++] = (struct pollfd){slot->out_fd, POLLIN|POLLHUP|POLLERR, 0}; }
    if (slot->err_open) { ei = (int)count; pfds[count++] = (struct pollfd){slot->err_fd, POLLIN|POLLHUP|POLLERR, 0}; }
    if (slot->in_open) { ii = (int)count; pfds[count++] = (struct pollfd){slot->in_fd, POLLOUT|POLLHUP|POLLERR, 0}; }
    int rc;
    int64_t poll_deadline = before_poll + wait_ms;
    int poll_wait = (int)wait_ms;
    for (;;) {
        rc = poll(pfds, count, poll_wait);
        if (rc >= 0 || errno != EINTR) break;
        slot->eintr_retries = owned_add_sat(slot->eintr_retries, 1);
        int64_t after_interrupt = owned_now_ms();
        if (after_interrupt < 0) {
            if (slot->request_started_ns >= 0) slot->clock_failed = 1;
            rc = -1;
            errno = EIO;
            break;
        }
        if (after_interrupt >= poll_deadline) {
            rc = 0;
            break;
        }
        poll_wait = (int)(poll_deadline - after_interrupt);
    }
    if (rc < 0) slot->runtime_error = errno;
    /* Reserve half of every turn for each ready stream before redistributing
     * unused budget. A continuously readable stdout cannot starve stderr. */
    uint64_t out_budget = RT_OWNED_DRAIN_QUANTUM / 2;
    uint64_t err_budget = RT_OWNED_DRAIN_QUANTUM - out_budget;
    int out_ready = oi >= 0 && (pfds[oi].revents & (POLLIN|POLLHUP|POLLERR));
    int err_ready = ei >= 0 && (pfds[ei].revents & (POLLIN|POLLHUP|POLLERR));
    if (out_ready)
        owned_async_capture_one(slot, slot->out_fd, 0, &slot->out_open, &out_budget);
    if (err_ready)
        owned_async_capture_one(slot, slot->err_fd, 1, &slot->err_open, &err_budget);
    uint64_t spare_budget = out_budget + err_budget;
    if (out_ready && spare_budget)
        owned_async_capture_one(slot, slot->out_fd, 0, &slot->out_open, &spare_budget);
    if (err_ready && spare_budget)
        owned_async_capture_one(slot, slot->err_fd, 1, &slot->err_open, &spare_budget);
    if (ii >= 0 && (pfds[ii].revents & (POLLOUT|POLLHUP|POLLERR))) owned_async_write_input(slot);
    if (!slot->out_open) slot->out_fd = -1;
    if (!slot->err_open) slot->err_fd = -1;
    siginfo_t info; memset(&info, 0, sizeof(info));
    int wr = 0;
    if (!slot->reaped) {
        for (;;) {
            wr = waitid(P_PID, (id_t)slot->pid, &info, WEXITED|WNOHANG|WNOWAIT);
            if (wr >= 0 || errno != EINTR) break;
            slot->eintr_retries = owned_add_sat(slot->eintr_retries, 1);
            if (slot->request_started_ns >= 0) {
                int64_t retry_now = owned_now_ms();
                if (retry_now >= 0 && retry_now < poll_deadline) continue;
                if (retry_now < 0) slot->clock_failed = 1;
                errno = retry_now < 0 ? EIO : ETIMEDOUT;
                break;
            }
        }
    }
    int64_t now = owned_now_ms();
    if (now < 0 && slot->request_started_ns >= 0) {
        slot->clock_failed = 1;
        now = before_poll;
    }
    /* Side-effecting (may SIGKILL surviving group members); evaluated only
     * for an exited, still-unreaped leader. */
    int leader_retire_pending = wr == 0 && info.si_pid == slot->pid && !slot->reaped &&
        !owned_group_retire_ready(slot);
    if (leader_retire_pending) {
        /* ProcessGroup policy: the exited but unreaped leader still pins the
         * group id. Its surviving members were signalled; keep the leader
         * unreaped until a zero-live sample, bounded by the cleanup deadline. */
    } else if (wr == 0 && info.si_pid == slot->pid && !slot->reaped) {
        /* waitid observed the same pidfd-pinned leader before exact reap. */
        slot->identity_revalidated = 1;
        if (slot->request_started_ns < 0)
            (void)owned_signal_group_pinned(slot->pid, slot->pgid, slot->pidfd, SIGKILL);
        memset(&slot->child_usage, 0, sizeof(slot->child_usage));
        pid_t waited;
        for (;;) {
            waited = wait4(slot->pid, &slot->status, 0, &slot->child_usage);
            if (waited >= 0 || errno != EINTR) break;
            slot->eintr_retries = owned_add_sat(slot->eintr_retries, 1);
            if (slot->request_started_ns >= 0) {
                int64_t retry_now = owned_now_ms();
                if (retry_now >= 0 && retry_now < poll_deadline) continue;
                if (retry_now < 0) slot->clock_failed = 1;
                errno = retry_now < 0 ? EIO : ETIMEDOUT;
                break;
            }
        }
        if (waited == slot->pid) {
            slot->child_usage_available = 1;
            slot->reaped = 1;
            slot->finished_ms = now;
            slot->leader_waited_ns = owned_now_ns();
            slot->tree_empty_ns = slot->leader_waited_ns;
            owned_arm_unlimited_cleanup(slot, slot->leader_waited_ns, 0);
            slot->drain_deadline_ms = slot->cleanup_deadline_ns >= 0
                ? (slot->cleanup_deadline_ns + 999999) / 1000000
                : now + RT_OWNED_POST_REAP_DRAIN_MS;
            if (slot->runtime_error == ESTALE) slot->runtime_error = 0;
        }
        else slot->runtime_error = errno ? errno : ECHILD;
    } else if (!slot->reaped && wr < 0) slot->runtime_error = errno;
    if (!slot->reaped && slot->request_started_ns < 0 &&
        (slot->cancel_requested || (slot->timeout_ms > 0 && now - slot->started_ms >= slot->timeout_ms)) &&
        !slot->term_sent) {
        slot->timed_out = !slot->cancel_requested;
        enum OwnedSignalOutcome outcome = owned_async_signal_or_reap(slot, SIGTERM, now);
        if (outcome == OWNED_SIGNAL_SENT) {
            slot->identity_revalidated = 1; slot->term_sent = 1; slot->term_at_ms = now;
        } else if (outcome == OWNED_SIGNAL_REAPED) {
            slot->identity_revalidated = 1; slot->runtime_error = 0;
        }
    }
    if (!slot->reaped && slot->request_started_ns < 0 && slot->term_sent &&
        !slot->kill_sent && now - slot->term_at_ms >= slot->term_grace_ms) {
        enum OwnedSignalOutcome outcome = owned_async_signal_or_reap(slot, SIGKILL, now);
        if (outcome == OWNED_SIGNAL_SENT) slot->kill_sent = 1;
        else if (outcome == OWNED_SIGNAL_REAPED) slot->runtime_error = 0;
    }
    if (slot->reaped && slot->drain_deadline_ms >= 0 && now >= slot->drain_deadline_ms)
        owned_async_close_pipes_truncated(slot);
    if (slot->reaped && slot->in_open) {
        if (slot->input_written != slot->input_len && slot->runtime_error == 0)
            slot->runtime_error = EPIPE;
        owned_async_close_input(slot);
    }
    if (slot->reaped && !slot->out_open && !slot->err_open) slot->state = 2;
    uint64_t out_delivered = owned_async_deliver(slot, 0, out, out_cap);
    uint64_t err_delivered = owned_async_deliver(slot, 1, err, err_cap);
    owned_async_fill_poll(slot, receipt, out_delivered, err_delivered);
    pthread_mutex_unlock(slot->state_lock);
    owned_token_release(slot);
    return receipt->runtime_error == 0;
#endif
}

bool rt_process_owned_poll_v2(RtOwnedProcessTokenV2 token, int64_t wait_ms,
                              char* out, uint64_t out_cap, char* err,
                              uint64_t err_cap,
                              RtOwnedProcessPollReceiptV2* receipt) {
    return owned_poll_v2_core(token, wait_ms, out, out_cap, err, err_cap, receipt);
}

static bool owned_input_receipt_v3_core(RtOwnedProcessTokenV2 token,
                                        RtOwnedProcessInputReceiptV3* receipt) {
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt)); receipt->version = RT_OWNED_PROCESS_INPUT_VERSION;
    RtOwnedSlot* slot = owned_token_acquire(token, NULL);
    if (!slot) { receipt->runtime_error = ESTALE; return false; }
    pthread_mutex_lock(slot->state_lock);
    if (!slot->input_contract_v3) {
        pthread_mutex_unlock(slot->state_lock); owned_token_release(slot);
        receipt->runtime_error = EPROTO; return false;
    }
    receipt->input_bytes_accepted = slot->input_len;
    receipt->input_bytes_written = slot->input_written;
    memcpy(receipt->input_sha256, slot->input_sha256, sizeof(receipt->input_sha256));
    receipt->stdin_closed = !slot->in_open;
    receipt->terminal = slot->state == 2;
    receipt->reaped = slot->reaped;
    receipt->runtime_error = slot->runtime_error;
    pthread_mutex_unlock(slot->state_lock); owned_token_release(slot);
    return receipt->runtime_error == 0;
}

#ifndef RT_OWNED_DARWIN_V4 /* Darwin: shared V3 ENOTSUP stubs below. */
bool rt_process_owned_input_receipt_v3(RtOwnedProcessTokenV2 token,
                                       RtOwnedProcessInputReceiptV3* receipt) {
    return owned_input_receipt_v3_core(token, receipt);
}
#endif /* !RT_OWNED_DARWIN_V4 */

bool rt_process_owned_cancel_v2(RtOwnedProcessTokenV2 token,
                                RtOwnedProcessCancelReceipt* receipt) {
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_ASYNC_VERSION;
#if !defined(__linux__) && !defined(RT_OWNED_DARWIN_V4)
    (void)token; receipt->runtime_error = ENOTSUP; return false;
#else
    RtOwnedSlot* slot = owned_token_acquire(token, NULL);
    if (!slot) { receipt->runtime_error = ESTALE; return false; }
    pthread_mutex_lock(slot->state_lock);
    receipt->pid = slot->pid; receipt->start_identity = slot->start_identity;
    if (slot->state == 1) slot->cancel_requested = 1;
    receipt->accepted = 1;
    int64_t grace_ms = slot->term_grace_ms;
    pthread_mutex_unlock(slot->state_lock);
    /* The registry remains published while synchronous cancellation drives the
     * complete TERM/grace/KILL/reap path.  NULL buffers drain into retained
     * lease-owned storage, so this does not steal caller-visible output. */
    RtOwnedProcessPollReceiptV2 poll;
    int64_t attempts = (grace_ms + RT_OWNED_POST_REAP_DRAIN_MS + 1000 + 9) / 10;
    for (int64_t i = 0; i < attempts; i++) {
        (void)rt_process_owned_poll_v2(token, 10, NULL, 0, NULL, 0, &poll);
        /* Capture/provider errors are result data, not authority to abandon a
         * live child.  Poll retains the first error, but cancellation still
         * owns TERM, grace, KILL, exact reap, and terminalization. */
        if (poll.terminal) break;
    }
    pthread_mutex_lock(slot->state_lock);
    receipt->term_sent = slot->term_sent;
    receipt->runtime_error = slot->runtime_error;
    int terminal = slot->state == 2;
    pthread_mutex_unlock(slot->state_lock);
    owned_token_release(slot);
    return terminal && receipt->runtime_error == 0;
#endif
}

#if defined(RT_PROCESS_OWNED_TESTING) || defined(RT_PROCESS_OWNED_CORE_ONLY)
bool rt_process_owned_test_legacy_cancel_v2(RtOwnedProcessTokenV2 token) {
    RtOwnedSlot* slot = owned_token_acquire(token, NULL);
    if (!slot) return false;
    pthread_mutex_lock(slot->state_lock);
    uint64_t generation = slot->generation, identity = slot->start_identity;
    int64_t pid = slot->pid;
    uint32_t index = (uint32_t)(slot - rt_owned_slots);
    pthread_mutex_unlock(slot->state_lock);
    owned_token_release(slot);
    RtOwnedProcessCancelReceipt receipt;
    return rt_process_owned_cancel(index, generation, pid, identity, &receipt);
}
#endif

bool rt_process_owned_result_v2(RtOwnedProcessTokenV2 token,
                                RtOwnedProcessResultV2* result) {
    if (!result) return false;
    memset(result, 0, sizeof(*result));
    result->version = RT_OWNED_PROCESS_ASYNC_VERSION;
#if !defined(__linux__) && !defined(RT_OWNED_DARWIN_V4)
    (void)token; result->runtime_error = ENOTSUP; return false;
#else
    RtOwnedSlot* slot = owned_token_acquire(token, NULL);
    if (!slot) { result->runtime_error = ESTALE; return false; }
    pthread_mutex_lock(slot->state_lock);
    if (slot->state != 2) {
        pthread_mutex_unlock(slot->state_lock); owned_token_release(slot);
        result->runtime_error = EAGAIN; return false;
    }
    owned_async_fill_result(slot, result);
    pthread_mutex_unlock(slot->state_lock); owned_token_release(slot);
    return result->runtime_error == 0;
#endif
}

bool rt_process_owned_observation_v1(RtOwnedProcessTokenV2 token,
                                     RtOwnedProcessObservationV1* observation) {
    if (!observation) return false;
    memset(observation, 0, sizeof(*observation));
    observation->version = RT_OWNED_PROCESS_OBSERVATION_VERSION;
#if !defined(__linux__) && !defined(RT_OWNED_DARWIN_V4)
    (void)token; observation->runtime_error = ENOTSUP; return false;
#else
    RtOwnedSlot* slot = owned_token_acquire(token, NULL);
    if (!slot) { observation->runtime_error = ESTALE; return false; }
    pthread_mutex_lock(slot->state_lock);
    if (slot->state != 2) {
        pthread_mutex_unlock(slot->state_lock); owned_token_release(slot);
        observation->runtime_error = EAGAIN; return false;
    }
    if (slot->child_usage_available) {
        observation->evidence_flags |= RT_PROCESS_EVIDENCE_DIRECT_CHILD_RUSAGE;
        observation->user_cpu_ms = owned_timeval_ms(slot->child_usage.ru_utime);
        observation->system_cpu_ms = owned_timeval_ms(slot->child_usage.ru_stime);
        observation->peak_direct_child_rss_bytes = owned_direct_child_rss_bytes(&slot->child_usage);
        /* ru_inblock/ru_oublock count operations, not bytes. Keep byte fields
         * unavailable instead of relabeling unlike evidence. */
    }
    if ((slot->sample_evidence_flags & RT_PROCESS_EVIDENCE_SAMPLED_TREE) != 0) {
        observation->evidence_flags |= RT_PROCESS_EVIDENCE_SAMPLED_TREE;
        observation->peak_tree_charge_bytes = slot->sample_peak_tree_charge_bytes;
        observation->io_read_bytes = slot->sample_io_read_bytes;
        observation->io_write_bytes = slot->sample_io_write_bytes;
        observation->pids_peak = slot->sample_pids_peak;
    }
    if (slot->reaped && WIFSIGNALED(slot->status)) {
        observation->termination_signal = WTERMSIG(slot->status);
    }
    pthread_mutex_unlock(slot->state_lock); owned_token_release(slot);
    return true;
#endif
}

static bool owned_collect_v2_core(RtOwnedProcessTokenV2 token,
                                  RtOwnedProcessResultV2* result) {
    if (!result) return false;
    memset(result, 0, sizeof(*result));
    result->version = RT_OWNED_PROCESS_ASYNC_VERSION;
#if !defined(__linux__) && !defined(RT_OWNED_DARWIN_V4)
    (void)token; result->runtime_error = ENOTSUP; return false;
#else
    pthread_mutex_lock(&rt_owned_lock);
    uint32_t index = 0; RtOwnedSlot* slot = owned_find_token_locked(token, &index);
    if (!slot || slot->collecting || slot->op_refs != 0) {
        pthread_mutex_unlock(&rt_owned_lock);
        result->runtime_error = slot ? EBUSY : ESTALE; return false;
    }
    slot->collecting = 1;
    pthread_mutex_unlock(&rt_owned_lock);
    pthread_mutex_lock(slot->state_lock);
    /* A terminal runtime error is result data, not a reason to strand the
     * lease.  Once the owner has consumed all retained output, collect must
     * release the capture, pidfd, and registry slot exactly as it does for a
     * clean exit; its false return and copied result preserve that error for
     * the caller. */
    if (slot->state != 2 || slot->launch_phase != 0 ||
        slot->stdout_delivered != slot->stdout_kept ||
        slot->stderr_delivered != slot->stderr_kept) {
        result->runtime_error = slot->state != 2 ? EAGAIN :
            EBUSY;
        pthread_mutex_unlock(slot->state_lock);
        pthread_mutex_lock(&rt_owned_lock); slot->collecting = 0; pthread_mutex_unlock(&rt_owned_lock);
        return false;
    }
    owned_async_fill_result(slot, result);
    RT_OWNED_HOST_FREE(slot->retained); slot->retained = NULL;
    if(slot->launch_exec_fd>=0){int fd=slot->launch_exec_fd;slot->launch_exec_fd=-1;close(fd);}
    int pidfd = slot->pidfd;
    if (pidfd >= 0) { close(pidfd); slot->pidfd = -1; }
    /* `collecting` was set under the registry before this slot lock.  Drop the
     * slot lock before returning to the registry so every dual-lock path is
     * registry -> slot, never the inverse.  Collecting excludes new tokens
     * and the earlier op-ref check excludes already-running operations. */
    pthread_mutex_t* keep_lock = slot->state_lock;
#ifdef RT_OWNED_DARWIN_V4
    uint64_t pin_ref = slot->darwin_pin_ref; slot->darwin_pin_ref = 0;
#endif
    pthread_mutex_unlock(keep_lock);
    pthread_mutex_lock(&rt_owned_lock);
    uint64_t keep_generation = slot->generation; int keep_retired = slot->retired;
    memset(slot, 0, sizeof(*slot)); slot->generation = keep_generation;
    slot->retired = keep_retired; slot->state_lock = keep_lock;
    pthread_mutex_unlock(&rt_owned_lock);
#ifdef RT_OWNED_DARWIN_V4
    owned_darwin_pin_release(pin_ref);
#endif
    (void)pidfd;
    (void)index;
    return result->runtime_error == 0;
#endif
}

bool rt_process_owned_collect_v2(RtOwnedProcessTokenV2 token,
                                 RtOwnedProcessResultV2* result) {
    return owned_collect_v2_core(token, result);
}

#ifndef RT_OWNED_DARWIN_V4 /* Darwin: shared ENOTSUP stubs below. */
/* The language ABI never receives the V2 token.  This small registry maps a
 * separately minted random positive handle to that token and serializes the
 * one operation that can consume a core lease.  `closing` prevents a release
 * from racing a newly admitted projection, while `refs` lets in-flight polls
 * finish against their stable token snapshot. */
#define RT_OWNED_ADAPTER_SLOTS RT_OWNED_PROCESS_SLOTS
#define RT_OWNED_ADAPTER_MAX_ARGS 4096
#define RT_OWNED_ADAPTER_MAX_ARG_BYTES (1024U * 1024U)
#define RT_OWNED_ADAPTER_MAX_POLL_BYTES (64U * 1024U)
typedef struct RtOwnedAdapterSlot {
    RtOwnedProcessTokenV2 token;
    uint64_t handle;
    uint32_t refs;
    int active;
    int closing;
} RtOwnedAdapterSlot;

static RtOwnedAdapterSlot rt_owned_adapter_slots[RT_OWNED_ADAPTER_SLOTS];
static pthread_mutex_t rt_owned_adapter_lock = PTHREAD_MUTEX_INITIALIZER;

#endif /* !RT_OWNED_DARWIN_V4 */

static SplArray* owned_adapter_values(const int64_t* values, int64_t count) {
    SplArray* result = rt_array_new(count);
    if (!result) return NULL;
    for (int64_t i = 0; i < count; i++) {
        if (!rt_array_push(result, rt_value_int(values[i]))) {
            rt_array_free(result);
            return NULL;
        }
    }
    return result;
}

RT_OWNED_MAYBE_UNUSED static int owned_adapter_fill_reserved_values(SplArray* result,
                                              const int64_t* values,
                                              int64_t count) {
    if (!result || rt_array_len(result) != 0) return 0;
    for (int64_t i = 0; i < count; i++)
        if (!rt_array_push(result, rt_value_int(values[i]))) return 0;
    return 1;
}

static SplArray* owned_adapter_bytes(const char* bytes, uint64_t count) {
    if (count > INT64_MAX) return NULL;
    SplArray* result = rt_array_new((int64_t)count);
    if (!result) return NULL;
    for (uint64_t i = 0; i < count; i++) {
        if (!rt_array_push(result, rt_value_int((unsigned char)bytes[i]))) {
            rt_array_free(result);
            return NULL;
        }
    }
    return result;
}

#ifndef RT_OWNED_DARWIN_V4 /* Darwin: shared ENOTSUP stubs below. */
static SplArray* owned_adapter_poll_error(int error) {
    const int64_t fields[] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, error };
    SplArray* out = owned_adapter_bytes("", 0);
    SplArray* err = owned_adapter_bytes("", 0);
    SplArray* receipt = owned_adapter_values(fields, 17);
    SplArray* tuple = NULL;
    if (out && err && receipt && (tuple = rt_array_new(3)) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)out) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)err) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)receipt)) return tuple;
    if (tuple) rt_array_free(tuple);
    if (out) rt_array_free(out);
    if (err) rt_array_free(err);
    if (receipt) rt_array_free(receipt);
    return NULL;
}

static int owned_adapter_handle_live_locked(uint64_t handle) {
    for (uint32_t i = 0; i < RT_OWNED_ADAPTER_SLOTS; i++)
        if (rt_owned_adapter_slots[i].active && rt_owned_adapter_slots[i].handle == handle)
            return 1;
    return 0;
}

static int owned_adapter_reserve(uint32_t* index, uint64_t* handle) {
    if (pthread_mutex_lock(&rt_owned_adapter_lock) != 0) return 0;
    uint32_t free_index = RT_OWNED_ADAPTER_SLOTS;
    for (uint32_t i = 0; i < RT_OWNED_ADAPTER_SLOTS; i++) {
        if (!rt_owned_adapter_slots[i].active) { free_index = i; break; }
    }
    if (free_index == RT_OWNED_ADAPTER_SLOTS) {
        pthread_mutex_unlock(&rt_owned_adapter_lock); errno = EAGAIN; return 0;
    }
    for (int attempt = 0; attempt < 16; attempt++) {
        RtOwnedProcessTokenV2 entropy = {0, 0};
        if (!owned_token_random(&entropy)) break;
        /* Keep handles in Simple's immediate positive integer range, avoiding
         * heap-box allocation or truncating OOM fallback during publication. */
        uint64_t candidate = entropy.low & UINT64_C(0x0fffffffffffffff);
        if (candidate && !owned_adapter_handle_live_locked(candidate)) {
            RtOwnedAdapterSlot* slot = &rt_owned_adapter_slots[free_index];
            memset(slot, 0, sizeof(*slot));
            slot->handle = candidate;
            slot->active = 1; /* reserved, not yet externally visible */
            *index = free_index; *handle = candidate;
            pthread_mutex_unlock(&rt_owned_adapter_lock);
            return 1;
        }
    }
    pthread_mutex_unlock(&rt_owned_adapter_lock);
    if (!errno) errno = EAGAIN;
    return 0;
}

static void owned_adapter_drop(uint32_t index) {
    if (pthread_mutex_lock(&rt_owned_adapter_lock) != 0) return;
    if (index < RT_OWNED_ADAPTER_SLOTS) memset(&rt_owned_adapter_slots[index], 0,
                                                sizeof(rt_owned_adapter_slots[index]));
    pthread_mutex_unlock(&rt_owned_adapter_lock);
}

static int owned_adapter_publish(uint32_t index, RtOwnedProcessTokenV2 token) {
    if (pthread_mutex_lock(&rt_owned_adapter_lock) != 0) return 0;
    int ok = index < RT_OWNED_ADAPTER_SLOTS && rt_owned_adapter_slots[index].active &&
             !rt_owned_adapter_slots[index].closing;
    if (ok) rt_owned_adapter_slots[index].token = token;
    pthread_mutex_unlock(&rt_owned_adapter_lock);
    return ok;
}

/* Claim a published adapter slot: consume=0 takes a reference, consume=1 marks an
 * unreferenced slot closing. */
static int owned_adapter_claim(int64_t raw_handle, int consume, RtOwnedProcessTokenV2* token,
                               uint32_t* index) {
    uint64_t handle = (uint64_t)raw_handle;
    if (raw_handle <= 0 || pthread_mutex_lock(&rt_owned_adapter_lock) != 0) return 0;
    for (uint32_t i = 0; i < RT_OWNED_ADAPTER_SLOTS; i++) {
        RtOwnedAdapterSlot* slot = &rt_owned_adapter_slots[i];
        if (slot->active && !slot->closing && (!consume || slot->refs == 0) &&
            slot->handle == handle && (slot->token.high || slot->token.low)) {
            if (consume) slot->closing = 1; else slot->refs++;
            *token = slot->token; *index = i;
            pthread_mutex_unlock(&rt_owned_adapter_lock);
            return 1;
        }
    }
    pthread_mutex_unlock(&rt_owned_adapter_lock);
    return 0;
}

static void owned_adapter_release_ref(uint32_t index) {
    if (pthread_mutex_lock(&rt_owned_adapter_lock) != 0) return;
    if (index < RT_OWNED_ADAPTER_SLOTS && rt_owned_adapter_slots[index].refs)
        rt_owned_adapter_slots[index].refs--;
    pthread_mutex_unlock(&rt_owned_adapter_lock);
}

static int owned_adapter_acquire(int64_t raw_handle, RtOwnedProcessTokenV2* token,
                                 uint32_t* index) {
    return owned_adapter_claim(raw_handle, 0, token, index);
}

static int owned_adapter_begin_consume(int64_t raw_handle, RtOwnedProcessTokenV2* token,
                                       uint32_t* index) {
    return owned_adapter_claim(raw_handle, 1, token, index);
}

static void owned_adapter_end_consume(uint32_t index, int consumed) {
    if (pthread_mutex_lock(&rt_owned_adapter_lock) != 0) return;
    if (index < RT_OWNED_ADAPTER_SLOTS) {
        if (consumed) memset(&rt_owned_adapter_slots[index], 0,
                             sizeof(rt_owned_adapter_slots[index]));
        else rt_owned_adapter_slots[index].closing = 0;
    }
    pthread_mutex_unlock(&rt_owned_adapter_lock);
}

static void owned_adapter_free_argv(char** argv, int64_t argc) {
    if (!argv) return;
    for (int64_t i = 0; i <= argc; i++) RT_OWNED_HOST_FREE(argv[i]);
    RT_OWNED_HOST_FREE(argv);
}

static char** owned_adapter_copy_argv(const char* command_data, uint64_t command_len,
                                      SplArray* args, int64_t* argc_out, int* error_out) {
    *argc_out = -1; *error_out = EINVAL;
    if (!command_data || !args || command_len == 0 || command_len > RT_OWNED_ADAPTER_MAX_ARG_BYTES ||
        command_len > SIZE_MAX - 1 || memchr(command_data, '\0', (size_t)command_len)) return NULL;
    int64_t argc = rt_array_len(args);
    if (argc < 0 || argc > RT_OWNED_ADAPTER_MAX_ARGS || (uint64_t)argc > SIZE_MAX / sizeof(char*) - 2) return NULL;
    char** argv = (char**)RT_OWNED_HOST_CALLOC((size_t)argc + 2, sizeof(char*));
    if (!argv) { *error_out = ENOMEM; return NULL; }
    argv[0] = (char*)RT_OWNED_HOST_MALLOC((size_t)command_len + 1);
    if (!argv[0]) { owned_adapter_free_argv(argv, argc); *error_out = ENOMEM; return NULL; }
    memcpy(argv[0], command_data, (size_t)command_len); argv[0][command_len] = '\0';
    for (int64_t i = 0; i < argc; i++) {
        int64_t value = rt_array_get(args, i);
        int64_t length = rt_string_len(value);
        const uint8_t* data = rt_string_data(value);
        if (length < 0 || !data || (uint64_t)length > RT_OWNED_ADAPTER_MAX_ARG_BYTES ||
            (uint64_t)length > SIZE_MAX - 1 || memchr(data, '\0', (size_t)length)) {
            owned_adapter_free_argv(argv, argc); return NULL;
        }
        argv[i + 1] = (char*)RT_OWNED_HOST_MALLOC((size_t)length + 1);
        if (!argv[i + 1]) { owned_adapter_free_argv(argv, argc); *error_out = ENOMEM; return NULL; }
        memcpy(argv[i + 1], data, (size_t)length); argv[i + 1][length] = '\0';
    }
    *argc_out = argc; *error_out = 0;
    return argv;
}

static SplArray* owned_adapter_result_values(const RtOwnedProcessResultV2* result) {
    const int64_t values[] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, result->exit_code,
        result->timed_out, result->cancel_requested, result->term_sent, result->kill_sent,
        result->identity_revalidated, result->reaped, result->stdout_truncated,
        result->stderr_truncated, (int64_t)result->stdout_bytes_seen,
        (int64_t)result->stderr_bytes_seen, (int64_t)result->stdout_bytes_kept,
        (int64_t)result->stderr_bytes_kept, result->runtime_error };
    return owned_adapter_values(values, (int64_t)(sizeof(values) / sizeof(values[0])));
}

SplArray* rt_process_owned_v3_capabilities_value(void) {
    int64_t available = 0;
#ifdef __linux__
    /* A pidfd for our own live process is a side-effect-free host capability
     * probe.  A seccomp policy or old kernel which rejects it cannot support
     * the identity-pinned lifecycle used by every V3 child. */
    int pidfd = owned_pidfd_open(getpid());
    if (pidfd >= 0 && owned_start_identity(getpid()) != 0) {
        close(pidfd);
        available = 1;
    } else if (pidfd >= 0) {
        close(pidfd);
    }
#endif
    const int64_t values[] = {
        RT_OWNED_PROCESS_OBSERVATION_ADAPTER_VERSION,
        available,
        available ? (int64_t)RT_PROCESS_OBSERVATION_CAP_REQUIRED : 0,
    };
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_capabilities_value", owned_adapter_values(values, 3));
}

SplArray* rt_process_owned_v3_set_capture_limits_value(int64_t handle,
                                                        int64_t stdout_limit,
                                                        int64_t stderr_limit) {
    int64_t values[] = {RT_OWNED_PROCESS_OBSERVATION_ADAPTER_VERSION, 0, EINVAL};
    RtOwnedProcessTokenV2 token;
    uint32_t adapter_index;
    if (stdout_limit < 0 || stderr_limit < 0 ||
        (uint64_t)stdout_limit > RT_OWNED_ABI_MAX_OUTPUT_BYTES ||
        (uint64_t)stderr_limit > RT_OWNED_ABI_MAX_OUTPUT_BYTES ||
        (uint64_t)stdout_limit > UINT64_MAX - (uint64_t)stderr_limit)
        return owned_adapter_values(values, 3);
    if (!owned_adapter_acquire(handle, &token, &adapter_index)) {
        values[2] = ESTALE;
        return owned_adapter_values(values, 3);
    }
    RtOwnedSlot* slot = owned_token_acquire(token, NULL);
    if (!slot) {
        values[2] = ESTALE;
        owned_adapter_release_ref(adapter_index);
        return owned_adapter_values(values, 3);
    }
    pthread_mutex_lock(slot->state_lock);
    uint64_t total = (uint64_t)stdout_limit + (uint64_t)stderr_limit;
    if (slot->state == 1 && slot->stdout_seen == 0 && slot->stderr_seen == 0 &&
        slot->stdout_delivered == 0 && slot->stderr_delivered == 0 &&
        total <= slot->output_limit) {
        slot->stdout_limit = (uint64_t)stdout_limit;
        slot->stderr_limit = (uint64_t)stderr_limit;
        values[1] = 1;
        values[2] = 0;
    } else if (slot->state != 1) {
        values[2] = EBUSY;
    }
    pthread_mutex_unlock(slot->state_lock);
    owned_token_release(slot);
    owned_adapter_release_ref(adapter_index);
    return owned_adapter_values(values, 3);
}

SplArray* rt_process_owned_v3_observation_value(int64_t handle) {
    int64_t values[15] = {
        RT_OWNED_PROCESS_OBSERVATION_ADAPTER_VERSION,
        0, -1, RT_OWNED_PROCESS_OBSERVATION_VERSION,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ESTALE,
    };
    RtOwnedProcessTokenV2 token;
    uint32_t adapter_index;
    if (!owned_adapter_acquire(handle, &token, &adapter_index))
        return SIMPLE_RT_NONNULL("rt_process_owned_v3_observation_value", owned_adapter_values(values, 15));
    RtOwnedSlot* slot = owned_token_acquire(token, NULL);
    if (!slot) {
        owned_adapter_release_ref(adapter_index);
        return SIMPLE_RT_NONNULL("rt_process_owned_v3_observation_value", owned_adapter_values(values, 15));
    }
    pthread_mutex_lock(slot->state_lock);
    values[1] = slot->pid;
    int64_t ended = slot->finished_ms;
    if (ended < 0) ended = owned_now_ms();
    if (ended >= slot->started_ms && slot->started_ms >= 0)
        values[2] = ended - slot->started_ms;
    if (slot->state == 2) {
        if (!slot->output_incomplete)
            values[4] |= RT_PROCESS_EVIDENCE_OUTPUT_EOF;
        if (slot->child_usage_available) {
            values[4] |= RT_PROCESS_EVIDENCE_DIRECT_CHILD_RUSAGE;
            values[5] = owned_timeval_ms(slot->child_usage.ru_utime);
            values[6] = owned_timeval_ms(slot->child_usage.ru_stime);
            values[7] = owned_direct_child_rss_bytes(&slot->child_usage);
        }
        if (slot->reaped && WIFSIGNALED(slot->status))
            values[12] = WTERMSIG(slot->status);
        values[14] = 0;
    } else {
        values[14] = EAGAIN;
    }
    values[13] = slot->eintr_retries > INT64_MAX
        ? INT64_MAX : (int64_t)slot->eintr_retries;
    pthread_mutex_unlock(slot->state_lock);
    owned_token_release(slot);
    owned_adapter_release_ref(adapter_index);
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_observation_value", owned_adapter_values(values, 15));
}

/* Validate and copy the byte-array input.  Returns 0 on failure; *error is
 * overwritten only for ENOMEM (callers preset it to EINVAL). */
static int owned_adapter_copy_input(SplArray* input, int64_t max_output_bytes,
                                    int64_t* input_len, uint8_t** input_copy, int64_t* error) {
    *input_len = input ? rt_array_len(input) : -1;
    if (*input_len < 0 || (uint64_t)*input_len > RT_OWNED_PROCESS_MAX_INPUT_BYTES ||
        max_output_bytes < 0 || (uint64_t)max_output_bytes > RT_OWNED_ABI_MAX_OUTPUT_BYTES ||
        rt_array_bytes_validate((int64_t)(uintptr_t)input) != *input_len) return 0;
    if (*input_len) {
        *input_copy = (uint8_t*)RT_OWNED_HOST_MALLOC((size_t)*input_len);
        if (!*input_copy) { *error = ENOMEM; return 0; }
        if (rt_array_bytes_copy_checked((int64_t)(uintptr_t)input, *input_copy, *input_len) != *input_len) return 0;
    }
    return 1;
}

/* Start publishes no authority until the adapter token map is installed.  A
 * mutex-provider failure at that exact point must still consume the private
 * core lease rather than orphaning a child or its captured output. */
static void owned_adapter_discard_unpublished(RtOwnedProcessTokenV2 token) {
    RtOwnedProcessCancelReceipt cancel;
    (void)rt_process_owned_cancel_v2(token, &cancel);
    char out[8192], err[8192];
    RtOwnedProcessPollReceiptV2 poll;
    for (int i = 0; i < 4096; i++) {
        (void)rt_process_owned_poll_v2(token, 0, out, sizeof(out), err, sizeof(err), &poll);
        if (poll.terminal && poll.stdout_bytes_delivered == 0 && poll.stderr_bytes_delivered == 0) break;
    }
    RtOwnedProcessResultV2 result;
    (void)rt_process_owned_collect_v2(token, &result);
}

SplArray* rt_process_owned_v3_start_value(const char* command_data, uint64_t command_len,
                                          SplArray* args, SplArray* input,
                                          int64_t timeout_ms, int64_t term_grace_ms,
                                          int64_t max_output_bytes) {
    int64_t values[4] = {0, RT_OWNED_PROCESS_OPAQUE_V3_VERSION, 0, EINVAL};
    SplArray* projected = rt_array_new(4);
    if (!projected) return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_value", NULL);
    int64_t argc = -1, input_len = -1; int copy_error = EINVAL;
    char** argv = owned_adapter_copy_argv(command_data, command_len, args, &argc, &copy_error);
    uint8_t* input_copy = NULL;
    uint32_t adapter_index = 0; uint64_t handle = 0;
    RtOwnedProcessTokenV2 token = {0, 0}; RtOwnedProcessStartReceiptV2 receipt;
    if (!argv) {
        values[3] = copy_error;
        (void)owned_adapter_fill_reserved_values(projected, values, 4);
        return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_value", projected);
    }
    if (!owned_adapter_copy_input(input, max_output_bytes, &input_len, &input_copy, &values[3])) goto done;
    if (!owned_adapter_reserve(&adapter_index, &handle)) { values[3] = errno ? errno : EAGAIN; goto done; }
    if (!rt_process_owned_start_v3(argv[0], (const char* const*)argv, input_copy,
                                   (uint64_t)input_len, timeout_ms, term_grace_ms,
                                   (uint64_t)max_output_bytes, &token, &receipt)) {
        values[3] = receipt.runtime_error ? receipt.runtime_error : EIO;
        owned_adapter_drop(adapter_index); goto done;
    }
    if (!owned_adapter_publish(adapter_index, token)) {
        owned_adapter_discard_unpublished(token);
        owned_adapter_drop(adapter_index); values[3] = ESTALE; goto done;
    }
    values[0] = (int64_t)handle; values[2] = 1; values[3] = 0;
done:
    RT_OWNED_HOST_FREE(input_copy);
    owned_adapter_free_argv(argv, argc);
    if (!owned_adapter_fill_reserved_values(projected, values, 4)) {
        /* The fixed-size projection was fully allocated before any authority
         * existed, so replacement cannot require allocation. */
        rt_array_free(projected);
        return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_value", NULL);
    }
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_value", projected);
}

SplArray* rt_process_owned_v3_start_pinned_value(int64_t executable_handle,
                                                  SplArray* args, SplArray* input,
                                                  int64_t timeout_ms,
                                                  int64_t term_grace_ms,
                                                  int64_t max_output_bytes) {
    static const char argv0[] = "simple-pinned-executable";
    int64_t values[4] = {0, RT_OWNED_PROCESS_OPAQUE_V3_VERSION, 0, EINVAL};
    SplArray* projected = rt_array_new(4);
    int64_t argc = -1, input_len = -1; int copy_error = EINVAL;
    uint8_t* input_copy = NULL; char** argv = NULL;
    uint32_t adapter_index = 0; uint64_t handle = 0;
    RtOwnedProcessTokenV2 token = {0, 0}; RtOwnedProcessStartReceiptV2 receipt;
    if (!projected) return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_pinned_value", NULL);
    argv = owned_adapter_copy_argv(argv0, sizeof(argv0) - 1, args, &argc, &copy_error);
    if (!argv) { values[3] = copy_error; goto done; }
    if (!owned_adapter_copy_input(input, max_output_bytes, &input_len, &input_copy, &values[3])) goto done;
    if (!owned_adapter_reserve(&adapter_index, &handle)) { values[3] = errno ? errno : EAGAIN; goto done; }
    if (!rt_process_owned_start_pinned_v3(executable_handle, (const char* const*)argv,
                                          input_copy, (uint64_t)input_len, timeout_ms,
                                          term_grace_ms, (uint64_t)max_output_bytes, &token, &receipt)) {
        values[3] = receipt.runtime_error ? receipt.runtime_error : EIO;
        owned_adapter_drop(adapter_index); goto done;
    }
    if (!owned_adapter_publish(adapter_index, token)) {
        owned_adapter_discard_unpublished(token); owned_adapter_drop(adapter_index);
        values[3] = ESTALE; goto done;
    }
    values[0] = (int64_t)handle; values[2] = 1; values[3] = 0;
done:
    RT_OWNED_HOST_FREE(input_copy); owned_adapter_free_argv(argv, argc);
    if (!owned_adapter_fill_reserved_values(projected, values, 4)) { rt_array_free(projected); return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_pinned_value", NULL); }
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_pinned_value", projected);
}

SplArray* rt_process_owned_v3_poll_value(int64_t handle, int64_t wait_ms,
                                         int64_t stdout_capacity, int64_t stderr_capacity) {
    RtOwnedProcessTokenV2 token; uint32_t index;
    if (wait_ms < 0 || wait_ms > 1000) return SIMPLE_RT_NONNULL("rt_process_owned_v3_poll_value", owned_adapter_poll_error(EINVAL));
    if (!owned_adapter_acquire(handle, &token, &index)) return SIMPLE_RT_NONNULL("rt_process_owned_v3_poll_value", owned_adapter_poll_error(ESTALE));
    if (stdout_capacity < 0 || stderr_capacity < 0 || stdout_capacity > RT_OWNED_ADAPTER_MAX_POLL_BYTES ||
        stderr_capacity > RT_OWNED_ADAPTER_MAX_POLL_BYTES) {
        owned_adapter_release_ref(index); return SIMPLE_RT_NONNULL("rt_process_owned_v3_poll_value", owned_adapter_poll_error(EINVAL));
    }
    char* out = NULL; char* err = NULL;
    if (stdout_capacity) { out = (char*)RT_OWNED_HOST_MALLOC((size_t)stdout_capacity + 1); if (!out) goto oom; }
    if (stderr_capacity) { err = (char*)RT_OWNED_HOST_MALLOC((size_t)stderr_capacity + 1); if (!err) goto oom; }
    SplArray* out_value = rt_array_new(stdout_capacity);
    SplArray* err_value = rt_array_new(stderr_capacity);
    SplArray* field_value = rt_array_new(17);
    SplArray* tuple = rt_array_new(3);
    if (!out_value || !err_value || !field_value || !tuple ||
        !rt_array_push(tuple, (int64_t)(uintptr_t)out_value) ||
        !rt_array_push(tuple, (int64_t)(uintptr_t)err_value) ||
        !rt_array_push(tuple, (int64_t)(uintptr_t)field_value)) {
        rt_array_free(tuple); rt_array_free(out_value); rt_array_free(err_value);
        rt_array_free(field_value); goto oom;
    }
    RtOwnedProcessPollReceiptV2 receipt;
    memset(&receipt, 0, sizeof(receipt));
    receipt.version = RT_OWNED_PROCESS_ASYNC_VERSION;
    if (!rt_process_owned_poll_v2(token, wait_ms, out,
            (uint64_t)stdout_capacity + (stdout_capacity ? 1 : 0), err,
            (uint64_t)stderr_capacity + (stderr_capacity ? 1 : 0), &receipt) &&
        receipt.runtime_error == 0)
        receipt.runtime_error = EIO;
    uint64_t out_count = receipt.stdout_bytes_delivered;
    uint64_t err_count = receipt.stderr_bytes_delivered;
    int64_t fields[] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, receipt.live, receipt.terminal,
        receipt.cancel_requested, receipt.timed_out, receipt.term_sent, receipt.kill_sent, receipt.reaped,
        receipt.stdout_truncated, receipt.stderr_truncated, (int64_t)receipt.stdout_bytes_seen,
        (int64_t)receipt.stderr_bytes_seen, (int64_t)receipt.stdout_bytes_kept,
        (int64_t)receipt.stderr_bytes_kept, (int64_t)receipt.stdout_bytes_delivered,
        (int64_t)receipt.stderr_bytes_delivered, receipt.runtime_error };
    int projection_ok = 1;
    for (uint64_t i = 0; i < out_count; i++)
        projection_ok = projection_ok && rt_array_push(out_value,
            rt_value_int((unsigned char)out[i]));
    for (uint64_t i = 0; i < err_count; i++)
        projection_ok = projection_ok && rt_array_push(err_value,
            rt_value_int((unsigned char)err[i]));
    for (int i = 0; i < 17; i++)
        projection_ok = projection_ok && rt_array_push(field_value, rt_value_int(fields[i]));
    if (projection_ok) {
        RT_OWNED_HOST_FREE(out); RT_OWNED_HOST_FREE(err); owned_adapter_release_ref(index); return SIMPLE_RT_NONNULL("rt_process_owned_v3_poll_value", tuple);
    }
    rt_array_free(tuple); rt_array_free(out_value); rt_array_free(err_value); rt_array_free(field_value);
    RT_OWNED_HOST_FREE(out); RT_OWNED_HOST_FREE(err); owned_adapter_release_ref(index); return SIMPLE_RT_NONNULL("rt_process_owned_v3_poll_value", NULL);
oom:
    RT_OWNED_HOST_FREE(out); RT_OWNED_HOST_FREE(err); owned_adapter_release_ref(index);
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_poll_value", owned_adapter_poll_error(ENOMEM));
}

SplArray* rt_process_owned_v3_input_value(int64_t handle) {
    RtOwnedProcessInputReceiptV3 receipt; RtOwnedProcessTokenV2 token; uint32_t index;
    if (!owned_adapter_acquire(handle, &token, &index)) {
        int64_t values[39] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, 0, 0, 0, 0, 0, ESTALE };
        return owned_adapter_values(values, 39);
    }
    (void)rt_process_owned_input_receipt_v3(token, &receipt); owned_adapter_release_ref(index);
    int64_t values[39] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, (int64_t)receipt.input_bytes_accepted,
        (int64_t)receipt.input_bytes_written, receipt.stdin_closed, receipt.terminal, receipt.reaped,
        receipt.runtime_error };
    for (int i = 0; i < 32; i++) values[7 + i] = receipt.input_sha256[i];
    return owned_adapter_values(values, 39);
}

SplArray* rt_process_owned_v3_cancel_value(int64_t handle) {
    RtOwnedProcessCancelReceipt receipt; RtOwnedProcessTokenV2 token; uint32_t index;
    if (!owned_adapter_acquire(handle, &token, &index)) {
        const int64_t values[] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, 0, 0, ESTALE };
        return owned_adapter_values(values, 4);
    }
    (void)rt_process_owned_cancel_v2(token, &receipt); owned_adapter_release_ref(index);
    const int64_t values[] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, receipt.accepted,
        receipt.term_sent, receipt.runtime_error };
    return owned_adapter_values(values, 4);
}

SplArray* rt_process_owned_v3_result_value(int64_t handle) {
    RtOwnedProcessResultV2 result; RtOwnedProcessTokenV2 token; uint32_t index;
    if (!owned_adapter_acquire(handle, &token, &index)) {
        memset(&result, 0, sizeof(result)); result.exit_code = -1; result.runtime_error = ESTALE;
        return owned_adapter_result_values(&result);
    }
    (void)rt_process_owned_result_v2(token, &result); owned_adapter_release_ref(index);
    return owned_adapter_result_values(&result);
}

SplArray* rt_process_owned_v3_collect_value(int64_t handle) {
    RtOwnedProcessResultV2 result; RtOwnedProcessTokenV2 token; uint32_t index;
    if (!owned_adapter_begin_consume(handle, &token, &index)) {
        memset(&result, 0, sizeof(result)); result.exit_code = -1; result.runtime_error = ESTALE;
        return owned_adapter_result_values(&result);
    }
    int consumed = rt_process_owned_collect_v2(token, &result) ? 1 : 0;
    /* A terminal provider error still consumes the core lease: its copied
     * result carries the error but a retry must never resurrect authority. */
    if (!consumed && result.reaped && result.runtime_error != EAGAIN && result.runtime_error != EBUSY)
        consumed = 1;
    owned_adapter_end_consume(index, consumed);
    return owned_adapter_result_values(&result);
}

bool rt_process_owned_v3_release_value(int64_t handle) {
    RtOwnedProcessTokenV2 token; uint32_t index; RtOwnedProcessResultV2 result;
    if (!owned_adapter_begin_consume(handle, &token, &index)) return 0;
    int consumed = rt_process_owned_collect_v2(token, &result) ? 1 : 0;
    if (!consumed && result.reaped && result.runtime_error != EAGAIN && result.runtime_error != EBUSY)
        consumed = 1;
    owned_adapter_end_consume(index, consumed);
    return consumed;
}

#endif /* !RT_OWNED_DARWIN_V4 */

/* ===== Process observation V4 Linux host =====
 *
 * The Simple common module owns the semantic 64-word schema and request
 * codec.  These constants are the C ABI spelling of that frozen wire.  V4 is
 * intentionally independent from the V1 adapter: only a sealed executable,
 * sealed cwd, exact environment, and PTRACE_EVENT_EXEC-confirmed child can
 * create a ticket. */
#define POV4_VERSION_VALUE 4
#define POV4_WORDS 64
#define POV4_REQUEST_CODEC_VERSION 1
#define POV4_TICKET_WORDS 5
#define POV4_DIGEST_BYTES 32
#define POV4_MAX_REQUEST_BYTES (16U * 1024U * 1024U)
#define POV4_MAX_TEXT_BYTES (1024U * 1024U)
#define POV4_MAX_ARGS 4096
#define POV4_MAX_ENV 4096
#define POV4_MAX_POLL_BYTES (64U * 1024U)
#define POV4_MAX_WAIT_NS 250000000LL
#define POV4_EFFECTIVE_CLOCK_NS 1000000LL
#define POV4_SLOTS 16
#define POV4_CWD_PINS 16

enum Pov4Word {
    POV4_VERSION = 0, POV4_PACKET_KIND = 1, POV4_WORD_COUNT = 2,
    POV4_STATUS = 3, POV4_REQUEST_ID_HIGH = 4, POV4_REQUEST_ID_LOW = 5,
    POV4_TICKET_HIGH = 6, POV4_TICKET_LOW = 7, POV4_PHASE = 8,
    POV4_VALIDITY = 9, POV4_FAILURE_PHASE = 10, POV4_FAILURE_REASON = 11,
    POV4_ERRNO = 12, POV4_EXEC_STATE = 13, POV4_EXEC_ERRNO = 14,
    POV4_PID = 15, POV4_RAW_WAIT = 16, POV4_EXIT_CODE = 17,
    POV4_SIGNAL = 18, POV4_REQUEST_STARTED_NS = 19, POV4_PREPARED_NS = 20,
    POV4_PROCESS_STARTED_NS = 21, POV4_EXEC_CONFIRMED_NS = 22,
    POV4_LEADER_WAITED_NS = 23, POV4_TREE_EMPTY_NS = 24,
    POV4_EXECUTION_DEADLINE_NS = 25, POV4_KILL_DEADLINE_NS = 26,
    POV4_CLEANUP_DEADLINE_NS = 27, POV4_TERM_ATTEMPTED = 28,
    POV4_TERM_SENT = 29, POV4_KILL_ATTEMPTED = 30, POV4_KILL_SENT = 31,
    POV4_CLOCK_ID = 32, POV4_CLOCK_NOMINAL_RES_NS = 33,
    POV4_CLOCK_EFFECTIVE_RES_NS = 34, POV4_CLOCK_CPU_RES_NS = 35,
    POV4_USER_CPU_NS = 36, POV4_SYSTEM_CPU_NS = 37, POV4_TOTAL_CPU_NS = 38,
    POV4_CHILD_DIRECT_RSS_BYTES = 39, POV4_TREE_METRIC_KIND = 40,
    POV4_TREE_PEAK_BYTES = 41, POV4_ENFORCEMENT_KIND = 42,
    POV4_MEMORY_LIMIT_BYTES = 43, POV4_LIMIT_EVENT_BITS = 44,
    POV4_TREE_ACCOUNTING_AVAILABLE = 45, POV4_TREE_CONTROL_AVAILABLE = 46,
    POV4_LEADER_REAPED = 47, POV4_TREE_EMPTY = 48, POV4_STDOUT_STATE = 49,
    POV4_STDOUT_ERRNO = 50, POV4_STDOUT_SEEN = 51,
    POV4_STDOUT_RETAINED = 52, POV4_STDOUT_DELIVERED = 53,
    POV4_STDERR_STATE = 54, POV4_STDERR_ERRNO = 55, POV4_STDERR_SEEN = 56,
    POV4_STDERR_RETAINED = 57, POV4_STDERR_DELIVERED = 58,
    POV4_EINTR_RETRIES = 59, POV4_STDOUT_PAYLOAD_LENGTH = 60,
    POV4_STDERR_PAYLOAD_LENGTH = 61, POV4_BINDING_LENGTH = 62,
    POV4_RESERVED = 63
};

enum {
    POV4_KIND_POLL = 1, POV4_KIND_FROZEN = 2, POV4_KIND_ACK = 3,
    POV4_KIND_CLEANUP_FROZEN = 4, POV4_KIND_CLEANUP_ACK = 5,
    POV4_STATUS_RUNNING = 1, POV4_STATUS_TERMINAL = 2,
    POV4_STATUS_REJECTED = 3, POV4_STATUS_CLEANUP_PENDING = 4,
    POV4_STATUS_PROVIDER_FAILED = 5,
    POV4_PHASE_PREPARED = 1, POV4_PHASE_RUNNING = 2,
    POV4_PHASE_TERM = 3, POV4_PHASE_KILL = 4,
    POV4_PHASE_CLEANUP = 5, POV4_PHASE_TERMINAL = 6,
    POV4_PHASE_FROZEN = 7, POV4_PHASE_ACK = 8, POV4_PHASE_REJECTED = 9,
    POV4_FAIL_ADMISSION = 1, POV4_FAIL_EXECUTION = 2, POV4_FAIL_WAIT = 3,
    POV4_FAIL_STREAM = 4, POV4_FAIL_CLEANUP = 5,
    POV4_FAIL_COLLECTION = 6, POV4_FAIL_ACK = 7,
    POV4_REASON_INVALID_REQUEST = 1, POV4_REASON_INVALID_SCHEMA = 2,
    POV4_REASON_CLOCK = 3, POV4_REASON_EXEC = 4, POV4_REASON_WAIT = 5,
    POV4_REASON_STREAM = 6, POV4_REASON_EXEC_DEADLINE = 7,
    POV4_REASON_CLEANUP_DEADLINE = 8, POV4_REASON_MEMORY = 9,
    POV4_REASON_PROVIDER = 10, POV4_REASON_BINDING = 11,
    POV4_EXEC_PREPARED = 1, POV4_EXEC_PENDING = 2,
    POV4_EXEC_CONFIRMED = 3, POV4_EXEC_FAILED = 4,
    POV4_STREAM_OPEN = 1, POV4_STREAM_EOF = 2,
    POV4_STREAM_ERROR = 3, POV4_STREAM_DEADLINE = 4,
    POV4_TREE_CHILD_DIRECT = 1, POV4_ENFORCEMENT_NONE = 1,
    POV4_ENFORCEMENT_CGROUP = 2, POV4_ENFORCEMENT_RLIMIT_AS = 3,
    POV4_DESCENDANT_LEADER = 1, POV4_DESCENDANT_PROCESS_GROUP = 2,
    POV4_CLOCK_MONOTONIC = 1,
    POV4_VALID_REQUEST = 1, POV4_VALID_EXEC = 2, POV4_VALID_CLOCK = 4,
    POV4_VALID_DIRECT_RSS = 8, POV4_VALID_TREE_CONTROL = 64,
    POV4_VALID_FROZEN = 128
};

enum {
    POV4_CAP_PINNED_EXEC = 1 << 0, POV4_CAP_PINNED_CWD = 1 << 1,
    POV4_CAP_PTRACE_EXEC = 1 << 2, POV4_CAP_EXACT_ENV = 1 << 3,
    POV4_CAP_ABSOLUTE_DEADLINE = 1 << 4, POV4_CAP_WAIT4 = 1 << 5,
    POV4_CAP_RLIMIT_AS = 1 << 6, POV4_CAP_TWO_PHASE_COLLECT = 1 << 7,
    POV4_CAP_LEADER_ONLY = 1 << 8,
    /* Darwin-only, weaker than PINNED_EXEC: a private snapshot (0700 dir,
     * 0500 file, caller-owned) launched by pathname. Same-UID processes are
     * trusted not to rewrite it; there is no kernel seal. */
    POV4_CAP_DARWIN_SNAPSHOT_EXEC = 1 << 9,
    /* Darwin-only exec proof: posix_spawn returned success for a
     * START_SUSPENDED child, and before it ran an instruction its main image
     * vnode (PROC_PIDREGIONPATHINFO) matched the snapshot dev/ino and the
     * snapshot bytes still matched the bound digest. Not PTRACE_EXEC.
     * Owner-accepted Darwin exec proof (2026-10-31): kqueue NOTE_EXEC cannot
     * observe a posix_spawn exec, whose pid exists only afterwards. */
    POV4_CAP_DARWIN_SPAWN_EXEC_PROOF = 1 << 10,
    /* ProcessGroup descendant policy: the unreaped leader pins its group; the
     * leader is reaped only after a zero-live (non-zombie) group sample.
     * Members that leave the group (setsid/setpgid) are not contained. */
    POV4_CAP_PROCESS_GROUP_RETIRE = 1 << 11
};
#define POV4_CAPABILITIES (POV4_CAP_PINNED_EXEC | POV4_CAP_PINNED_CWD | \
    POV4_CAP_PTRACE_EXEC | POV4_CAP_EXACT_ENV | POV4_CAP_ABSOLUTE_DEADLINE | \
    POV4_CAP_WAIT4 | POV4_CAP_RLIMIT_AS | POV4_CAP_TWO_PHASE_COLLECT | \
    POV4_CAP_LEADER_ONLY)
/* Darwin clears PINNED_EXEC, PTRACE_EXEC and RLIMIT_AS (no memory cap). */
#define POV4_DARWIN_CAPABILITIES (POV4_CAP_PINNED_CWD | POV4_CAP_EXACT_ENV | \
    POV4_CAP_ABSOLUTE_DEADLINE | POV4_CAP_WAIT4 | POV4_CAP_TWO_PHASE_COLLECT | \
    POV4_CAP_LEADER_ONLY | POV4_CAP_DARWIN_SNAPSHOT_EXEC | \
    POV4_CAP_DARWIN_SPAWN_EXEC_PROOF | POV4_CAP_PROCESS_GROUP_RETIRE)

typedef struct Pov4Request {
    uint64_t capability_bits;
    int64_t wall_budget_ns, term_grace_ns, cleanup_budget_ns;
    uint64_t stdout_limit, stderr_limit, memory_limit;
    int enforcement_kind, descendant_policy;
    int64_t max_clock_resolution_ns;
    uint64_t executable_pin_claim, cwd_pin_claim;
    uint8_t executable_digest[32], cwd_digest[32], request_digest[32];
    char* canonical_cwd;
    char* canonical_pinned_directory;
    char** argv;
    char** environment;
    int64_t argc, environment_count;
    uint8_t* atomic_input;
    uint64_t atomic_input_len;
    uint8_t atomic_input_digest[32];
    int atomic_input_bound;
    int64_t submission_expires_unix_ms;
    int submission_admission_error;
    int deferred_launch; /* native V6 selection only; never request wire data */
} Pov4Request;

typedef struct Pov4Cursor {
    const uint8_t* bytes;
    uint64_t length;
    uint64_t offset;
} Pov4Cursor;

#include "runtime_process_owned_cwd_private.h"

static int pov4_read_u64(Pov4Cursor* cursor, uint64_t* value) {
    if (!cursor || !value || cursor->offset > cursor->length ||
        cursor->length - cursor->offset < 8) return 0;
    const uint8_t* at = cursor->bytes + cursor->offset;
    if (at[7] & 0x80) return 0;
    uint64_t result = 0;
    for (unsigned i = 0; i < 8; i++) result |= (uint64_t)at[i] << (8 * i);
    cursor->offset += 8;
    *value = result;
    return 1;
}

static int pov4_utf8_valid(const uint8_t* bytes, uint64_t length) {
    uint64_t i = 0;
    while (i < length) {
        uint8_t a = bytes[i++];
        if (a == 0) return 0;
        if (a < 0x80) continue;
        unsigned more = 0; uint32_t code = 0, minimum = 0;
        if ((a & 0xe0) == 0xc0) { more = 1; code = a & 0x1f; minimum = 0x80; }
        else if ((a & 0xf0) == 0xe0) { more = 2; code = a & 0x0f; minimum = 0x800; }
        else if ((a & 0xf8) == 0xf0) { more = 3; code = a & 0x07; minimum = 0x10000; }
        else return 0;
        if (i + more > length) return 0;
        for (unsigned j = 0; j < more; j++) {
            uint8_t b = bytes[i++];
            if ((b & 0xc0) != 0x80) return 0;
            code = (code << 6) | (b & 0x3f);
        }
        if (code < minimum || code > 0x10ffff ||
            (code >= 0xd800 && code <= 0xdfff)) return 0;
    }
    return 1;
}

static int pov4_read_text(Pov4Cursor* cursor, char** value, uint64_t* length_out) {
    uint64_t length = 0;
    if (!pov4_read_u64(cursor, &length) || length > POV4_MAX_TEXT_BYTES ||
        cursor->offset > cursor->length || length > cursor->length - cursor->offset ||
        length > SIZE_MAX - 1 || !pov4_utf8_valid(cursor->bytes + cursor->offset, length))
        return 0;
    char* copy = (char*)RT_OWNED_HOST_MALLOC((size_t)length + 1);
    if (!copy) { errno = ENOMEM; return 0; }
    memcpy(copy, cursor->bytes + cursor->offset, (size_t)length);
    copy[length] = '\0'; cursor->offset += length;
    *value = copy;
    if (length_out) *length_out = length;
    return 1;
}

static void pov4_request_free(Pov4Request* request) {
    if (!request) return;
    if (request->argv) {
        for (int64_t i = 0; i < request->argc; i++) RT_OWNED_HOST_FREE(request->argv[i]);
        RT_OWNED_HOST_FREE(request->argv);
    }
    if (request->environment) {
        for (int64_t i = 0; i < request->environment_count; i++)
            RT_OWNED_HOST_FREE(request->environment[i]);
        RT_OWNED_HOST_FREE(request->environment);
    }
    RT_OWNED_HOST_FREE(request->canonical_cwd);
    RT_OWNED_HOST_FREE(request->canonical_pinned_directory);
    RT_OWNED_HOST_FREE(request->atomic_input);
    memset(request, 0, sizeof(*request));
}

static int pov4_parse_request_bytes(const uint8_t* bytes, uint64_t length,
                                    Pov4Request* request) {
    static const uint8_t magic[8] = {'P','O','V','4','R','E','Q',0};
    memset(request, 0, sizeof(*request));
    if (!bytes || length < sizeof(magic) || length > POV4_MAX_REQUEST_BYTES ||
        memcmp(bytes, magic, sizeof(magic)) != 0) { errno = EPROTO; return 0; }
    owned_sha256(bytes, (size_t)length, request->request_digest);
    Pov4Cursor cursor = {bytes, length, sizeof(magic)};
    char* prior_key = NULL;
    uint64_t version = 0, wall = 0, grace = 0, cleanup = 0;
    uint64_t stdout_limit = 0, stderr_limit = 0, memory_limit = 0;
    uint64_t enforcement = 0, descendant = 0, resolution = 0;
    if (!pov4_read_u64(&cursor, &version) || version != POV4_REQUEST_CODEC_VERSION ||
        !pov4_read_u64(&cursor, &request->capability_bits) ||
        !pov4_read_u64(&cursor, &wall) || !pov4_read_u64(&cursor, &grace) ||
        !pov4_read_u64(&cursor, &cleanup) ||
        !pov4_read_u64(&cursor, &stdout_limit) ||
        !pov4_read_u64(&cursor, &stderr_limit) ||
        !pov4_read_u64(&cursor, &memory_limit) ||
        !pov4_read_u64(&cursor, &enforcement) ||
        !pov4_read_u64(&cursor, &descendant) ||
        !pov4_read_u64(&cursor, &resolution) ||
        !pov4_read_u64(&cursor, &request->executable_pin_claim) ||
        cursor.offset > cursor.length || cursor.length - cursor.offset < 32) {
        errno = EPROTO; goto fail;
    }
    memcpy(request->executable_digest, cursor.bytes + cursor.offset, 32);
    cursor.offset += 32;
    if (!pov4_read_text(&cursor, &request->canonical_cwd, NULL) ||
        !pov4_read_text(&cursor, &request->canonical_pinned_directory, NULL) ||
        !pov4_read_u64(&cursor, &request->cwd_pin_claim) ||
        cursor.offset > cursor.length || cursor.length - cursor.offset < 32) {
        if (errno != ENOMEM) errno = EPROTO;
        goto fail;
    }
    memcpy(request->cwd_digest, cursor.bytes + cursor.offset, 32);
    cursor.offset += 32;
    uint64_t argc = 0;
    if (!pov4_read_u64(&cursor, &argc) || argc == 0 || argc > POV4_MAX_ARGS ||
        argc > SIZE_MAX / sizeof(char*) - 1) { errno = EPROTO; goto fail; }
    request->argv = (char**)RT_OWNED_HOST_CALLOC((size_t)argc + 1, sizeof(char*));
    if (!request->argv) { errno = ENOMEM; goto fail; }
    request->argc = (int64_t)argc;
    for (uint64_t i = 0; i < argc; i++) {
        if (!pov4_read_text(&cursor, &request->argv[i], NULL)) {
            if (errno != ENOMEM) errno = EPROTO;
            goto fail;
        }
    }
    uint64_t environment_count = 0;
    if (!pov4_read_u64(&cursor, &environment_count) ||
        environment_count > POV4_MAX_ENV ||
        environment_count > SIZE_MAX / sizeof(char*) - 1) {
        errno = EPROTO; goto fail;
    }
    request->environment = (char**)RT_OWNED_HOST_CALLOC(
        (size_t)environment_count + 1, sizeof(char*));
    if (!request->environment) { errno = ENOMEM; goto fail; }
    request->environment_count = (int64_t)environment_count;
    for (uint64_t i = 0; i < environment_count; i++) {
        char* key = NULL; char* value = NULL;
        uint64_t key_length = 0, value_length = 0;
        if (!pov4_read_text(&cursor, &key, &key_length) ||
            !pov4_read_text(&cursor, &value, &value_length)) {
            RT_OWNED_HOST_FREE(key); RT_OWNED_HOST_FREE(value);
            if (errno != ENOMEM) errno = EPROTO;
            goto fail;
        }
        if (key_length == 0 || strchr(key, '=') ||
            (prior_key && strcmp(prior_key, key) >= 0) ||
            key_length > SIZE_MAX - value_length - 2) {
            RT_OWNED_HOST_FREE(key); RT_OWNED_HOST_FREE(value);
            errno = EPROTO; goto fail;
        }
        char* joined = (char*)RT_OWNED_HOST_MALLOC(
            (size_t)(key_length + value_length + 2));
        if (!joined) {
            RT_OWNED_HOST_FREE(key); RT_OWNED_HOST_FREE(value);
            errno = ENOMEM; goto fail;
        }
        memcpy(joined, key, (size_t)key_length); joined[key_length] = '=';
        memcpy(joined + key_length + 1, value, (size_t)value_length);
        joined[key_length + value_length + 1] = '\0';
        request->environment[i] = joined;
        RT_OWNED_HOST_FREE(prior_key); prior_key = key;
        RT_OWNED_HOST_FREE(value);
    }
    RT_OWNED_HOST_FREE(prior_key); prior_key = NULL;
    if (cursor.offset != cursor.length) { errno = EPROTO; goto fail; }
    if (request->capability_bits == 0 ||
        wall > 3600000000000ULL || grace > 30000000000ULL ||
        cleanup > 30000000000ULL || stdout_limit > RT_OWNED_ABI_MAX_OUTPUT_BYTES ||
        stderr_limit > RT_OWNED_ABI_MAX_OUTPUT_BYTES ||
        stdout_limit > RT_OWNED_ABI_MAX_OUTPUT_BYTES - stderr_limit ||
        resolution == 0 || resolution > INT64_MAX ||
        request->executable_pin_claim == 0 || request->cwd_pin_claim == 0 ||
        !pov4_canonical_directory(request->canonical_cwd) ||
        !pov4_canonical_directory(request->canonical_pinned_directory) ||
        strcmp(request->canonical_cwd, request->canonical_pinned_directory) != 0 ||
        request->argv[0][0] == '\0' || descendant < 1 || descendant > 3 ||
        enforcement < POV4_ENFORCEMENT_NONE || enforcement > 5 ||
        (enforcement == POV4_ENFORCEMENT_NONE && memory_limit != 0) ||
        (enforcement == POV4_ENFORCEMENT_RLIMIT_AS && memory_limit == 0)) {
        errno = EINVAL; goto fail;
    }
    if (wall > INT64_MAX - grace || wall + grace > INT64_MAX - cleanup) {
        errno = EOVERFLOW; goto fail;
    }
    request->wall_budget_ns = (int64_t)wall;
    request->term_grace_ns = (int64_t)grace;
    request->cleanup_budget_ns = (int64_t)cleanup;
    request->stdout_limit = stdout_limit;
    request->stderr_limit = stderr_limit;
    request->memory_limit = memory_limit;
    request->enforcement_kind = (int)enforcement;
    request->descendant_policy = (int)descendant;
    request->max_clock_resolution_ns = (int64_t)resolution;
    return 1;
fail:
    RT_OWNED_HOST_FREE(prior_key);
    pov4_request_free(request);
    return 0;
}

static int pov4_request_from_value(SplArray* binding, Pov4Request* request) {
    int64_t length = binding ? rt_array_bytes_validate((int64_t)(uintptr_t)binding) : -1;
    if (length < 0 || (uint64_t)length > POV4_MAX_REQUEST_BYTES) {
        errno = EPROTO; return 0;
    }
    uint8_t* bytes = NULL;
    if (length > 0) {
        bytes = (uint8_t*)RT_OWNED_HOST_MALLOC((size_t)length);
        if (!bytes) { errno = ENOMEM; return 0; }
        if (rt_array_bytes_copy_checked((int64_t)(uintptr_t)binding, bytes, length) != length) {
            RT_OWNED_HOST_FREE(bytes); errno = EPROTO; return 0;
        }
    }
    int ok = pov4_parse_request_bytes(bytes, (uint64_t)length, request);
    RT_OWNED_HOST_FREE(bytes);
    return ok;
}

enum Pov4StartOutcome {
    POV4_START_NO_CHILD = 0,
    POV4_START_CONFIRMED = 1,
    POV4_START_CLEANUP = 2,
    POV6_START_PENDING = 3 /* private result, never a V4 receipt status */
};

enum Pov4SignalOutcome {
    POV4_SIGNAL_ERROR = -1,
    POV4_SIGNAL_GONE = 0,
    POV4_SIGNAL_SENT = 1
};

/* Callers hold the slot lock and signal only an unreaped leader, which pins
 * both its PID and (ProcessGroup policy) its process-group id. */
static enum Pov4SignalOutcome pov4_signal_owned_child(
        pid_t pid, int pidfd, int sig, int group) {
    if (pid <= 0) { errno = ESTALE; return POV4_SIGNAL_ERROR; }
    if (group) {
        (void)pidfd;
        if (kill(-pid, sig) == 0) return POV4_SIGNAL_SENT;
        /* EPERM: no remaining member accepted the signal (Darwin reports it
         * for dying members). GONE only triggers the gated reconcile, which
         * still requires a zero-live group sample before any reap. */
        if (errno == ESRCH || errno == EPERM) return POV4_SIGNAL_GONE;
        return POV4_SIGNAL_ERROR;
    }
#ifdef RT_PROCESS_OBSERVATION_V4_TESTING
    if (pov4_test_signal_gone_count > 0) {
        pov4_test_signal_gone_count--;
        errno = ESRCH;
        return POV4_SIGNAL_GONE;
    }
#endif
#ifdef SYS_pidfd_send_signal
    if (pidfd >= 0 && owned_pidfd_valid(pidfd)) {
        if (syscall(SYS_pidfd_send_signal, pidfd, sig, NULL, 0) == 0)
            return POV4_SIGNAL_SENT;
        if (errno == ESRCH) return POV4_SIGNAL_GONE;
        return POV4_SIGNAL_ERROR;
    }
#else
    (void)pidfd;
#endif
    /* An unreaped direct child pins its PID. This fallback is used only before
     * any wait consumes that child, so it cannot target a reused PID. */
    if (kill(pid, sig) == 0) return POV4_SIGNAL_SENT;
    if (errno == ESRCH) return POV4_SIGNAL_GONE;
    return POV4_SIGNAL_ERROR;
}

/* ESRCH proves only that the signal target is absent.  It is not signal-sent
 * evidence.  Reconcile the exclusively-owned direct child with a bounded,
 * nonblocking wait before any later signal decision. */
static void pov4_reconcile_gone_child_locked(
        RtOwnedSlot* slot, pid_t pid, int64_t deadline_ns) {
    if (slot->group_retire) {
        /* Never consume the group-pinning leader before retirement. */
        siginfo_t info; memset(&info, 0, sizeof(info));
        int rc;
        do rc = waitid(P_PID, (id_t)pid, &info, WEXITED | WNOHANG | WNOWAIT);
        while (rc < 0 && errno == EINTR);
        if (rc != 0 || info.si_pid != pid || !owned_group_retire_ready(slot)) return;
    }
    for (int turn = 0; turn < 1000; turn++) {
        int status = 0;
        pid_t waited;
#ifdef RT_PROCESS_OBSERVATION_V4_TESTING
        if (pov4_test_reconcile_eintr_count > 0) {
            pov4_test_reconcile_eintr_count--;
            waited = -1;
            errno = EINTR;
        } else
#endif
            waited = waitpid(pid, &status, WNOHANG);
        if (waited == pid) {
            int64_t waited_ns = owned_now_ns();
            if (waited_ns < 0) slot->clock_failed = 1;
            slot->reaped = 1;
            slot->status = status;
            slot->leader_waited_ns = waited_ns;
            if (slot->group_retire) slot->tree_empty_ns = waited_ns;
            slot->finished_ms = waited_ns >= 0 ? waited_ns / 1000000 : -1;
            owned_arm_unlimited_cleanup(slot, waited_ns, 0);
            if (slot->execution_deadline_ns == 0) deadline_ns = slot->cleanup_deadline_ns;
            slot->drain_deadline_ms = deadline_ns >= 0
                ? (deadline_ns + 999999) / 1000000 : -1;
            return;
        }
        if (waited >= 0 || errno != EINTR) return;
        slot->eintr_retries = owned_add_sat(slot->eintr_retries, 1);
        int64_t now = owned_now_ns();
        if (now < 0 || now >= deadline_ns) return;
    }
}

#ifdef RT_OWNED_DARWIN_V4
/* A launched child keeps its snapshot pathname alive: AMFI/syspolicyd evaluate
 * the image asynchronously after exec, and an unlinked snapshot gets the child
 * SIGKILLed (exec reason SECURITY_POLICY). Closing a pin with live children
 * only retires its handle; the files go when the last child is collected. */
static int pov4_darwin_hash_fd(int fd, uint8_t digest[32]) {
    CC_SHA256_CTX context; uint8_t buffer[16384]; off_t offset = 0;
    CC_SHA256_Init(&context);
    for (;;) {
        ssize_t count = pread(fd, buffer, sizeof(buffer), offset);
        if (count < 0 && errno == EINTR) continue;
        if (count < 0) return 0;
        if (count == 0) break;
        CC_SHA256_Update(&context, buffer, (CC_LONG)count);
        offset += count;
    }
    CC_SHA256_Final(digest, &context);
    return 1;
}

/* The snapshot descriptor still names the pinned inode, and its bytes still
 * match the digest the request bound. Same-UID rewrite is a trusted-caller
 * precondition; this check narrows, but does not close, that window. */
static int pov4_darwin_snapshot_matches(int fd, const struct stat* pinned,
                                        const uint8_t digest[32]) {
    struct stat now; uint8_t actual[32];
    if (fstat(fd, &now) != 0 || !S_ISREG(now.st_mode) ||
        now.st_dev != pinned->st_dev || now.st_ino != pinned->st_ino ||
        now.st_size != pinned->st_size || !pov4_darwin_hash_fd(fd, actual))
        return 0;
    unsigned different = 0;
    for (int i = 0; i < 32; i++) different |= (unsigned)(actual[i] ^ digest[i]);
    return different == 0;
}

/* The lowest file-backed mapping of a START_SUSPENDED child is its main image
 * (dyld and the shared cache map above it). Compare its vnode identity. */
static int pov4_darwin_main_image_is(pid_t pid, dev_t device, ino_t inode) {
    uint64_t address = 0;
    for (int turn = 0; turn < 64; turn++) {
        struct proc_regionwithpathinfo region;
        memset(&region, 0, sizeof(region));
        int count = proc_pidinfo(pid, PROC_PIDREGIONPATHINFO, address,
                                 &region, (int)sizeof(region));
        if (count != (int)sizeof(region)) return 0;
        if (region.prp_vip.vip_path[0] != '\0')
            return (dev_t)region.prp_vip.vip_vi.vi_stat.vst_dev == device &&
                   (ino_t)region.prp_vip.vip_vi.vi_stat.vst_ino == inode;
        uint64_t next = region.prp_prinfo.pri_address + region.prp_prinfo.pri_size;
        if (next <= address) return 0;
        address = next;
    }
    return 0;
}

static int pov4_darwin_spawn_suspended(pid_t* pid, const char* image_path,
        int cwd_fd, int stdin_fd, int stdout_fd, int stderr_fd,
        char* const* argv, char* const* environment,
        int64_t submission_expires_unix_ms, int* admission_error) {
    posix_spawn_file_actions_t actions; posix_spawnattr_t attributes;
    int actions_ready = 0, attributes_ready = 0;
    int error = posix_spawn_file_actions_init(&actions);
    actions_ready = error == 0;
    if (!error) { error = posix_spawnattr_init(&attributes); attributes_ready = error == 0; }
    if (!error) error = stdin_fd >= 0
        ? posix_spawn_file_actions_adddup2(&actions, stdin_fd, STDIN_FILENO)
        : posix_spawn_file_actions_addopen(&actions, STDIN_FILENO, "/dev/null", O_RDONLY, 0);
    if (!error) error = posix_spawn_file_actions_adddup2(&actions, stdout_fd, STDOUT_FILENO);
    if (!error) error = posix_spawn_file_actions_adddup2(&actions, stderr_fd, STDERR_FILENO);
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
    if (!error) error = posix_spawn_file_actions_addfchdir_np(&actions, cwd_fd);
#pragma clang diagnostic pop
    if (!error) error = posix_spawnattr_setpgroup(&attributes, 0);
    sigset_t mask, defaults; sigemptyset(&mask); sigemptyset(&defaults);
    static const int reset[] = {SIGHUP, SIGINT, SIGQUIT, SIGPIPE, SIGALRM, SIGTERM,
        SIGCHLD, SIGUSR1, SIGUSR2, SIGTSTP, SIGTTIN, SIGTTOU};
    for (size_t i = 0; i < sizeof(reset) / sizeof(reset[0]); i++) sigaddset(&defaults, reset[i]);
    if (!error) error = posix_spawnattr_setsigmask(&attributes, &mask);
    if (!error) error = posix_spawnattr_setsigdefault(&attributes, &defaults);
    /* CLOEXEC_DEFAULT: only the three dup2/open targets reach the image. */
    if (!error) error = posix_spawnattr_setflags(&attributes, (short)(
        POSIX_SPAWN_SETPGROUP | POSIX_SPAWN_CLOEXEC_DEFAULT | POSIX_SPAWN_SETSIGMASK |
        POSIX_SPAWN_SETSIGDEF | POSIX_SPAWN_START_SUSPENDED));
    char** filtered_env = NULL;
    if (!error) {
        filtered_env = owned_posix_filter_stack_marker_env(environment);
        if (!filtered_env) error = ENOMEM;
    }
    if (!error) {
        *admission_error=pov5_submission_admission_check(submission_expires_unix_ms);
        error=*admission_error;
        if (!error) error = posix_spawn(pid, image_path, &actions, &attributes, argv, filtered_env);
    }
    RT_OWNED_HOST_FREE(filtered_env);
    if (actions_ready) (void)posix_spawn_file_actions_destroy(&actions);
    if (attributes_ready) (void)posix_spawnattr_destroy(&attributes);
    return error;
}

/* Darwin arm of pov4_start_exact. Exec proof is posix_spawn success for a
 * START_SUSPENDED child whose main image vnode is the pinned snapshot inode
 * and whose snapshot bytes still match the bound digest; only then is it
 * resumed. Weaker than Linux: the snapshot is launched by pathname and is not
 * kernel-sealed, so same-UID processes are trusted (see the capability bits).
 * There is no memory cap: memory_limit must be zero. */
static enum Pov4StartOutcome pov4_start_exact_darwin(
    int executable_fd, int cwd_fd, Pov4Request* request,
    int64_t request_started_ns, int64_t prepared_ns,
    int64_t execution_deadline_ns, int64_t kill_deadline_ns,
    int64_t cleanup_deadline_ns, RtOwnedProcessTokenV2* token,
    int* exec_error_out, int* exec_failure_class_out) {
    struct stat pinned, named; char image_path[MAXPATHLEN];
    if (request->memory_limit != 0) {
        close(executable_fd); close(cwd_fd); errno = ENOTSUP; return POV4_START_NO_CHILD;
    }
    if (fstat(executable_fd, &pinned) != 0 || !S_ISREG(pinned.st_mode) ||
        fcntl(executable_fd, F_GETPATH, image_path) != 0 ||
        lstat(image_path, &named) != 0 || !S_ISREG(named.st_mode) ||
        named.st_dev != pinned.st_dev || named.st_ino != pinned.st_ino ||
        !pov4_darwin_snapshot_matches(executable_fd, &pinned, request->executable_digest)) {
        close(executable_fd); close(cwd_fd); errno = ESTALE; return POV4_START_NO_CHILD;
    }
    uint64_t output_limit = request->stdout_limit + request->stderr_limit;
    RtOwnedCapturedByte* retained = NULL;
    if (output_limit) {
        retained = (RtOwnedCapturedByte*)RT_OWNED_HOST_MALLOC(
            (size_t)output_limit * sizeof(*retained));
        if (!retained) { close(executable_fd); close(cwd_fd); errno = ENOMEM; return POV4_START_NO_CHILD; }
    }
    uint32_t index = 0; uint64_t generation = 0;
    if (!owned_reserve(&index, &generation)) {
        close(executable_fd); close(cwd_fd); RT_OWNED_HOST_FREE(retained);
        errno = EAGAIN; return POV4_START_NO_CHILD;
    }
    RtOwnedProcessTokenV2 minted = {0, 0};
    if (!owned_token_mint_install_reserved(index, generation, &minted)) {
        int saved = errno; owned_release(index, generation);
        close(executable_fd); close(cwd_fd); RT_OWNED_HOST_FREE(retained);
        errno = saved; return POV4_START_NO_CHILD;
    }
    int out_pipe[2] = {-1, -1}, err_pipe[2] = {-1, -1}, in_pipe[2] = {-1, -1};
    if (owned_pipe_cloexec(out_pipe) != 0 || owned_pipe_cloexec(err_pipe) != 0 ||
        (request->atomic_input_bound && owned_pipe_cloexec(in_pipe) != 0) ||
        !owned_set_nonblocking(out_pipe[0]) || !owned_set_nonblocking(err_pipe[0]) ||
        (request->atomic_input_bound && !owned_set_nonblocking(in_pipe[1]))) {
        int saved = errno;
        if (out_pipe[0] >= 0) { close(out_pipe[0]); close(out_pipe[1]); }
        if (err_pipe[0] >= 0) { close(err_pipe[0]); close(err_pipe[1]); }
        if (in_pipe[0] >= 0) { close(in_pipe[0]); close(in_pipe[1]); }
        close(executable_fd); close(cwd_fd); RT_OWNED_HOST_FREE(retained);
        owned_release(index, generation); errno = saved; return POV4_START_NO_CHILD;
    }
    /* Take the snapshot reference before the child exists, so a concurrent
     * close can only retire the pin, never unlink the image it launches. */
    uint64_t pin_ref = owned_darwin_pin_retain(executable_fd, request->environment);
#ifndef RT_OWNED_EXTERNAL_PIN
    if (pin_ref == 0) {
        close(out_pipe[0]); close(out_pipe[1]); close(err_pipe[0]); close(err_pipe[1]);
        if (request->atomic_input_bound) { close(in_pipe[0]); close(in_pipe[1]); }
        close(executable_fd); close(cwd_fd); RT_OWNED_HOST_FREE(retained);
        owned_release(index, generation); errno = ESTALE; return POV4_START_NO_CHILD;
    }
#endif
    pid_t pid = -1;
    int spawn_error = pov4_darwin_spawn_suspended(&pid, image_path, cwd_fd,
        request->atomic_input_bound ? in_pipe[0] : -1, out_pipe[1], err_pipe[1],
        request->argv, request->environment, request->submission_expires_unix_ms,
        &request->submission_admission_error);
    close(out_pipe[1]); close(err_pipe[1]);
    if (request->atomic_input_bound) close(in_pipe[0]);
    close(cwd_fd);
    if (spawn_error != 0) {
        owned_darwin_pin_release(pin_ref);
        close(out_pipe[0]); close(err_pipe[0]);
        if (request->atomic_input_bound) close(in_pipe[1]);
        close(executable_fd); RT_OWNED_HOST_FREE(retained);
        owned_release(index, generation); errno = spawn_error;
        return POV4_START_NO_CHILD;
    }
    /* From here the suspended child is owned by the slot and never dropped. */
    int64_t process_started_ns = owned_now_ns();
    pthread_mutex_lock(&rt_owned_lock);
    RtOwnedSlot* slot = &rt_owned_slots[index];
    slot->pid = pid; slot->pgid = pid; slot->pidfd = -1; slot->start_identity = 0;
    slot->group_retire = request->descendant_policy == POV4_DESCENDANT_PROCESS_GROUP;
    slot->token_high = minted.high; slot->token_low = minted.low; slot->state = 1;
    slot->out_fd = out_pipe[0]; slot->err_fd = err_pipe[0]; slot->out_open = 1; slot->err_open = 1;
    slot->in_fd = request->atomic_input_bound ? in_pipe[1] : -1;
    slot->in_open = request->atomic_input_bound;
    slot->input = request->atomic_input;
    slot->input_len = request->atomic_input_len;
    slot->input_written = 0;
    slot->input_contract_v3 = request->atomic_input_bound;
    if (request->atomic_input_bound)
        memcpy(slot->input_sha256, request->atomic_input_digest, 32);
    request->atomic_input = NULL;
    if (slot->in_open && slot->input_len == 0) owned_async_close_input(slot);
    slot->started_ms = request_started_ns / 1000000;
    slot->finished_ms = -1; slot->request_started_ns = request_started_ns;
    slot->prepared_ns = prepared_ns; slot->process_started_ns = process_started_ns;
    slot->exec_confirmed_ns = -1; slot->leader_waited_ns = -1; slot->tree_empty_ns = -1;
    slot->execution_deadline_ns = execution_deadline_ns;
    slot->kill_deadline_ns = kill_deadline_ns; slot->cleanup_deadline_ns = cleanup_deadline_ns;
    slot->unlimited_term_grace_ns = request->term_grace_ns;
    slot->unlimited_cleanup_budget_ns = request->cleanup_budget_ns;
    slot->timeout_ms = request->wall_budget_ns == 0 ? 0 : RT_OWNED_ABI_MAX_TIMEOUT_MS;
    slot->term_grace_ms = 0;
    slot->term_at_ms = -1; slot->drain_deadline_ms = -1;
    slot->output_limit = output_limit; slot->stdout_limit = request->stdout_limit;
    slot->stderr_limit = request->stderr_limit; slot->retained = retained;
    pthread_mutex_unlock(&rt_owned_lock);
    *token = minted;

    int failure = 0, failure_class = RT_OWNED_EXEC_FAILURE_PROVIDER_V4;
    if (process_started_ns < prepared_ns) {
        failure = EIO; failure_class = RT_OWNED_EXEC_FAILURE_CLOCK_V4;
    }
    pthread_mutex_lock(slot->state_lock);
    slot->darwin_pin_ref = pin_ref;
    pthread_mutex_unlock(slot->state_lock);
    if (!failure && getpgid(pid) != pid) failure = EPERM;
    uint64_t identity = 0;
    if (!failure && (identity = owned_start_identity(pid)) == 0) failure = errno ? errno : ESRCH;
    if (!failure && (!pov4_darwin_main_image_is(pid, pinned.st_dev, pinned.st_ino) ||
                     !pov4_darwin_snapshot_matches(executable_fd, &pinned,
                                                   request->executable_digest)))
        failure = ESTALE;
    close(executable_fd);
    int64_t confirm_deadline_ns = execution_deadline_ns > 0
        ? execution_deadline_ns : request_started_ns + 30000000000LL;
    int64_t confirmed_ns = -1;
#ifdef RT_PROCESS_OBSERVATION_V4_TESTING
    if (!failure && pov4_test_exec_failure_count > 0) {
        pov4_test_exec_failure_count--;
        failure = pov4_test_exec_failure_errno;
    }
#endif
    if (!failure) {
        confirmed_ns = owned_now_ns();
        if (confirmed_ns < 0) { failure = EIO; failure_class = RT_OWNED_EXEC_FAILURE_CLOCK_V4; }
        else if (confirmed_ns > confirm_deadline_ns) {
            failure = ETIMEDOUT; failure_class = RT_OWNED_EXEC_FAILURE_DEADLINE_V4;
        }
    }
    if (!failure) {
        int admission=pov5_submission_admission_check(request->submission_expires_unix_ms);
        if (admission) {
            failure=admission;
            failure_class=admission==ETIMEDOUT?RT_OWNED_EXEC_FAILURE_DEADLINE_V4:RT_OWNED_EXEC_FAILURE_CLOCK_V4;
        }
    }
    if (!failure && kill(pid, SIGCONT) != 0) failure = errno ? errno : EIO;
    pthread_mutex_lock(slot->state_lock);
    slot->start_identity = identity;
    if (!failure) {
        slot->exec_confirmed_ns = confirmed_ns;
        pthread_mutex_unlock(slot->state_lock);
        return POV4_START_CONFIRMED;
    }
    slot->runtime_error = failure;
    owned_arm_unlimited_cleanup(slot, owned_now_ns(), 1);
    cleanup_deadline_ns = slot->cleanup_deadline_ns;
    /* A suspended child cannot act on SIGTERM; KILL always follows. */
    slot->term_attempted = 1;
    enum Pov4SignalOutcome term =
        pov4_signal_owned_child(pid, -1, SIGTERM, slot->group_retire);
    if (term == POV4_SIGNAL_SENT) slot->term_sent = 1;
    else if (term == POV4_SIGNAL_GONE)
        pov4_reconcile_gone_child_locked(slot, pid, cleanup_deadline_ns);
    if (!slot->reaped) {
        slot->kill_attempted = 1;
        enum Pov4SignalOutcome killed =
            pov4_signal_owned_child(pid, -1, SIGKILL, slot->group_retire);
        if (killed == POV4_SIGNAL_SENT) slot->kill_sent = 1;
        else if (killed == POV4_SIGNAL_GONE)
            pov4_reconcile_gone_child_locked(slot, pid, cleanup_deadline_ns);
    }
    pthread_mutex_unlock(slot->state_lock);
    *exec_error_out = failure;
    *exec_failure_class_out = failure_class;
    return POV4_START_CLEANUP;
}
#endif

static enum Pov4StartOutcome pov4_start_exact(
    int executable_fd, int cwd_fd, Pov4Request* request,
    int64_t request_started_ns, int64_t prepared_ns,
    int64_t execution_deadline_ns, int64_t kill_deadline_ns,
    int64_t cleanup_deadline_ns, RtOwnedProcessTokenV2* token,
    int* exec_error_out, int* exec_failure_class_out) {
    *exec_error_out = 0;
    *exec_failure_class_out = RT_OWNED_EXEC_FAILURE_PROVIDER_V4;
    memset(token, 0, sizeof(*token));
#if defined(RT_OWNED_DARWIN_V4)
    return pov4_start_exact_darwin(executable_fd, cwd_fd, request,
        request_started_ns, prepared_ns, execution_deadline_ns,
        kill_deadline_ns, cleanup_deadline_ns, token,
        exec_error_out, exec_failure_class_out);
#elif !defined(__linux__)
    (void)request; (void)request_started_ns; (void)prepared_ns;
    (void)execution_deadline_ns; (void)kill_deadline_ns;
    (void)cleanup_deadline_ns;
    close(executable_fd); close(cwd_fd);
    *exec_error_out = ENOTSUP;
    errno = ENOTSUP;
    return POV4_START_NO_CHILD;
#else
    if (pov4_environment_steers_loader(request->environment)) {
        close(executable_fd); close(cwd_fd);
        *exec_error_out = EPERM;
        errno = EPERM; return POV4_START_NO_CHILD;
    }
    uint64_t output_limit = request->stdout_limit + request->stderr_limit;
    RtOwnedCapturedByte* retained = NULL;
    if (output_limit) {
        retained = (RtOwnedCapturedByte*)RT_OWNED_HOST_MALLOC(
            (size_t)output_limit * sizeof(*retained));
        if (!retained) { close(executable_fd); close(cwd_fd); errno = ENOMEM; return POV4_START_NO_CHILD; }
    }
    uint32_t index = 0; uint64_t generation = 0;
    if (!owned_reserve(&index, &generation)) {
        close(executable_fd); close(cwd_fd); RT_OWNED_HOST_FREE(retained);
        errno = EAGAIN; return POV4_START_NO_CHILD;
    }
    RtOwnedProcessTokenV2 minted = {0, 0};
    if (!owned_token_mint_install_reserved(index, generation, &minted)) {
        int saved=errno; owned_release(index,generation); close(executable_fd); close(cwd_fd);
        RT_OWNED_HOST_FREE(retained); errno=saved; return POV4_START_NO_CHILD;
    }
    int out_pipe[2]={-1,-1}, err_pipe[2]={-1,-1}, exec_pipe[2]={-1,-1};
    int in_pipe[2]={-1,-1};
    if (owned_pipe_cloexec(out_pipe)!=0 || owned_pipe_cloexec(err_pipe)!=0 ||
        (request->atomic_input_bound && owned_pipe_cloexec(in_pipe)!=0) ||
        owned_pipe_cloexec(exec_pipe)!=0 || !owned_set_nonblocking(exec_pipe[0]) ||
        !owned_set_nonblocking(out_pipe[0]) ||
        !owned_set_nonblocking(err_pipe[0]) ||
        (request->atomic_input_bound && !owned_set_nonblocking(in_pipe[1]))) {
        int saved=errno;
        if(out_pipe[0]>=0){close(out_pipe[0]);close(out_pipe[1]);}
        if(err_pipe[0]>=0){close(err_pipe[0]);close(err_pipe[1]);}
        if(in_pipe[0]>=0){close(in_pipe[0]);close(in_pipe[1]);}
        if(exec_pipe[0]>=0){close(exec_pipe[0]);close(exec_pipe[1]);}
        close(executable_fd); close(cwd_fd); RT_OWNED_HOST_FREE(retained);
        owned_release(index,generation); errno=saved; return POV4_START_NO_CHILD;
    }
    int admission=pov5_submission_admission_check(request->submission_expires_unix_ms);
    if (admission) {
        request->submission_admission_error=admission;
        close(out_pipe[0]);close(out_pipe[1]);close(err_pipe[0]);close(err_pipe[1]);
        close(exec_pipe[0]);close(exec_pipe[1]);
        if (request->atomic_input_bound) {close(in_pipe[0]);close(in_pipe[1]);}
        close(executable_fd);close(cwd_fd);RT_OWNED_HOST_FREE(retained);
        owned_release(index,generation);errno=admission;return POV4_START_NO_CHILD;
    }
    RtPinLaunchLibs launch_libs;
    char** launch_environment=NULL;
    if (!rt_pin_launch_libs_for_fd(executable_fd,&launch_libs) ||
        !(launch_environment=rt_pin_launch_environment(request->environment,&launch_libs))) {
        int saved=errno?errno:ESTALE;
        if (launch_libs.count>0) rt_pin_launch_libs_release(&launch_libs);
        close(out_pipe[0]);close(out_pipe[1]);close(err_pipe[0]);close(err_pipe[1]);
        close(exec_pipe[0]);close(exec_pipe[1]);
        if (request->atomic_input_bound) {close(in_pipe[0]);close(in_pipe[1]);}
        close(executable_fd);close(cwd_fd);RT_OWNED_HOST_FREE(retained);
        owned_release(index,generation);*exec_error_out=saved;errno=saved;return POV4_START_NO_CHILD;
    }
    pid_t pid=fork();
    if(pid==0){
        close(exec_pipe[0]); close(out_pipe[0]); close(err_pipe[0]);
        if (request->atomic_input_bound) close(in_pipe[1]);
        if(setpgid(0,0)!=0) owned_child_exec_failed(exec_pipe[1],errno);
        if(dup2(out_pipe[1],STDOUT_FILENO)<0 || dup2(err_pipe[1],STDERR_FILENO)<0)
            owned_child_exec_failed(exec_pipe[1],errno);
        if(request->atomic_input_bound && dup2(in_pipe[0],STDIN_FILENO)<0)
            owned_child_exec_failed(exec_pipe[1],errno);
        if(out_pipe[1]>STDERR_FILENO) close(out_pipe[1]);
        if(err_pipe[1]>STDERR_FILENO) close(err_pipe[1]);
        if(request->atomic_input_bound) {
            if(in_pipe[0]>STDERR_FILENO) close(in_pipe[0]);
        } else {
            int null_fd=open("/dev/null",O_RDONLY|O_CLOEXEC);
            if(null_fd<0 || dup2(null_fd,STDIN_FILENO)<0)
                owned_child_exec_failed(exec_pipe[1],errno?errno:EIO);
            if(null_fd>STDERR_FILENO) close(null_fd);
        }
        if(fchdir(cwd_fd)!=0) owned_child_exec_failed(exec_pipe[1],errno);
        close(cwd_fd);
        if(request->memory_limit>0){
            struct rlimit limit={(rlim_t)request->memory_limit,(rlim_t)request->memory_limit};
            if((uint64_t)limit.rlim_cur!=request->memory_limit || setrlimit(RLIMIT_AS,&limit)!=0)
                owned_child_exec_failed(exec_pipe[1],errno?errno:EOVERFLOW);
        }
        if(ptrace(PTRACE_TRACEME,0,NULL,NULL)!=0 || raise(SIGSTOP)!=0)
            owned_child_exec_failed(exec_pipe[1],errno?errno:EIO);
        if(!rt_pin_launch_child_prepare(executable_fd,exec_pipe[1],&launch_libs))
            owned_child_exec_failed(exec_pipe[1],errno?errno:EIO);
        int exec_admission=pov5_submission_admission_check(request->submission_expires_unix_ms);
        if(exec_admission) owned_child_exec_failed(exec_pipe[1],exec_admission);
        fexecve(executable_fd,request->argv,launch_environment);
        owned_child_exec_failed(exec_pipe[1],errno);
    }
    rt_pin_launch_libs_release(&launch_libs); free(launch_environment);
    close(exec_pipe[1]); close(out_pipe[1]); close(err_pipe[1]);
    if(request->atomic_input_bound) close(in_pipe[0]);
    close(executable_fd); close(cwd_fd);
    if(pid<0){
        int saved=errno; close(exec_pipe[0]);close(out_pipe[0]);close(err_pipe[0]);
        if(request->atomic_input_bound) close(in_pipe[1]);
        RT_OWNED_HOST_FREE(retained); owned_release(index,generation); errno=saved;
        return POV4_START_NO_CHILD;
    }
    int64_t process_started_ns=owned_now_ns();
    pthread_mutex_lock(&rt_owned_lock);
    RtOwnedSlot* slot=&rt_owned_slots[index];
    slot->pid=pid; slot->pgid=pid; slot->pidfd=-1; slot->start_identity=0;
    /* The child ran setpgid(0,0) above; carry the admitted policy exactly as
     * pov4_start_exact_darwin does. Without it a ProcessGroup request ran
     * leader-only and every frozen receipt said tree_control=0 tree_empty=0
     * (run-26 HIR worker retirement; runtime_process_group_retire_linux_selfcheck). */
    slot->group_retire = request->descendant_policy == POV4_DESCENDANT_PROCESS_GROUP;
    slot->token_high=minted.high; slot->token_low=minted.low; slot->state=1;
    slot->out_fd=out_pipe[0]; slot->err_fd=err_pipe[0]; slot->out_open=1; slot->err_open=1;
    slot->in_fd=request->atomic_input_bound ? in_pipe[1] : -1;
    slot->in_open=request->atomic_input_bound;
    slot->input=request->atomic_input;
    slot->input_len=request->atomic_input_len;
    slot->input_written=0;
    slot->input_contract_v3=request->atomic_input_bound;
    if(request->atomic_input_bound)
        memcpy(slot->input_sha256,request->atomic_input_digest,32);
    request->atomic_input=NULL;
    if(slot->in_open && slot->input_len==0) owned_async_close_input(slot);
    slot->started_ms=request_started_ns/1000000;
    slot->finished_ms=-1; slot->request_started_ns=request_started_ns;
    slot->prepared_ns=prepared_ns; slot->process_started_ns=process_started_ns;
    slot->exec_confirmed_ns=-1; slot->leader_waited_ns=-1; slot->tree_empty_ns=-1;
    slot->execution_deadline_ns=execution_deadline_ns;
    slot->kill_deadline_ns=kill_deadline_ns; slot->cleanup_deadline_ns=cleanup_deadline_ns;
    slot->unlimited_term_grace_ns=request->term_grace_ns;
    slot->unlimited_cleanup_budget_ns=request->cleanup_budget_ns;
    slot->timeout_ms=request->wall_budget_ns == 0 ? 0 : RT_OWNED_ABI_MAX_TIMEOUT_MS;
    slot->term_grace_ms=0;
    slot->term_at_ms=-1; slot->drain_deadline_ms=-1;
    slot->output_limit=output_limit; slot->stdout_limit=request->stdout_limit;
    slot->stderr_limit=request->stderr_limit; slot->retained=retained;
    pthread_mutex_unlock(&rt_owned_lock);
    *token=minted;

    int failure=0;
    int failure_class = RT_OWNED_EXEC_FAILURE_PROVIDER_V4;
    if(process_started_ns<prepared_ns) {
        failure=EIO;
        failure_class=RT_OWNED_EXEC_FAILURE_CLOCK_V4;
    }
    if(!failure && setpgid(pid,pid)!=0 && errno!=EACCES && errno!=EEXIST) failure=errno;
    if(!failure && getpgid(pid)!=pid) failure=EPERM;
    int pidfd=-1; uint64_t identity=0;
    if(!failure && (pidfd=owned_pidfd_open(pid))<0) failure=errno?errno:ENOTSUP;
    if(!failure && (identity=owned_start_identity(pid))==0) failure=errno?errno:ESRCH;
    pthread_mutex_lock(slot->state_lock);
    slot->pidfd=pidfd; slot->start_identity=identity;
    pthread_mutex_unlock(slot->state_lock);
    int child_reaped=0, terminal_status=0; int64_t confirmed_ns=-1; uint64_t retries=0;
    /* Exec confirmation is a finite control lease even for unlimited work. */
    int64_t confirm_deadline_ns = execution_deadline_ns > 0
        ? execution_deadline_ns : (request->deferred_launch&&request_started_ns>INT64_MAX-30000000000LL
            ? INT64_MAX : request_started_ns+30000000000LL);
    if(request->deferred_launch) {
        pthread_mutex_lock(slot->state_lock);
        slot->launch_exec_fd=exec_pipe[0];exec_pipe[0]=-1;
        slot->launch_phase=failure?5:1; /* kill-needed or initial-stop wait */
        slot->launch_failure=failure;slot->launch_failure_class=failure_class;
        slot->launch_error_count=0;slot->launch_confirm_deadline_ns=confirm_deadline_ns;
        slot->launch_event_ns=-1;
        pthread_mutex_unlock(slot->state_lock);
        /* Includes post-fork setup failure: NEVER enter synchronous kill/reap
         * or exec-confirmation loops. The exact child and error FD remain owned. */
        return POV6_START_PENDING;
    }
    if(!failure && !owned_confirm_exec_v4(pid,exec_pipe[0],confirm_deadline_ns,
            &confirmed_ns,&retries,&child_reaped,&failure,&failure_class,
            &terminal_status)) {
        if(!failure) failure=EIO;
    }
    close(exec_pipe[0]);
    pthread_mutex_lock(slot->state_lock);
    slot->eintr_retries=owned_add_sat(slot->eintr_retries,retries);
    if(child_reaped){
        slot->reaped=1; slot->status=terminal_status; slot->leader_waited_ns=owned_now_ns();
        slot->finished_ms=slot->leader_waited_ns/1000000;
        owned_arm_unlimited_cleanup(slot, slot->leader_waited_ns, 0);
        slot->drain_deadline_ms=(slot->cleanup_deadline_ns+999999)/1000000;
    }
    if(!failure){
        slot->exec_confirmed_ns=confirmed_ns;
        pthread_mutex_unlock(slot->state_lock);
        return POV4_START_CONFIRMED;
    }
    slot->runtime_error=failure;
    owned_arm_unlimited_cleanup(slot, owned_now_ns(), 1);
    cleanup_deadline_ns=slot->cleanup_deadline_ns;
    if(!slot->reaped){
        slot->term_attempted=1;
        enum Pov4SignalOutcome term =
            pov4_signal_owned_child(pid,pidfd,SIGTERM,slot->group_retire);
        if(term==POV4_SIGNAL_SENT) slot->term_sent=1;
        else if(term==POV4_SIGNAL_GONE)
            pov4_reconcile_gone_child_locked(slot,pid,cleanup_deadline_ns);
        if(!slot->reaped){
            slot->kill_attempted=1;
            enum Pov4SignalOutcome kill =
                pov4_signal_owned_child(pid,pidfd,SIGKILL,slot->group_retire);
            if(kill==POV4_SIGNAL_SENT) slot->kill_sent=1;
            else if(kill==POV4_SIGNAL_GONE)
                pov4_reconcile_gone_child_locked(slot,pid,cleanup_deadline_ns);
        }
    }
    pthread_mutex_unlock(slot->state_lock);
    *exec_error_out=failure;
    *exec_failure_class_out=failure_class;
    return POV4_START_CLEANUP;
#endif
}

typedef struct Pov4Slot {
    int active;
    int busy;
    int frozen;
    int cleanup_only;
    int64_t reservation_token; /* Reserved owners reject legacy ticket access. */
    uint64_t request_high, request_low, ticket_high, ticket_low;
    RtOwnedProcessTokenV2 core;
    int64_t words[POV4_WORDS];
    uint8_t request_digest[POV4_DIGEST_BYTES];
    uint8_t frozen_digest[POV4_DIGEST_BYTES];
    int atomic_input_bound;
    uint64_t atomic_input_len;
    uint8_t atomic_input_digest[32];
    RtOwnedProcessInputReceiptV3 atomic_input_receipt;
    uint8_t* stdout_bytes;
    uint8_t* stderr_bytes;
    uint64_t stdout_count, stderr_count;
    uint64_t stdout_limit, stderr_limit;
} Pov4Slot;

static Pov4Slot pov4_slots[POV4_SLOTS];
static pthread_mutex_t pov4_slots_lock = PTHREAD_MUTEX_INITIALIZER;

/* All Linux reservation gates establish canonical origin before mint/lookup.
 * V6 activation additionally fences ticket follow-ups; unrelated raw adapters
 * retain their prior behavior. No origin is recreated. */
#if defined(__linux__)
#include <stdatomic.h>
#include "runtime_local_unix_bridge_v1.h"
_Static_assert(ATOMIC_INT_LOCK_FREE==2,"V6 admission atomics must be lock-free");
static atomic_uint pov6_active;
static atomic_uint pov6_thread_sequence;
static _Thread_local unsigned pov6_thread_stamp;
static int pov6_origin_activate(void) {
    if(!simple_local_unix_origin_v1()){errno=EPERM;return 0;}
    atomic_store_explicit(&pov6_active,1,memory_order_release);return 1;
}
/* Every Linux reservation is V6-eligible: establish origin before even a
 * legacy reservation lookup/mint can first hold the shared gate. */
static int pov6_reservation_origin(void) {
    if(!simple_local_unix_origin_v1()){errno=EPERM;return 0;}return 1;
}
static int pov6_origin_if_active(void) {
    if(!atomic_load_explicit(&pov6_active,memory_order_acquire))return 1;
    if(!simple_local_unix_origin_v1()){errno=EPERM;return 0;}return 1;
}
/* Called only after canonical origin admission. A new OS thread starts at zero;
 * even a recycled numeric TID cannot reuse a previously issued stamp. */
static unsigned pov6_current_thread_stamp(void) {
    if(pov6_thread_stamp)return pov6_thread_stamp;
    unsigned before=atomic_load_explicit(&pov6_thread_sequence,memory_order_relaxed);
    for(unsigned attempt=0;attempt<16;attempt++){
        if(before==UINT_MAX){errno=EOVERFLOW;return 0;}
        if(atomic_compare_exchange_weak_explicit(&pov6_thread_sequence,&before,before+1,
                memory_order_relaxed,memory_order_relaxed)) {
            pov6_thread_stamp=before+1;return pov6_thread_stamp;
        }
    }
    errno=EBUSY;return 0;
}
#else
static int pov6_origin_if_active(void){return 1;}
static int pov6_reservation_origin(void){return 1;}
#endif

/* Reservation authority is delivered before any child side effect. Tokens are
 * monotonically minted and never reused, including when a slot is recycled. */
typedef struct Pov4Reservation {
    int64_t token;
    int busy;
    int state; /* 1 reserved,2 attempting,3 no child,4 owned,5 acked,6 V6 launch pending */
    int deferred_launch;
    int submit_tid; /* V6 submitting Linux thread; checked before child locks */
    unsigned submit_thread_stamp;
    uint32_t owner_index;
    int64_t executable_pin, cwd_pin;
    int64_t submission_expires_unix_ms;
    int submission_admission_error;
    uint8_t request_digest[32];
} Pov4Reservation;
static Pov4Reservation pov4_reservations[POV4_SLOTS];
static uint64_t pov4_reservation_sequence;
static pthread_mutex_t pov4_reservations_lock = PTHREAD_MUTEX_INITIALIZER;
#ifdef RT_PROCESS_OBSERVATION_V4_TESTING
/* Compile-time-only controls; no production API/environment fault knob. */
static int pov4_reservation_test_retry_collect;
static int pov4_reservation_test_drop_start;
static int pov4_reservation_test_corrupt_observe;
static int pov4_reservation_test_corrupt_observe_ticket;
static int pov4_reservation_test_corrupt_ack;
#endif


static void pov4_words_base(int64_t words[POV4_WORDS], int kind, int status,
                            int64_t request_started_ns, int64_t prepared_ns) {
    memset(words, 0, sizeof(int64_t) * POV4_WORDS);
    words[POV4_VERSION] = POV4_VERSION_VALUE;
    words[POV4_PACKET_KIND] = kind;
    words[POV4_WORD_COUNT] = POV4_WORDS;
    words[POV4_STATUS] = status;
    words[POV4_PHASE] = status == POV4_STATUS_REJECTED
        ? POV4_PHASE_REJECTED : POV4_PHASE_RUNNING;
    words[POV4_EXEC_STATE] = status == POV4_STATUS_REJECTED
        ? POV4_EXEC_FAILED : POV4_EXEC_CONFIRMED;
    words[POV4_PID] = 0;
    words[POV4_RAW_WAIT] = -1;
    words[POV4_EXIT_CODE] = -1;
    words[POV4_REQUEST_STARTED_NS] = request_started_ns;
    words[POV4_PREPARED_NS] = prepared_ns;
    words[POV4_PROCESS_STARTED_NS] = -1;
    words[POV4_EXEC_CONFIRMED_NS] = -1;
    words[POV4_LEADER_WAITED_NS] = -1;
    words[POV4_TREE_EMPTY_NS] = -1;
    words[POV4_EXECUTION_DEADLINE_NS] = -1;
    words[POV4_KILL_DEADLINE_NS] = -1;
    words[POV4_CLEANUP_DEADLINE_NS] = -1;
    words[POV4_STDOUT_STATE] = POV4_STREAM_EOF;
    words[POV4_STDERR_STATE] = POV4_STREAM_EOF;
    words[POV4_ENFORCEMENT_KIND] = POV4_ENFORCEMENT_NONE;
}

static SplArray* pov4_bytes(const uint8_t* bytes, uint64_t count) {
    return owned_adapter_bytes((const char*)bytes, count);
}

static SplArray* pov4_tuple4(const uint8_t* out, uint64_t out_count,
                             const uint8_t* err, uint64_t err_count,
                             const uint8_t* binding, uint64_t binding_count,
                             const int64_t words[POV4_WORDS]) {
    SplArray* out_value = pov4_bytes(out, out_count);
    SplArray* err_value = pov4_bytes(err, err_count);
    SplArray* binding_value = pov4_bytes(binding, binding_count);
    SplArray* word_value = owned_adapter_values(words, POV4_WORDS);
    SplArray* tuple = NULL;
    if (out_value && err_value && binding_value && word_value &&
        (tuple = rt_array_new(4)) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)out_value) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)err_value) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)binding_value) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)word_value)) return tuple;
    if (tuple) rt_array_free(tuple);
    if (out_value) rt_array_free(out_value);
    if (err_value) rt_array_free(err_value);
    if (binding_value) rt_array_free(binding_value);
    if (word_value) rt_array_free(word_value);
    return NULL;
}

static void pov4_tuple4_free(SplArray* tuple) {
    if (!tuple) return;
    if (rt_array_len(tuple) == 4) {
        for (int i = 0; i < 4; i++) {
            SplArray* item = (SplArray*)(uintptr_t)rt_array_get(tuple, i);
            if (item) rt_array_free(item);
        }
    }
    rt_array_free(tuple);
}

static int pov4_tuple4_replace_words(SplArray* tuple,
                                     const int64_t words[POV4_WORDS]) {
    if (!tuple || rt_array_len(tuple) != 4) return 0;
    SplArray* values = (SplArray*)(uintptr_t)rt_array_get(tuple, 3);
    if (!values || rt_array_len(values) != POV4_WORDS) return 0;
    for (int i = 0; i < POV4_WORDS; i++)
        if (!rt_array_set(values, i, rt_value_int(words[i]))) return 0;
    return 1;
}

static SplArray* pov4_rejected(int error, int failure_phase, int failure_reason,
                               int64_t request_started_ns, int request_valid,
                               const Pov4Request* request) {
    int clock_basis_available = request_started_ns >= 0;
    int64_t prepared = owned_now_ns();
    if (prepared < request_started_ns) prepared = request_started_ns;
    int64_t words[POV4_WORDS];
    pov4_words_base(words, POV4_KIND_POLL, POV4_STATUS_REJECTED,
                    request_started_ns < 0 ? 0 : request_started_ns,
                    prepared < 0 ? (request_started_ns < 0 ? 0 : request_started_ns) : prepared);
    words[POV4_VALIDITY] = request_valid ? POV4_VALID_REQUEST : 0;
    words[POV4_FAILURE_PHASE] = failure_phase;
    words[POV4_FAILURE_REASON] = failure_reason;
    words[POV4_ERRNO] = error > 0 ? error : EIO;
    words[POV4_EXEC_ERRNO] = failure_reason == POV4_REASON_EXEC ? words[POV4_ERRNO] : 0;
    if (request) {
        words[POV4_ENFORCEMENT_KIND] = request->enforcement_kind;
        words[POV4_MEMORY_LIMIT_BYTES] = (int64_t)request->memory_limit;
    }
    int64_t nominal = owned_clock_resolution_ns(CLOCK_MONOTONIC);
    if (clock_basis_available && nominal > 0) {
        words[POV4_VALIDITY] |= POV4_VALID_CLOCK;
        words[POV4_CLOCK_ID] = POV4_CLOCK_MONOTONIC;
        words[POV4_CLOCK_NOMINAL_RES_NS] = nominal;
        words[POV4_CLOCK_EFFECTIVE_RES_NS] = nominal > POV4_EFFECTIVE_CLOCK_NS
            ? nominal : POV4_EFFECTIVE_CLOCK_NS;
        words[POV4_CLOCK_CPU_RES_NS] = 1000;
    }
    return pov4_tuple4(NULL, 0, NULL, 0, NULL, 0, words);
}

static int pov4_reserve(uint32_t* index) {
    if(!pov6_origin_if_active())return 0;
    if (pthread_mutex_lock(&pov4_slots_lock) != 0) { errno = EBUSY; return 0; }
    int found = -1;
    for (int i = 0; i < POV4_SLOTS; i++) if (!pov4_slots[i].active) { found = i; break; }
    if (found >= 0) {
        memset(&pov4_slots[found], 0, sizeof(pov4_slots[found]));
        pov4_slots[found].active = 1; pov4_slots[found].busy = 1;
        *index = (uint32_t)found;
    }
    pthread_mutex_unlock(&pov4_slots_lock);
    if (found < 0) { errno = EAGAIN; return 0; }
    return 1;
}

static Pov4Slot* pov4_acquire_ticket(SplArray* ticket, uint32_t* index) {
    if(!pov6_origin_if_active())return NULL;
    if (!ticket || rt_array_len(ticket) != POV4_TICKET_WORDS ||
        rt_value_as_int(rt_array_get(ticket, 0)) != POV4_VERSION_VALUE) {
        errno = EPROTO; return NULL;
    }
    int64_t rh = rt_value_as_int(rt_array_get(ticket, 1));
    int64_t rl = rt_value_as_int(rt_array_get(ticket, 2));
    int64_t th = rt_value_as_int(rt_array_get(ticket, 3));
    int64_t tl = rt_value_as_int(rt_array_get(ticket, 4));
    if (rh <= 0 || rl <= 0 || th <= 0 || tl <= 0) { errno = EPROTO; return NULL; }
    if (pthread_mutex_lock(&pov4_slots_lock) != 0) { errno = EBUSY; return NULL; }
    Pov4Slot* found = NULL;
    for (uint32_t i = 0; i < POV4_SLOTS; i++) {
        Pov4Slot* slot = &pov4_slots[i];
        if (slot->active && !slot->reservation_token && slot->request_high == (uint64_t)rh &&
            slot->request_low == (uint64_t)rl && slot->ticket_high == (uint64_t)th &&
            slot->ticket_low == (uint64_t)tl) {
            if (!slot->busy) { slot->busy = 1; found = slot; *index = i; }
            else errno = EBUSY;
            break;
        }
    }
    pthread_mutex_unlock(&pov4_slots_lock);
    if (!found && errno != EBUSY) errno = ESTALE;
    return found;
}

static void pov4_release_busy(uint32_t index) {
    pthread_mutex_lock(&pov4_slots_lock);
    if (index < POV4_SLOTS && pov4_slots[index].active) pov4_slots[index].busy = 0;
    pthread_mutex_unlock(&pov4_slots_lock);
}

static int pov4_append(uint8_t* destination, uint64_t* count, uint64_t limit,
                        const uint8_t* bytes, uint64_t length) {
    if (length > limit - *count) { errno = EOVERFLOW; return 0; }
    if (length) memcpy(destination + *count, bytes, (size_t)length);
    *count += length; return 1;
}

static int64_t pov4_timeval_ns(struct timeval value) {
    if (value.tv_sec < 0 || value.tv_usec < 0 || value.tv_usec >= 1000000 ||
        (int64_t)value.tv_sec > (INT64_MAX - value.tv_usec * 1000LL) / 1000000000LL)
        return 0;
    return (int64_t)value.tv_sec * 1000000000LL + (int64_t)value.tv_usec * 1000LL;
}

static void pov4_snapshot(Pov4Slot* owner, const RtOwnedProcessPollReceiptV2* poll) {
    RtOwnedSlot* core = owned_token_acquire(owner->core, NULL);
    if (!core) {
        owner->words[POV4_STATUS] = POV4_STATUS_PROVIDER_FAILED;
        owner->words[POV4_FAILURE_PHASE] = POV4_FAIL_WAIT;
        owner->words[POV4_FAILURE_REASON] = POV4_REASON_WAIT;
        owner->words[POV4_ERRNO] = ESTALE;
        return;
    }
    pthread_mutex_lock(core->state_lock);
    int64_t* w = owner->words;
    w[POV4_KILL_DEADLINE_NS] = core->kill_deadline_ns;
    w[POV4_CLEANUP_DEADLINE_NS] = core->cleanup_deadline_ns;
    w[POV4_TERM_ATTEMPTED] = core->term_attempted;
    w[POV4_TERM_SENT] = core->term_sent;
    w[POV4_KILL_ATTEMPTED] = core->kill_attempted;
    w[POV4_KILL_SENT] = core->kill_sent;
    w[POV4_LEADER_REAPED] = core->reaped;
    w[POV4_TREE_EMPTY] = 0;
    w[POV4_LEADER_WAITED_NS] = core->leader_waited_ns;
    w[POV4_TREE_EMPTY_NS] = -1;
    if (core->group_retire && !owner->cleanup_only) {
        /* Group control is a promise of the admitted ProcessGroup lease;
         * startup-cleanup receipts never carry tree authority. */
        w[POV4_TREE_CONTROL_AVAILABLE] = 1;
        w[POV4_VALIDITY] |= POV4_VALID_TREE_CONTROL;
        if (core->reaped && core->tree_empty_ns >= 0 && !core->group_incomplete) {
            w[POV4_TREE_EMPTY] = 1;
            w[POV4_TREE_EMPTY_NS] = core->tree_empty_ns;
        }
    }
    if (core->clock_failed ||
            (owner->cleanup_only &&
             (w[POV4_PROCESS_STARTED_NS] < 0 ||
              (core->reaped && core->leader_waited_ns < 0)))) {
        w[POV4_VALIDITY] &= ~POV4_VALID_CLOCK;
        w[POV4_CLOCK_ID] = 0;
        w[POV4_CLOCK_NOMINAL_RES_NS] = 0;
        w[POV4_CLOCK_EFFECTIVE_RES_NS] = 0;
        w[POV4_CLOCK_CPU_RES_NS] = 0;
    }
    w[POV4_STDOUT_SEEN] = (int64_t)core->stdout_seen;
    w[POV4_STDOUT_RETAINED] = (int64_t)core->stdout_kept;
    w[POV4_STDOUT_DELIVERED] = (int64_t)core->stdout_delivered;
    w[POV4_STDERR_SEEN] = (int64_t)core->stderr_seen;
    w[POV4_STDERR_RETAINED] = (int64_t)core->stderr_kept;
    w[POV4_STDERR_DELIVERED] = (int64_t)core->stderr_delivered;
    w[POV4_STDOUT_ERRNO] = core->stdout_read_error;
    w[POV4_STDERR_ERRNO] = core->stderr_read_error;
    w[POV4_STDOUT_STATE] = core->stdout_read_error ? POV4_STREAM_ERROR :
        (core->out_open ? POV4_STREAM_OPEN :
         (core->stdout_deadline_closed ? POV4_STREAM_DEADLINE : POV4_STREAM_EOF));
    w[POV4_STDERR_STATE] = core->stderr_read_error ? POV4_STREAM_ERROR :
        (core->err_open ? POV4_STREAM_OPEN :
         (core->stderr_deadline_closed ? POV4_STREAM_DEADLINE : POV4_STREAM_EOF));
    w[POV4_EINTR_RETRIES] = (int64_t)core->eintr_retries;
    if (core->reaped) {
        w[POV4_RAW_WAIT] = core->status;
        w[POV4_EXIT_CODE] = WIFEXITED(core->status) ? WEXITSTATUS(core->status) : -1;
        w[POV4_SIGNAL] = WIFSIGNALED(core->status) ? WTERMSIG(core->status) : 0;
    }
    if (core->child_usage_available) {
        int64_t user = pov4_timeval_ns(core->child_usage.ru_utime);
        int64_t system = pov4_timeval_ns(core->child_usage.ru_stime);
        w[POV4_USER_CPU_NS] = user; w[POV4_SYSTEM_CPU_NS] = system;
        w[POV4_TOTAL_CPU_NS] = user <= INT64_MAX - system ? user + system : INT64_MAX;
        w[POV4_CHILD_DIRECT_RSS_BYTES] = owned_direct_child_rss_bytes(&core->child_usage);
        w[POV4_VALIDITY] |= POV4_VALID_DIRECT_RSS;
    }
    if ((core->stdout_read_error || core->stderr_read_error) &&
            (!owner->cleanup_only || w[POV4_FAILURE_PHASE] == 0)) {
        w[POV4_FAILURE_PHASE] = POV4_FAIL_STREAM;
        w[POV4_FAILURE_REASON] = POV4_REASON_STREAM;
        w[POV4_ERRNO] = core->stdout_read_error ? core->stdout_read_error : core->stderr_read_error;
    } else if (core->clock_failed &&
            (!owner->cleanup_only || w[POV4_FAILURE_PHASE] == 0)) {
        w[POV4_FAILURE_PHASE] = POV4_FAIL_WAIT;
        w[POV4_FAILURE_REASON] = POV4_REASON_CLOCK;
        w[POV4_ERRNO] = EIO;
    } else if (!owner->cleanup_only && core->runtime_error && core->runtime_error != EAGAIN) {
        w[POV4_FAILURE_PHASE] = POV4_FAIL_WAIT;
        w[POV4_FAILURE_REASON] = POV4_REASON_WAIT;
        w[POV4_ERRNO] = core->runtime_error;
    }
    if (poll && poll->terminal) {
        w[POV4_STATUS] = owner->cleanup_only
            ? POV4_STATUS_PROVIDER_FAILED : POV4_STATUS_TERMINAL;
        w[POV4_PHASE] = POV4_PHASE_TERMINAL;
    }
    pthread_mutex_unlock(core->state_lock);
    owned_token_release(core);
}

static int pov4_apply_deadlines(Pov4Slot* owner, int cancel_requested) {
    RtOwnedSlot* core = owned_token_acquire(owner->core, NULL);
    if (!core) { errno = ESTALE; return 0; }
    pthread_mutex_lock(core->state_lock);
    int64_t now_ns = owned_now_ns();
    int64_t now_ms = now_ns >= 0 ? now_ns / 1000000 : -1;
    int due_term = cancel_requested || (core->execution_deadline_ns > 0 &&
        now_ns >= core->execution_deadline_ns);
    if (cancel_requested) owned_arm_unlimited_cleanup(core, now_ns, 1);
    /* wait4 may have succeeded while the bounded poll crossed its deadline.
     * Use the first wait observation, never the later stream drain time.
     * A reaped leader must not be signalled or reported as signalled. */
    if (core->reaped && !cancel_requested && !core->term_attempted &&
            core->execution_deadline_ns > 0 &&
            core->leader_waited_ns >= core->execution_deadline_ns &&
            owner->words[POV4_FAILURE_PHASE] == 0) {
        owner->words[POV4_FAILURE_PHASE] = POV4_FAIL_EXECUTION;
        owner->words[POV4_FAILURE_REASON] = POV4_REASON_EXEC_DEADLINE;
        owner->words[POV4_ERRNO] = ETIMEDOUT;
    }
    if (!core->reaped && due_term && !core->term_attempted) {
        core->term_attempted = 1;
        enum Pov4SignalOutcome signal_outcome =
            pov4_signal_owned_child(core->pid, core->pidfd, SIGTERM, core->group_retire);
        if (signal_outcome == POV4_SIGNAL_SENT) {
            core->identity_revalidated = 1; core->term_sent = 1; core->term_at_ms = now_ms;
        } else if (signal_outcome == POV4_SIGNAL_GONE) {
            pov4_reconcile_gone_child_locked(
                core, core->pid, core->cleanup_deadline_ns);
        } else core->runtime_error = errno ? errno : EIO;
        if (!cancel_requested && owner->words[POV4_FAILURE_PHASE] == 0) {
            owner->words[POV4_FAILURE_PHASE] = POV4_FAIL_EXECUTION;
            owner->words[POV4_FAILURE_REASON] = POV4_REASON_EXEC_DEADLINE;
            owner->words[POV4_ERRNO] = ETIMEDOUT;
        }
    }
    if (!core->reaped && core->kill_deadline_ns > 0 &&
        now_ns >= core->kill_deadline_ns && !core->kill_attempted) {
        core->kill_attempted = 1;
        enum Pov4SignalOutcome signal_outcome =
            pov4_signal_owned_child(core->pid, core->pidfd, SIGKILL, core->group_retire);
        if (signal_outcome == POV4_SIGNAL_SENT) {
            core->identity_revalidated = 1; core->kill_sent = 1;
        } else if (signal_outcome == POV4_SIGNAL_GONE) {
            pov4_reconcile_gone_child_locked(
                core, core->pid, core->cleanup_deadline_ns);
        } else core->runtime_error = errno ? errno : EIO;
    }
    pthread_mutex_unlock(core->state_lock);
    owned_token_release(core);
    if (now_ns < 0) {
        if (!owner->cleanup_only) { errno = EIO; return 0; }
        owner->words[POV4_VALIDITY] &= ~POV4_VALID_CLOCK;
        owner->words[POV4_CLOCK_ID] = 0;
        owner->words[POV4_CLOCK_NOMINAL_RES_NS] = 0;
        owner->words[POV4_CLOCK_EFFECTIVE_RES_NS] = 0;
        owner->words[POV4_CLOCK_CPU_RES_NS] = 0;
    }
    return 1;
}

static SplArray* pov4_drive(Pov4Slot* owner, int64_t wait_ns, int cancel_requested,
                            int freeze, int* terminal_out) {
    if (wait_ns < 0 || wait_ns > POV4_MAX_WAIT_NS) wait_ns = wait_ns < 0 ? 0 : POV4_MAX_WAIT_NS;
    if (!pov4_apply_deadlines(owner, cancel_requested)) return NULL;
    int64_t now = owned_now_ns();
    if (now < 0 && owner->cleanup_only) wait_ns = 0;
    int64_t next = owner->words[POV4_EXECUTION_DEADLINE_NS];
    if (owner->words[POV4_TERM_ATTEMPTED]) next = owner->words[POV4_KILL_DEADLINE_NS];
    if (owner->words[POV4_KILL_ATTEMPTED]) next = owner->words[POV4_CLEANUP_DEADLINE_NS];
    if (next > 0 && now >= 0 && wait_ns > next - now) wait_ns = next > now ? next - now : 0;
    int64_t wait_ms = (wait_ns + 999999) / 1000000;
    uint64_t out_room = owner->stdout_limit - owner->stdout_count;
    uint64_t err_room = owner->stderr_limit - owner->stderr_count;
    uint64_t out_cap = out_room < POV4_MAX_POLL_BYTES ? out_room : POV4_MAX_POLL_BYTES;
    uint64_t err_cap = err_room < POV4_MAX_POLL_BYTES ? err_room : POV4_MAX_POLL_BYTES;
    uint8_t out[POV4_MAX_POLL_BYTES + 1], err[POV4_MAX_POLL_BYTES + 1];
    RtOwnedProcessPollReceiptV2 poll;
    (void)owned_poll_v2_core(owner->core, wait_ms,
        (char*)out, out_cap ? out_cap + 1 : 0,
        (char*)err, err_cap ? err_cap + 1 : 0, &poll);
    (void)pov4_apply_deadlines(owner, cancel_requested);
    if (!pov4_append(owner->stdout_bytes, &owner->stdout_count, owner->stdout_limit,
                     out, poll.stdout_bytes_delivered) ||
        !pov4_append(owner->stderr_bytes, &owner->stderr_count, owner->stderr_limit,
                     err, poll.stderr_bytes_delivered)) return NULL;
    pov4_snapshot(owner, &poll);
    now = owned_now_ns();
    if (!poll.terminal && owner->cleanup_only) {
        owner->words[POV4_STATUS] = POV4_STATUS_CLEANUP_PENDING;
        owner->words[POV4_PHASE] = POV4_PHASE_CLEANUP;
        if (owner->words[POV4_CLEANUP_DEADLINE_NS] > 0 &&
                now >= owner->words[POV4_CLEANUP_DEADLINE_NS] &&
                owner->words[POV4_FAILURE_PHASE] == 0) {
            owner->words[POV4_FAILURE_PHASE] = POV4_FAIL_CLEANUP;
            owner->words[POV4_FAILURE_REASON] = POV4_REASON_CLEANUP_DEADLINE;
            owner->words[POV4_ERRNO] = ETIMEDOUT;
        }
    } else if (!poll.terminal && owner->words[POV4_CLEANUP_DEADLINE_NS] > 0 &&
            now >= owner->words[POV4_CLEANUP_DEADLINE_NS]) {
        owner->words[POV4_STATUS] = POV4_STATUS_CLEANUP_PENDING;
        owner->words[POV4_PHASE] = POV4_PHASE_CLEANUP;
        if (owner->words[POV4_FAILURE_PHASE] == 0) {
            owner->words[POV4_FAILURE_PHASE] = POV4_FAIL_CLEANUP;
            owner->words[POV4_FAILURE_REASON] = POV4_REASON_CLEANUP_DEADLINE;
            owner->words[POV4_ERRNO] = ETIMEDOUT;
        }
    } else if (!poll.terminal && owner->words[POV4_KILL_ATTEMPTED]) {
        owner->words[POV4_PHASE] = POV4_PHASE_KILL;
    } else if (!poll.terminal && owner->words[POV4_TERM_ATTEMPTED]) {
        owner->words[POV4_PHASE] = POV4_PHASE_TERM;
    }
    owner->words[POV4_STDOUT_PAYLOAD_LENGTH] = (int64_t)poll.stdout_bytes_delivered;
    owner->words[POV4_STDERR_PAYLOAD_LENGTH] = (int64_t)poll.stderr_bytes_delivered;
    owner->words[POV4_BINDING_LENGTH] = 0;
    if (terminal_out) *terminal_out = poll.terminal;
    if (freeze) return NULL;
    return pov4_tuple4(out, poll.stdout_bytes_delivered,
        err, poll.stderr_bytes_delivered, NULL, 0, owner->words);
}

static int pov4_snapshot_digest(Pov4Slot* owner) {
    static const uint8_t domain[8] = {'P','O','V','4','F','R','Z',0};
    uint64_t fixed = sizeof(domain) + POV4_DIGEST_BYTES + POV4_WORDS * 8ULL;
    if (owner->stdout_count > SIZE_MAX - fixed ||
        owner->stderr_count > SIZE_MAX - fixed - owner->stdout_count) {
        errno = EOVERFLOW; return 0;
    }
    size_t length = (size_t)(fixed + owner->stdout_count + owner->stderr_count);
    uint8_t* bytes = (uint8_t*)RT_OWNED_HOST_MALLOC(length);
    if (!bytes) { errno = ENOMEM; return 0; }
    size_t offset = 0;
    memcpy(bytes + offset, domain, sizeof(domain)); offset += sizeof(domain);
    memcpy(bytes + offset, owner->request_digest, POV4_DIGEST_BYTES);
    offset += POV4_DIGEST_BYTES;
    for (int i = 0; i < POV4_WORDS; i++) {
        pov4_store_u64_le(bytes + offset, (uint64_t)owner->words[i]); offset += 8;
    }
    if (owner->stdout_count) {
        memcpy(bytes + offset, owner->stdout_bytes, (size_t)owner->stdout_count);
        offset += (size_t)owner->stdout_count;
    }
    if (owner->stderr_count)
        memcpy(bytes + offset, owner->stderr_bytes, (size_t)owner->stderr_count);
    owned_sha256(bytes, length, owner->frozen_digest);
    RT_OWNED_HOST_FREE(bytes); return 1;
}

static SplArray* pov4_freeze_terminal(Pov4Slot* owner) {
    for (unsigned turn = 0; turn < 2U * (RT_OWNED_ABI_MAX_OUTPUT_BYTES /
             POV4_MAX_POLL_BYTES + 2); turn++) {
        RtOwnedProcessPollReceiptV2 poll;
        uint64_t out_room = owner->stdout_limit - owner->stdout_count;
        uint64_t err_room = owner->stderr_limit - owner->stderr_count;
        uint64_t out_cap = out_room < POV4_MAX_POLL_BYTES ? out_room : POV4_MAX_POLL_BYTES;
        uint64_t err_cap = err_room < POV4_MAX_POLL_BYTES ? err_room : POV4_MAX_POLL_BYTES;
        uint8_t out[POV4_MAX_POLL_BYTES + 1], err[POV4_MAX_POLL_BYTES + 1];
        (void)owned_poll_v2_core(owner->core, 0, (char*)out,
            out_cap ? out_cap + 1 : 0, (char*)err,
            err_cap ? err_cap + 1 : 0, &poll);
        if (!pov4_append(owner->stdout_bytes, &owner->stdout_count, owner->stdout_limit,
                         out, poll.stdout_bytes_delivered) ||
            !pov4_append(owner->stderr_bytes, &owner->stderr_count, owner->stderr_limit,
                         err, poll.stderr_bytes_delivered)) return NULL;
        pov4_snapshot(owner, &poll);
        if (poll.terminal &&
            owner->words[POV4_STDOUT_STATE] != POV4_STREAM_OPEN &&
            owner->words[POV4_STDERR_STATE] != POV4_STREAM_OPEN &&
            owner->words[POV4_STDOUT_DELIVERED] == owner->words[POV4_STDOUT_RETAINED] &&
            owner->words[POV4_STDERR_DELIVERED] == owner->words[POV4_STDERR_RETAINED]) break;
        if (!poll.terminal) { errno = EAGAIN; return NULL; }
    }
    if ((owner->words[POV4_STATUS] != POV4_STATUS_TERMINAL &&
         owner->words[POV4_STATUS] != POV4_STATUS_PROVIDER_FAILED) ||
        owner->words[POV4_LEADER_REAPED] != 1 ||
        (!owner->cleanup_only && owner->words[POV4_EXEC_STATE] != POV4_EXEC_CONFIRMED) ||
        owner->words[POV4_STDOUT_STATE] == POV4_STREAM_OPEN ||
        owner->words[POV4_STDERR_STATE] == POV4_STREAM_OPEN ||
        owner->words[POV4_STDOUT_DELIVERED] != (int64_t)owner->stdout_count ||
        owner->words[POV4_STDERR_DELIVERED] != (int64_t)owner->stderr_count) {
        errno = EAGAIN; return NULL;
    }
    if (owner->atomic_input_bound) {
        (void)owned_input_receipt_v3_core(
            owner->core, &owner->atomic_input_receipt);
        const RtOwnedProcessInputReceiptV3* input = &owner->atomic_input_receipt;
        if (input->input_bytes_accepted != owner->atomic_input_len ||
            input->input_bytes_written != owner->atomic_input_len ||
            !input->stdin_closed || !input->terminal || !input->reaped ||
            input->runtime_error != 0 ||
            memcmp(input->input_sha256, owner->atomic_input_digest, 32) != 0) {
            /* Exec was confirmed. Keep the V4 terminal packet decodable;
             * inspection authority additionally requires this V1 receipt. */
            owner->words[POV4_FAILURE_PHASE] = POV4_FAIL_STREAM;
            owner->words[POV4_FAILURE_REASON] = POV4_REASON_PROVIDER;
            owner->words[POV4_ERRNO] = input->runtime_error ? input->runtime_error : EIO;
        }
    }
    int64_t prior_words[POV4_WORDS];
    memcpy(prior_words, owner->words, sizeof(prior_words));
    owner->words[POV4_PACKET_KIND] = owner->cleanup_only
        ? POV4_KIND_CLEANUP_FROZEN : POV4_KIND_FROZEN;
    owner->words[POV4_STATUS] = owner->cleanup_only
        ? POV4_STATUS_PROVIDER_FAILED : POV4_STATUS_TERMINAL;
    owner->words[POV4_PHASE] = POV4_PHASE_FROZEN;
    owner->words[POV4_VALIDITY] |= POV4_VALID_FROZEN;
    owner->words[POV4_STDOUT_PAYLOAD_LENGTH] = (int64_t)owner->stdout_count;
    owner->words[POV4_STDERR_PAYLOAD_LENGTH] = (int64_t)owner->stderr_count;
    owner->words[POV4_BINDING_LENGTH] = POV4_DIGEST_BYTES;
    if (!pov4_snapshot_digest(owner)) {
        memcpy(owner->words, prior_words, sizeof(prior_words));
        return NULL;
    }
    SplArray* tuple = pov4_tuple4(owner->stdout_bytes, owner->stdout_count,
        owner->stderr_bytes, owner->stderr_count, owner->frozen_digest,
        POV4_DIGEST_BYTES, owner->words);
    if (!tuple) {
        memcpy(owner->words, prior_words, sizeof(prior_words));
        return NULL;
    }
    RtOwnedProcessResultV2 result;
#ifdef RT_PROCESS_OBSERVATION_V4_TESTING
    if (owner->reservation_token && pov4_reservation_test_retry_collect > 0) {
        --pov4_reservation_test_retry_collect;
        pov4_tuple4_free(tuple);
        memcpy(owner->words, prior_words, sizeof(prior_words));
        errno = EAGAIN;
        return NULL;
    }
#endif
    int collected = owned_collect_v2_core(owner->core, &result);
    if (!collected && !(result.reaped && result.runtime_error != EAGAIN &&
                         result.runtime_error != EBUSY)) {
        pov4_tuple4_free(tuple);
        owner->words[POV4_PACKET_KIND] = POV4_KIND_POLL;
        owner->words[POV4_PHASE] = POV4_PHASE_TERMINAL;
        owner->words[POV4_VALIDITY] &= ~POV4_VALID_FROZEN;
        owner->words[POV4_STDOUT_PAYLOAD_LENGTH] = 0;
        owner->words[POV4_STDERR_PAYLOAD_LENGTH] = 0;
        owner->words[POV4_BINDING_LENGTH] = 0;
        owner->words[POV4_FAILURE_PHASE] = POV4_FAIL_COLLECTION;
        owner->words[POV4_FAILURE_REASON] = POV4_REASON_PROVIDER;
        owner->words[POV4_ERRNO] = result.runtime_error ? result.runtime_error : EIO;
        return NULL;
    }
    owner->frozen = 1;
    return tuple;
}

static int pov4_abandon_slot_reaped(uint32_t index) {
    if (index >= POV4_SLOTS) return 0;
    Pov4Slot* owner = &pov4_slots[index];
    RtOwnedSlot* core = owned_token_acquire(owner->core, NULL);
    if (core) {
        pthread_mutex_lock(core->state_lock);
        owned_arm_unlimited_cleanup(core, owned_now_ns(), 1);
        owner->words[POV4_KILL_DEADLINE_NS] = core->kill_deadline_ns;
        owner->words[POV4_CLEANUP_DEADLINE_NS] = core->cleanup_deadline_ns;
        core->kill_attempted = 1;
        enum Pov4SignalOutcome signal_outcome =
            pov4_signal_owned_child(core->pid, core->pidfd, SIGKILL, core->group_retire);
        if (signal_outcome == POV4_SIGNAL_SENT)
            core->kill_sent = 1;
        else if (signal_outcome == POV4_SIGNAL_GONE)
            pov4_reconcile_gone_child_locked(
                core, core->pid, core->cleanup_deadline_ns);
        pthread_mutex_unlock(core->state_lock); owned_token_release(core);
    }
    uint8_t out[POV4_MAX_POLL_BYTES + 1], err[POV4_MAX_POLL_BYTES + 1];
    RtOwnedProcessPollReceiptV2 poll;
    for (int turn = 0; turn < 1000; turn++) {
        int64_t now = owned_now_ns();
        int64_t deadline = owner->words[POV4_CLEANUP_DEADLINE_NS];
        int64_t wait_ms = now >= 0 && deadline > now ? 1 : 0;
        (void)owned_poll_v2_core(owner->core, wait_ms, (char*)out, sizeof(out),
            (char*)err, sizeof(err), &poll);
        if (poll.terminal && poll.stdout_bytes_delivered == 0 &&
            poll.stderr_bytes_delivered == 0) break;
        now = owned_now_ns();
        if (now < 0 || deadline < 0 || now >= deadline) break;
    }
    RtOwnedProcessResultV2 result;
    int collected = owned_collect_v2_core(owner->core, &result);
    if (!collected && !(result.reaped && result.runtime_error != EAGAIN &&
                         result.runtime_error != EBUSY)) {
        pthread_mutex_lock(&pov4_slots_lock);
        owner->busy = 0;
        pthread_mutex_unlock(&pov4_slots_lock);
        return 0;
    }
    pthread_mutex_lock(&pov4_slots_lock);
    RT_OWNED_HOST_FREE(owner->stdout_bytes); RT_OWNED_HOST_FREE(owner->stderr_bytes);
    memset(owner, 0, sizeof(*owner));
    pthread_mutex_unlock(&pov4_slots_lock);
    return 1;
}

static void pov4_abandon_unpublished(uint32_t index) {
    if (index >= POV4_SLOTS || pov4_slots[index].reservation_token) return;
    (void)pov4_abandon_slot_reaped(index);
}

SplArray* rt_process_observation_v4_poll_value(SplArray* ticket,
                                                int64_t caller_wait_ns) {
    if(!pov6_origin_if_active())return NULL;
    uint32_t index = 0; Pov4Slot* owner = pov4_acquire_ticket(ticket, &index);
    if (!owner) return pov4_rejected(errno ? errno : ESTALE, POV4_FAIL_WAIT,
        POV4_REASON_BINDING, 0, 0, NULL);
    SplArray* result;
    if (owner->frozen) {
        owner->words[POV4_STDOUT_PAYLOAD_LENGTH] = (int64_t)owner->stdout_count;
        owner->words[POV4_STDERR_PAYLOAD_LENGTH] = (int64_t)owner->stderr_count;
        result = pov4_tuple4(owner->stdout_bytes, owner->stdout_count,
            owner->stderr_bytes, owner->stderr_count, owner->frozen_digest,
            POV4_DIGEST_BYTES, owner->words);
    } else {
        int terminal = 0;
        result = pov4_drive(owner, caller_wait_ns, 0, 0, &terminal);
    }
    pov4_release_busy(index); return result;
}

SplArray* rt_process_observation_v4_cancel_value(SplArray* ticket,
                                                  int64_t caller_wait_ns) {
    if(!pov6_origin_if_active())return NULL;
    uint32_t index = 0; Pov4Slot* owner = pov4_acquire_ticket(ticket, &index);
    if (!owner) return pov4_rejected(errno ? errno : ESTALE, POV4_FAIL_WAIT,
        POV4_REASON_BINDING, 0, 0, NULL);
    int terminal = 0;
    SplArray* result;
    if (owner->frozen) {
        owner->words[POV4_STDOUT_PAYLOAD_LENGTH] = (int64_t)owner->stdout_count;
        owner->words[POV4_STDERR_PAYLOAD_LENGTH] = (int64_t)owner->stderr_count;
        result = pov4_tuple4(owner->stdout_bytes, owner->stdout_count,
            owner->stderr_bytes, owner->stderr_count, owner->frozen_digest,
            POV4_DIGEST_BYTES, owner->words);
    } else result = pov4_drive(owner, caller_wait_ns, 1, 0, &terminal);
    pov4_release_busy(index); return result;
}

SplArray* rt_process_observation_v4_collect_value(SplArray* ticket,
                                                   int64_t caller_wait_ns) {
    if(!pov6_origin_if_active())return NULL;
    uint32_t index = 0; Pov4Slot* owner = pov4_acquire_ticket(ticket, &index);
    if (!owner) return pov4_rejected(errno ? errno : ESTALE, POV4_FAIL_COLLECTION,
        POV4_REASON_BINDING, 0, 0, NULL);
    SplArray* result = NULL;
    if (owner->frozen) {
        owner->words[POV4_STDOUT_PAYLOAD_LENGTH] = (int64_t)owner->stdout_count;
        owner->words[POV4_STDERR_PAYLOAD_LENGTH] = (int64_t)owner->stderr_count;
        result = pov4_tuple4(owner->stdout_bytes, owner->stdout_count,
            owner->stderr_bytes, owner->stderr_count, owner->frozen_digest,
            POV4_DIGEST_BYTES, owner->words);
    } else {
        int terminal = 0;
        (void)pov4_drive(owner, caller_wait_ns, 0, 1, &terminal);
        if (!terminal) {
            owner->words[POV4_STDOUT_PAYLOAD_LENGTH] = 0;
            owner->words[POV4_STDERR_PAYLOAD_LENGTH] = 0;
            result = pov4_tuple4(NULL, 0, NULL, 0, NULL, 0, owner->words);
        }
        else {
            result = pov4_freeze_terminal(owner);
        }
    }
    pov4_release_busy(index); return result;
}

SplArray* rt_process_observation_v4_ack_collect_value(SplArray* ticket,
                                                       SplArray* digest_value) {
    if(!pov6_origin_if_active())return NULL;
    uint32_t index = 0; Pov4Slot* owner = pov4_acquire_ticket(ticket, &index);
    if (!owner) return SIMPLE_RT_NONNULL("rt_process_observation_v4_ack_collect_value",
        pov4_rejected(errno ? errno : ESTALE, POV4_FAIL_ACK, POV4_REASON_BINDING, 0, 0, NULL));
    uint8_t digest[POV4_DIGEST_BYTES];
    int valid = owner->frozen && digest_value &&
        rt_array_bytes_copy_checked((int64_t)(uintptr_t)digest_value,
                                    digest, POV4_DIGEST_BYTES) == POV4_DIGEST_BYTES;
    unsigned different = 0;
    if (valid) for (int i = 0; i < POV4_DIGEST_BYTES; i++)
        different |= (unsigned)(digest[i] ^ owner->frozen_digest[i]);
    if (!valid || different) {
        pov4_release_busy(index);
        return SIMPLE_RT_NONNULL("rt_process_observation_v4_ack_collect_value",
            pov4_rejected(ESTALE, POV4_FAIL_ACK, POV4_REASON_BINDING, 0, 0, NULL));
    }
    int64_t ack[POV4_WORDS]; memcpy(ack, owner->words, sizeof(ack));
    ack[POV4_PACKET_KIND] = owner->cleanup_only
        ? POV4_KIND_CLEANUP_ACK : POV4_KIND_ACK;
    ack[POV4_PHASE] = POV4_PHASE_ACK;
    ack[POV4_STDOUT_PAYLOAD_LENGTH] = 0;
    ack[POV4_STDERR_PAYLOAD_LENGTH] = 0;
    ack[POV4_BINDING_LENGTH] = POV4_DIGEST_BYTES;
    SplArray* result = pov4_tuple4(NULL, 0, NULL, 0, owner->frozen_digest,
        POV4_DIGEST_BYTES, ack);
    if (!result) pov4_release_busy(index);
    pthread_mutex_lock(&pov4_slots_lock);
    RT_OWNED_HOST_FREE(owner->stdout_bytes); RT_OWNED_HOST_FREE(owner->stderr_bytes);
    memset(owner, 0, sizeof(*owner));
    pthread_mutex_unlock(&pov4_slots_lock);
    /* Allocation failure is the only way pov4_tuple4 yields NULL: abort, never NULL. */
    return SIMPLE_RT_NONNULL("rt_process_observation_v4_ack_collect_value", result);
}

SplArray* rt_process_observation_v4_capabilities_value(void) {
#ifdef __linux__
    /* ProcessGroup retirement only when the /proc group scan works here. */
    const int64_t linux_capabilities = POV4_CAPABILITIES |
        (owned_linux_group_retire_available() ? POV4_CAP_PROCESS_GROUP_RETIRE : 0);
    const int64_t values[8] = {POV4_VERSION_VALUE, 8, 1, linux_capabilities,
        POV4_SLOTS, RT_OWNED_ABI_MAX_OUTPUT_BYTES, POV4_MAX_WAIT_NS, 0};
#elif defined(RT_OWNED_DARWIN_V4)
    const int64_t values[8] = {POV4_VERSION_VALUE, 8, 1, POV4_DARWIN_CAPABILITIES,
        POV4_SLOTS, RT_OWNED_ABI_MAX_OUTPUT_BYTES, POV4_MAX_WAIT_NS, 0};
#else
    const int64_t values[8] = {POV4_VERSION_VALUE, 8, 0, 0, 0, 0, 0, ENOTSUP};
#endif
    return SIMPLE_RT_NONNULL("rt_process_observation_v4_capabilities_value", owned_adapter_values(values, 8));
}

SplArray* rt_process_observation_v4_start_value(SplArray* binding) {
    int64_t started = owned_now_ns(); Pov4Request request;
    int valid = pov4_request_from_value(binding, &request);
    SplArray* result = pov4_rejected(ENOTSUP, POV4_FAIL_ADMISSION,
        POV4_REASON_PROVIDER, started, valid, valid ? &request : NULL);
    if (valid) pov4_request_free(&request);
    return result;
}

static SplArray* pov4_start_pinned_impl(
    int64_t executable_handle, int64_t cwd_handle, SplArray* binding,
    SplArray* atomic_input, SplArray* expected_input_digest,
    int atomic_input_mode, Pov4Reservation* reservation) {
    int64_t started = owned_now_ns(); Pov4Request request;
    if (started < 0)
        return pov4_rejected(EIO, POV4_FAIL_ADMISSION,
            POV4_REASON_CLOCK, -1, 0, NULL);
    if (!pov4_request_from_value(binding, &request))
        return pov4_rejected(errno ? errno : EPROTO, POV4_FAIL_ADMISSION,
            POV4_REASON_INVALID_SCHEMA, started, 0, NULL);
    if (reservation && memcmp(reservation->request_digest, request.request_digest, 32) != 0) {
        pov4_request_free(&request);
        return pov4_rejected(ESTALE, POV4_FAIL_ADMISSION, POV4_REASON_BINDING,
                            started, 0, NULL);
    }
    if (reservation) {
        request.submission_expires_unix_ms=reservation->submission_expires_unix_ms;
        request.deferred_launch=reservation->deferred_launch;
    }
    if (atomic_input_mode) {
        uint8_t expected_digest[32];
        if (!expected_input_digest ||
            rt_array_bytes_validate((int64_t)(uintptr_t)expected_input_digest) != 32 ||
            rt_array_bytes_copy_checked((int64_t)(uintptr_t)expected_input_digest,
                expected_digest, 32) != 32) {
            SplArray* rejected = pov4_rejected(EINVAL, POV4_FAIL_ADMISSION,
                POV4_REASON_INVALID_REQUEST, started, 1, &request);
            pov4_request_free(&request); return rejected;
        }
        int64_t length = atomic_input ?
            rt_array_bytes_validate((int64_t)(uintptr_t)atomic_input) : -1;
        if (length < 0 || (uint64_t)length > RT_OWNED_PROCESS_MAX_INPUT_BYTES) {
            SplArray* rejected = pov4_rejected(EINVAL, POV4_FAIL_ADMISSION,
                POV4_REASON_INVALID_REQUEST, started, 1, &request);
            pov4_request_free(&request); return rejected;
        }
        if (length > 0) {
            request.atomic_input = (uint8_t*)RT_OWNED_HOST_MALLOC((size_t)length);
            if (!request.atomic_input ||
                rt_array_bytes_copy_checked((int64_t)(uintptr_t)atomic_input,
                    request.atomic_input, length) != length) {
                SplArray* rejected = pov4_rejected(
                    request.atomic_input ? EPROTO : ENOMEM, POV4_FAIL_ADMISSION,
                    POV4_REASON_PROVIDER, started, 1, &request);
                pov4_request_free(&request); return rejected;
            }
        }
        request.atomic_input_len = (uint64_t)length;
        request.atomic_input_bound = 1;
        owned_sha256(request.atomic_input, (size_t)length,
            request.atomic_input_digest);
        if (memcmp(request.atomic_input_digest, expected_digest, 32) != 0) {
            SplArray* rejected = pov4_rejected(EPROTO, POV4_FAIL_ADMISSION,
                POV4_REASON_BINDING, started, 1, &request);
            pov4_request_free(&request); return rejected;
        }
        uint8_t bound[8 + 32 + 8 + 32];
        static const uint8_t domain[8] = {'P','O','V','5','I','N','P',0};
        memcpy(bound, domain, 8);
        memcpy(bound + 8, request.request_digest, 32);
        pov4_store_u64_le(bound + 40, (uint64_t)length);
        memcpy(bound + 48, request.atomic_input_digest, 32);
        owned_sha256(bound, sizeof(bound), request.request_digest);
    }
#ifdef RT_OWNED_DARWIN_V4
    /* Darwin has no memory cap (RLIMIT_AS is not enforced there): only the
     * monitor policy (no enforcement, zero limit) is admitted. */
    if ((request.descendant_policy != POV4_DESCENDANT_LEADER &&
         request.descendant_policy != POV4_DESCENDANT_PROCESS_GROUP) ||
        request.enforcement_kind != POV4_ENFORCEMENT_NONE ||
        request.memory_limit != 0) {
        int memory_unavailable = request.enforcement_kind != POV4_ENFORCEMENT_NONE ||
            request.memory_limit != 0;
#else
    /* ProcessGroup is admitted on Linux exactly when it is advertised. */
#ifdef __linux__
    int group_policy_admitted = request.descendant_policy == POV4_DESCENDANT_PROCESS_GROUP &&
        owned_linux_group_retire_available();
#else
    int group_policy_admitted = 0;
#endif
    if ((request.descendant_policy != POV4_DESCENDANT_LEADER && !group_policy_admitted) ||
        (request.enforcement_kind != POV4_ENFORCEMENT_NONE &&
         request.enforcement_kind != POV4_ENFORCEMENT_RLIMIT_AS)) {
        int memory_unavailable = request.enforcement_kind != POV4_ENFORCEMENT_NONE &&
            request.enforcement_kind != POV4_ENFORCEMENT_RLIMIT_AS;
#endif
        SplArray* rejected = pov4_rejected(ENOTSUP, POV4_FAIL_ADMISSION,
            memory_unavailable ? POV4_REASON_MEMORY : POV4_REASON_PROVIDER,
            started, 1, &request);
        pov4_request_free(&request); return rejected;
    }
    if (executable_handle <= 0 || cwd_handle <= 0 ||
        request.executable_pin_claim != (uint64_t)executable_handle ||
        request.cwd_pin_claim != (uint64_t)cwd_handle) {
        SplArray* rejected = pov4_rejected(ESTALE, POV4_FAIL_ADMISSION,
            POV4_REASON_BINDING, started, 1, &request);
        pov4_request_free(&request); return rejected;
    }
    SplArray* executable_digest = rt_process_pinned_executable_sha256_value(executable_handle);
    uint8_t digest[POV4_DIGEST_BYTES];
    int digest_ok = executable_digest &&
        rt_array_bytes_copy_checked((int64_t)(uintptr_t)executable_digest,
                                    digest, POV4_DIGEST_BYTES) == POV4_DIGEST_BYTES;
    if (executable_digest) rt_array_free(executable_digest);
    int executable_fd = digest_ok ? (int)rt_process_acquire_pinned_executable(executable_handle) : -1;
    int cwd_fd = pov4_acquire_cwd((uint64_t)cwd_handle,
        request.canonical_pinned_directory, request.cwd_digest);
    if (!digest_ok || memcmp(digest, request.executable_digest, POV4_DIGEST_BYTES) != 0 ||
        executable_fd < 0 || cwd_fd < 0) {
        if (executable_fd >= 0) close(executable_fd);
        if (cwd_fd >= 0) close(cwd_fd);
        SplArray* rejected = pov4_rejected(ESTALE, POV4_FAIL_ADMISSION,
            POV4_REASON_BINDING, started, 1, &request);
        pov4_request_free(&request); return rejected;
    }
    int64_t nominal = owned_clock_resolution_ns(CLOCK_MONOTONIC);
    int64_t effective = nominal > POV4_EFFECTIVE_CLOCK_NS ? nominal : POV4_EFFECTIVE_CLOCK_NS;
    if (nominal <= 0 || effective > request.max_clock_resolution_ns ||
        (request.wall_budget_ns == 0 && started > INT64_MAX - 30000000000LL) ||
        started > INT64_MAX - request.wall_budget_ns ||
        started + request.wall_budget_ns > INT64_MAX - request.term_grace_ns ||
        started + request.wall_budget_ns + request.term_grace_ns >
            INT64_MAX - request.cleanup_budget_ns) {
        int saved = nominal <= 0 ? EIO : (effective > request.max_clock_resolution_ns ? ERANGE : EOVERFLOW);
        close(executable_fd); close(cwd_fd);
        SplArray* rejected = pov4_rejected(saved, POV4_FAIL_ADMISSION,
            nominal <= 0 ? POV4_REASON_CLOCK : POV4_REASON_INVALID_REQUEST,
            started, 1, &request);
        pov4_request_free(&request); return rejected;
    }
    int64_t execution_deadline = request.wall_budget_ns == 0 ? 0 : started + request.wall_budget_ns;
    int64_t kill_deadline = execution_deadline == 0 ? 0 : execution_deadline + request.term_grace_ns;
    int64_t cleanup_deadline = execution_deadline == 0 ? 0 : kill_deadline + request.cleanup_budget_ns;
    int64_t prepared = owned_now_ns();
    if (prepared < started || prepared >= (execution_deadline > 0
            ? execution_deadline : started + 30000000000LL)) {
        close(executable_fd); close(cwd_fd);
        SplArray* rejected = pov4_rejected(ETIMEDOUT, POV4_FAIL_EXECUTION,
            POV4_REASON_EXEC_DEADLINE, started, 1, &request);
        pov4_request_free(&request); return rejected;
    }
    uint32_t index = 0;
    if (!pov4_reserve(&index)) {
        close(executable_fd); close(cwd_fd);
        SplArray* rejected = pov4_rejected(EAGAIN, POV4_FAIL_ADMISSION,
            POV4_REASON_PROVIDER, started, 1, &request);
        pov4_request_free(&request); return rejected;
    }
    Pov4Slot* owner = &pov4_slots[index];
    if (reservation) {
        /* Binding is installed before allocations and, critically, before spawn. */
        pthread_mutex_lock(&pov4_slots_lock);
        owner->reservation_token = reservation->token;
        pthread_mutex_unlock(&pov4_slots_lock);
        reservation->owner_index = index;
    }
    owner->atomic_input_bound = atomic_input_mode;
    owner->atomic_input_len = request.atomic_input_len;
    if (atomic_input_mode)
        memcpy(owner->atomic_input_digest, request.atomic_input_digest, 32);
    owner->stdout_limit = request.stdout_limit;
    owner->stderr_limit = request.stderr_limit;
    owner->stdout_bytes = request.stdout_limit ?
        (uint8_t*)RT_OWNED_HOST_MALLOC((size_t)request.stdout_limit) : NULL;
    owner->stderr_bytes = request.stderr_limit ?
        (uint8_t*)RT_OWNED_HOST_MALLOC((size_t)request.stderr_limit) : NULL;
    if ((request.stdout_limit && !owner->stdout_bytes) ||
        (request.stderr_limit && !owner->stderr_bytes)) {
        close(executable_fd); close(cwd_fd);
        RT_OWNED_HOST_FREE(owner->stdout_bytes); RT_OWNED_HOST_FREE(owner->stderr_bytes);
        pthread_mutex_lock(&pov4_slots_lock);
        memset(owner, 0, sizeof(*owner));
        pthread_mutex_unlock(&pov4_slots_lock);
        SplArray* rejected = pov4_rejected(ENOMEM, POV4_FAIL_ADMISSION,
            POV4_REASON_PROVIDER, started, 1, &request);
        pov4_request_free(&request); return rejected;
    }
    uint64_t request_high=0, request_low=0, ticket_high=0, ticket_low=0;
    if (!pov4_mint_positive(&request_high) || !pov4_mint_positive(&request_low) ||
        !pov4_mint_positive(&ticket_high) || !pov4_mint_positive(&ticket_low)) {
        close(executable_fd); close(cwd_fd);
        RT_OWNED_HOST_FREE(owner->stdout_bytes); RT_OWNED_HOST_FREE(owner->stderr_bytes);
        pthread_mutex_lock(&pov4_slots_lock);
        memset(owner, 0, sizeof(*owner));
        pthread_mutex_unlock(&pov4_slots_lock);
        SplArray* rejected = pov4_rejected(EAGAIN, POV4_FAIL_ADMISSION,
            POV4_REASON_PROVIDER, started, 1, &request);
        pov4_request_free(&request); return rejected;
    }
    int64_t placeholder[POV4_WORDS];
    pov4_words_base(placeholder, POV4_KIND_POLL, POV4_STATUS_REJECTED, started, prepared);
    SplArray* start_result=pov4_tuple4(NULL,0,NULL,0,NULL,0,placeholder);
    if(!start_result){
        close(executable_fd); close(cwd_fd);
        RT_OWNED_HOST_FREE(owner->stdout_bytes); RT_OWNED_HOST_FREE(owner->stderr_bytes);
        pthread_mutex_lock(&pov4_slots_lock);
        memset(owner, 0, sizeof(*owner));
        pthread_mutex_unlock(&pov4_slots_lock);
        pov4_request_free(&request); return NULL;
    }
    int exec_error=0;
    int exec_failure_class=RT_OWNED_EXEC_FAILURE_PROVIDER_V4;
    enum Pov4StartOutcome outcome=pov4_start_exact(executable_fd,cwd_fd,&request,
        started,prepared,execution_deadline,kill_deadline,cleanup_deadline,
        &owner->core,&exec_error,&exec_failure_class);
    if(outcome==POV4_START_NO_CHILD){
        if (reservation) reservation->submission_admission_error=request.submission_admission_error;
        int saved=errno?errno:EIO; pov4_tuple4_free(start_result);
        RT_OWNED_HOST_FREE(owner->stdout_bytes); RT_OWNED_HOST_FREE(owner->stderr_bytes);
        pthread_mutex_lock(&pov4_slots_lock); memset(owner,0,sizeof(*owner));
        pthread_mutex_unlock(&pov4_slots_lock);
        SplArray* rejected=pov4_rejected(saved,POV4_FAIL_ADMISSION,
            POV4_REASON_PROVIDER,started,1,&request);
        pov4_request_free(&request); return rejected;
    }
    if (reservation) reservation->state = outcome==POV6_START_PENDING?6:4;
    RtOwnedSlot* core = owned_token_acquire(owner->core, NULL);
    int64_t process_started=core?core->process_started_ns:-1;
    int64_t exec_confirmed=core?core->exec_confirmed_ns:-1;
    int64_t child_pid=core?core->pid:0;
    if(core) owned_token_release(core);
    memcpy(owner->request_digest, request.request_digest, POV4_DIGEST_BYTES);
    pov4_words_base(owner->words, POV4_KIND_POLL,
        outcome==POV6_START_PENDING?0:(outcome==POV4_START_CONFIRMED?POV4_STATUS_RUNNING:POV4_STATUS_CLEANUP_PENDING),
        started, prepared);
    owner->words[POV4_REQUEST_ID_HIGH]=(int64_t)request_high;
    owner->words[POV4_REQUEST_ID_LOW]=(int64_t)request_low;
    owner->words[POV4_TICKET_HIGH]=(int64_t)ticket_high;
    owner->words[POV4_TICKET_LOW]=(int64_t)ticket_low;
    owner->words[POV4_VALIDITY]=POV4_VALID_REQUEST|POV4_VALID_CLOCK;
    owner->words[POV4_EXEC_STATE]=outcome==POV4_START_CONFIRMED
        ? POV4_EXEC_CONFIRMED
        : (exec_failure_class==RT_OWNED_EXEC_FAILURE_CHILD_V4
            ? POV4_EXEC_FAILED : POV4_EXEC_PENDING);
    owner->words[POV4_PID] = child_pid;
    owner->words[POV4_PROCESS_STARTED_NS]=process_started;
    owner->words[POV4_EXEC_CONFIRMED_NS]=exec_confirmed;
    owner->words[POV4_EXECUTION_DEADLINE_NS]=execution_deadline;
    owner->words[POV4_KILL_DEADLINE_NS]=kill_deadline;
    owner->words[POV4_CLEANUP_DEADLINE_NS]=cleanup_deadline;
    owner->words[POV4_CLOCK_ID]=POV4_CLOCK_MONOTONIC;
    owner->words[POV4_CLOCK_NOMINAL_RES_NS]=nominal;
    owner->words[POV4_CLOCK_EFFECTIVE_RES_NS]=effective;
    owner->words[POV4_CLOCK_CPU_RES_NS]=1000;
    owner->words[POV4_ENFORCEMENT_KIND]=request.enforcement_kind;
    owner->words[POV4_MEMORY_LIMIT_BYTES]=(int64_t)request.memory_limit;
    owner->words[POV4_STDOUT_STATE]=POV4_STREAM_OPEN;
    owner->words[POV4_STDERR_STATE]=POV4_STREAM_OPEN;
    if(outcome==POV4_START_CONFIRMED) owner->words[POV4_VALIDITY]|=POV4_VALID_EXEC;
    else if(outcome!=POV6_START_PENDING) {
        owner->cleanup_only=1;
        owner->words[POV4_PHASE]=POV4_PHASE_CLEANUP;
        owner->words[POV4_EXEC_ERRNO]=
            exec_failure_class==RT_OWNED_EXEC_FAILURE_CHILD_V4
                ? (exec_error?exec_error:EIO) : 0;
        owner->words[POV4_FAILURE_PHASE]=POV4_FAIL_EXECUTION;
        owner->words[POV4_FAILURE_REASON]=
            exec_failure_class==RT_OWNED_EXEC_FAILURE_CHILD_V4
                ? POV4_REASON_EXEC
                : (exec_failure_class==RT_OWNED_EXEC_FAILURE_DEADLINE_V4
                    ? POV4_REASON_EXEC_DEADLINE
                    : (exec_failure_class==RT_OWNED_EXEC_FAILURE_CLOCK_V4
                        ? POV4_REASON_CLOCK : POV4_REASON_PROVIDER));
        owner->words[POV4_ERRNO]=exec_error?exec_error:EIO;
        if (exec_failure_class == RT_OWNED_EXEC_FAILURE_CLOCK_V4) {
            owner->words[POV4_VALIDITY] &= ~POV4_VALID_CLOCK;
            owner->words[POV4_CLOCK_ID] = 0;
            owner->words[POV4_CLOCK_NOMINAL_RES_NS] = 0;
            owner->words[POV4_CLOCK_EFFECTIVE_RES_NS] = 0;
            owner->words[POV4_CLOCK_CPU_RES_NS] = 0;
        }
        pov4_snapshot(owner,NULL);
    }
    pthread_mutex_lock(&pov4_slots_lock);
    owner->request_high=request_high; owner->request_low=request_low;
    owner->ticket_high=ticket_high; owner->ticket_low=ticket_low;
    owner->busy=0;
    pthread_mutex_unlock(&pov4_slots_lock);
    if(outcome==POV6_START_PENDING) {
        /* State 6 owns a real child, but has NO V4 observation grammar yet. */
        pov4_tuple4_free(start_result);pov4_request_free(&request);return NULL;
    }
    if(!pov4_tuple4_replace_words(start_result,owner->words)) {
        pov4_tuple4_free(start_result); start_result=NULL;
    }
#ifdef RT_PROCESS_OBSERVATION_V4_TESTING
    if (reservation && start_result && pov4_reservation_test_drop_start > 0) {
        --pov4_reservation_test_drop_start;
        pov4_tuple4_free(start_result);
        start_result = NULL;
    }
#endif
    pov4_request_free(&request);
    if (!start_result && !reservation) pov4_abandon_unpublished(index);
    return start_result;
}

SplArray* rt_process_observation_v4_start_pinned_value(
    int64_t executable_handle, int64_t cwd_handle, SplArray* binding) {
    return pov4_start_pinned_impl(executable_handle, cwd_handle,
        binding, NULL, NULL, 0, NULL);
}

SplArray* rt_process_inspection_v1_start_pinned_value(
    int64_t executable_handle, int64_t cwd_handle, SplArray* binding,
    SplArray* atomic_input, SplArray* expected_input_digest) {
#ifdef RT_OWNED_DARWIN_V4
    /* Inspection V1 (atomic stdin) is not part of the approved Darwin scope. */
    (void)executable_handle; (void)cwd_handle; (void)binding;
    (void)atomic_input; (void)expected_input_digest;
    return pov4_rejected(ENOTSUP, POV4_FAIL_ADMISSION, POV4_REASON_PROVIDER,
                         owned_now_ns(), 0, NULL);
#endif
    return pov4_start_pinned_impl(
        executable_handle, cwd_handle, binding, atomic_input,
        expected_input_digest, 1, NULL);
}

#include "runtime_process_observation_reserved_v4_impl.h"
int64_t rt_process_observation_v6_reserved_start_deferred_admitted_value(
        int64_t token,int64_t executable,int64_t cwd,SplArray* binding,int64_t expiry) {
    return pov6_start_deferred_admitted_impl(token,executable,cwd,binding,expiry);
}
int64_t rt_process_observation_v6_reserved_poll_launch_value(int64_t token,int64_t retire) {
    if(retire!=0&&retire!=1)return -EINVAL;
    return pov6_poll_launch_impl(token,(int)retire);
}


/* This companion fact is issued only while the same opaque V4 ticket remains
 * live. Its request digest includes the V4 binding and copied input digest. */
SplArray* rt_process_inspection_v1_input_receipt_value(SplArray* ticket) {
    int64_t values[75] = {1};
#ifdef RT_OWNED_DARWIN_V4
    (void)ticket; values[10] = ENOTSUP;
    return SIMPLE_RT_NONNULL("rt_process_inspection_v1_input_receipt_value", owned_adapter_values(values, 75));
#endif
    uint32_t index = 0;
    Pov4Slot* owner = pov4_acquire_ticket(ticket, &index);
    if (!owner) { values[10] = errno ? errno : ESTALE; return SIMPLE_RT_NONNULL("rt_process_inspection_v1_input_receipt_value", owned_adapter_values(values, 75)); }
    if (!owner->atomic_input_bound) {
        values[10] = EPROTO;
        pov4_release_busy(index); return SIMPLE_RT_NONNULL("rt_process_inspection_v1_input_receipt_value", owned_adapter_values(values, 75));
    }
    RtOwnedProcessInputReceiptV3 receipt = owner->atomic_input_receipt;
    if (!owner->frozen)
        (void)owned_input_receipt_v3_core(owner->core, &receipt);
    values[1] = (int64_t)owner->request_high;
    values[2] = (int64_t)owner->request_low;
    values[3] = (int64_t)owner->ticket_high;
    values[4] = (int64_t)owner->ticket_low;
    values[5] = (int64_t)receipt.input_bytes_accepted;
    values[6] = (int64_t)receipt.input_bytes_written;
    values[7] = receipt.stdin_closed;
    values[8] = receipt.terminal;
    values[9] = receipt.reaped;
    values[10] = receipt.runtime_error;
    for (int i = 0; i < 32; i++) {
        values[11 + i] = receipt.input_sha256[i];
        values[43 + i] = owner->request_digest[i];
    }
    pov4_release_busy(index);
    return SIMPLE_RT_NONNULL("rt_process_inspection_v1_input_receipt_value", owned_adapter_values(values, 75));
}

#if defined(__linux__) || defined(RT_OWNED_DARWIN_V4)
/* Clamp each requested rlimit to the current hard limit so non-privileged
 * callers never fail with EPERM when requesting a larger cap. */
static int owned_posix_apply_rlimit(int resource, uint64_t requested) {
    struct rlimit cur;
    if (getrlimit(resource, &cur) != 0) return -1;
    rlim_t req = (rlim_t)requested;
    if ((uint64_t)req != requested || req > RLIM_INFINITY) req = RLIM_INFINITY;
    if (cur.rlim_max != RLIM_INFINITY && req > cur.rlim_max) {
        req = cur.rlim_max;
    }
    struct rlimit rl;
    rl.rlim_cur = req;
    rl.rlim_max = req;
    return setrlimit(resource, &rl);
}
#endif

static bool owned_run_bounded_v2_impl(const char* cmd, const char* const* argv,
                                      int64_t timeout_ms, uint64_t max_output_bytes,
                                      const RtOwnedProcessLimitsV2* limits,
                                      char* out, uint64_t out_cap,
                                      char* err, uint64_t err_cap,
                                      RtOwnedProcessReceipt* receipt,
                                      RtOwnedProcessObservationV2* obs_v2) {
    rt_owned_v2_has_last_observation = 0;
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt));
    if (obs_v2) {
        memset(obs_v2, 0, sizeof(*obs_v2));
        obs_v2->version = RT_OWNED_PROCESS_OBSERVATION_V2_VERSION;
    }
    receipt->version = RT_OWNED_PROCESS_RECEIPT_VERSION;
    receipt->exit_code = -1;
    if (!cmd || !argv || timeout_ms < 0 ||
        (out_cap && !out) || (err_cap && !err) ||
        (limits && (limits->version != RT_OWNED_PROCESS_LIMITS_VERSION ||
                    limits->max_process_memory_bytes < 0 ||
                    limits->max_job_memory_bytes < 0 ||
                    limits->max_active_processes < 0 ||
                    limits->max_cpu_ms < 0 ||
                    limits->max_fds < 0 ||
                    limits->cancel_after_ms < 0))) {
        receipt->runtime_error = EINVAL;
        if (obs_v2) {
            obs_v2->runtime_error = EINVAL;
            rt_owned_v2_store_last(obs_v2);
        }
        return false;
    }
    if (out_cap) out[0] = '\0';
    if (err_cap) err[0] = '\0';
#if !defined(__linux__) && !defined(RT_OWNED_DARWIN_V4)
    (void)max_output_bytes; (void)limits;
    receipt->runtime_error = ENOTSUP;
    if (obs_v2) {
        obs_v2->runtime_error = ENOTSUP;
        rt_owned_v2_store_last(obs_v2);
    }
    return false;
#else
    RtOwnedCleanup cleanup = {0, 0, 0, 0, -1, -1, -1, 0, 0};
    RtOwnedStreamCapture out_cap_state, err_cap_state;
    owned_capture_init(&out_cap_state, out, out_cap, max_output_bytes);
    owned_capture_init(&err_cap_state, err, err_cap, max_output_bytes);
    struct rusage child_usage;
    memset(&child_usage, 0, sizeof(child_usage));
    volatile int child_usage_available = 0;
    uint64_t applied_limits_mask = 0;
    uint64_t limit_violations = 0;
    int64_t cancel_after_ms = limits ? limits->cancel_after_ms : 0;
#ifndef RT_OWNED_DARWIN_V4
    int64_t posix_mem_limit = 0;
#endif
    if (limits) {
#ifndef RT_OWNED_DARWIN_V4
        posix_mem_limit = limits->max_job_memory_bytes > 0
            ? limits->max_job_memory_bytes : limits->max_process_memory_bytes;
        if (posix_mem_limit > 0) applied_limits_mask |= RT_PROCESS_APPLIED_LIMIT_PROCESS_MEMORY;
#endif
        if (limits->max_cpu_ms > 0) applied_limits_mask |= RT_PROCESS_APPLIED_LIMIT_CPU_TIME;
        if (limits->max_fds > 0) applied_limits_mask |= RT_PROCESS_APPLIED_LIMIT_FDS;
#ifdef RLIMIT_NPROC
        if (limits->max_active_processes > 0) applied_limits_mask |= RT_PROCESS_APPLIED_LIMIT_ACTIVE_PROCESS;
#endif
    }
    int old_cancel_state = 0;
    (void)pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &old_cancel_state);
    if (!owned_reserve(&cleanup.slot, &cleanup.generation)) {
        receipt->runtime_error = EAGAIN;
        if (obs_v2) {
            obs_v2->runtime_error = EAGAIN;
            rt_owned_v2_store_last(obs_v2);
        }
        (void)pthread_setcancelstate(old_cancel_state, NULL);
        return false;
    }
    cleanup.reserved = 1;
    receipt->slot = cleanup.slot; receipt->generation = cleanup.generation;
    pthread_cleanup_push(owned_cleanup, &cleanup);

    int out_pipe[2] = {-1, -1}, err_pipe[2] = {-1, -1};
    if (pipe(out_pipe) != 0 || pipe(err_pipe) != 0) {
        receipt->runtime_error = errno;
        if (out_pipe[0] >= 0) { close(out_pipe[0]); close(out_pipe[1]); }
        if (err_pipe[0] >= 0) { close(err_pipe[0]); close(err_pipe[1]); }
        goto done;
    }
    char** child_envp = owned_posix_filter_stack_marker_env(owned_posix_environ_slot());
    if (!child_envp) {
        receipt->runtime_error = errno ? errno : ENOMEM;
        close(out_pipe[0]); close(out_pipe[1]);
        close(err_pipe[0]); close(err_pipe[1]);
        goto done;
    }
    pid_t pid = fork();
    if (pid == 0) {
        (void)setpgid(0, 0);
        close(out_pipe[0]); close(err_pipe[0]);
        if (dup2(out_pipe[1], STDOUT_FILENO) < 0 || dup2(err_pipe[1], STDERR_FILENO) < 0) _exit(126);
        close(out_pipe[1]); close(err_pipe[1]);
        if (limits) {
#ifndef RT_OWNED_DARWIN_V4
            if (posix_mem_limit > 0 && owned_posix_apply_rlimit(RLIMIT_AS, (uint64_t)posix_mem_limit) != 0) _exit(125);
#endif
            if (limits->max_cpu_ms > 0) {
                uint64_t cpu_ms = (uint64_t)limits->max_cpu_ms;
                uint64_t secs = cpu_ms / 1000ULL + ((cpu_ms % 1000ULL) ? 1ULL : 0ULL);
                if (owned_posix_apply_rlimit(RLIMIT_CPU, secs) != 0) _exit(125);
            }
            if (limits->max_fds > 0 && owned_posix_apply_rlimit(RLIMIT_NOFILE, (uint64_t)limits->max_fds) != 0) _exit(125);
#ifdef RLIMIT_NPROC
            if (limits->max_active_processes > 0 && owned_posix_apply_rlimit(RLIMIT_NPROC, (uint64_t)limits->max_active_processes) != 0) _exit(125);
#endif
        }
        owned_posix_set_child_environ(child_envp);
        execvp(cmd, (char* const*)argv);
        _exit(127);
    }
    int fork_errno = pid < 0 ? errno : 0;
    RT_OWNED_HOST_FREE(child_envp);
    close(out_pipe[1]); close(err_pipe[1]);
    cleanup.out_fd = out_pipe[0]; cleanup.err_fd = err_pipe[0];
    if (pid < 0) { receipt->runtime_error = fork_errno ? fork_errno : EAGAIN; goto done; }
    cleanup.pid = pid; cleanup.pgid = pid;

    if (setpgid(pid, pid) != 0 && errno != EACCES && errno != EEXIST) {
        receipt->runtime_error = errno; goto done;
    }
    pid_t actual_pgid = getpgid(pid);
    if (actual_pgid != pid) { receipt->runtime_error = actual_pgid < 0 ? errno : EPERM; goto done; }
#ifdef __linux__
    cleanup.pidfd = owned_pidfd_open(pid);
    if (cleanup.pidfd < 0) { receipt->runtime_error = errno ? errno : ENOTSUP; goto done; }
#else
    cleanup.pidfd = -1;
#endif
    uint64_t identity = owned_start_identity(pid);
    if (identity == 0) { receipt->runtime_error = ESRCH; goto done; }
    if (!owned_set_nonblocking(cleanup.out_fd) || !owned_set_nonblocking(cleanup.err_fd)) {
        receipt->runtime_error = errno ? errno : EIO; goto done;
    }

    pthread_mutex_lock(&rt_owned_lock);
    rt_owned_slots[cleanup.slot].pid = pid;
    rt_owned_slots[cleanup.slot].pgid = pid;
    rt_owned_slots[cleanup.slot].pidfd = cleanup.pidfd;
    rt_owned_slots[cleanup.slot].start_identity = identity;
    pthread_mutex_unlock(&rt_owned_lock);
    receipt->pid = pid; receipt->process_group_id = pid; receipt->start_identity = identity;

    /* From publication onward every cancellation point is protected by the
     * cleanup handler, which kills/reaps the group and releases the slot. */
    (void)pthread_setcancelstate(old_cancel_state, NULL);

    int child_done = 0, status = 0;
    int64_t started = owned_now_ms(), term_at = -1, drain_deadline = -1;
    int64_t next_tree_sample_ms = started;
    if (started < 0) { receipt->runtime_error = errno ? errno : EIO; goto done; }
    while (!child_done || out_cap_state.open || err_cap_state.open) {
        int64_t now = owned_now_ms();
        if (now < 0) { receipt->runtime_error = errno ? errno : EIO; break; }
        if (obs_v2 && !child_done && now >= next_tree_sample_ms) {
            RtOwnedTreeSample sample = owned_sample_process_group(pid);
            if (sample.pids > 0) {
                obs_v2->evidence_flags |= RT_PROCESS_EVIDENCE_SAMPLED_TREE;
                if (sample.charge_bytes > obs_v2->peak_tree_charge_bytes)
                    obs_v2->peak_tree_charge_bytes = sample.charge_bytes;
                if (sample.io_read_bytes > obs_v2->io_read_bytes)
                    obs_v2->io_read_bytes = sample.io_read_bytes;
                if (sample.io_write_bytes > obs_v2->io_write_bytes)
                    obs_v2->io_write_bytes = sample.io_write_bytes;
                if (sample.pids > obs_v2->pids_peak)
                    obs_v2->pids_peak = sample.pids;
                if (sample.pids > obs_v2->total_processes)
                    obs_v2->total_processes = sample.pids;
            }
            next_tree_sample_ms = now + 50;
        }
        if (child_done && drain_deadline >= 0 && now >= drain_deadline) {
            if (out_cap_state.open) { close(cleanup.out_fd); cleanup.out_fd = -1; out_cap_state.open = 0; }
            if (err_cap_state.open) { close(cleanup.err_fd); cleanup.err_fd = -1; err_cap_state.open = 0; }
            break;
        }
        struct pollfd pfds[2]; nfds_t count = 0;
        int out_index = -1, err_index = -1;
        if (out_cap_state.open) { out_index = (int)count; pfds[count++] = (struct pollfd){cleanup.out_fd, POLLIN | POLLHUP | POLLERR, 0}; }
        if (err_cap_state.open) { err_index = (int)count; pfds[count++] = (struct pollfd){cleanup.err_fd, POLLIN | POLLHUP | POLLERR, 0}; }
        int poll_ms = 10;
        if (child_done && drain_deadline - now < poll_ms) poll_ms = (int)(drain_deadline - now);
        int poll_rc;
        do poll_rc = poll(pfds, count, poll_ms); while (poll_rc < 0 && errno == EINTR);
        if (poll_rc < 0) { receipt->runtime_error = errno; break; }
        if (out_index >= 0 && (pfds[out_index].revents & (POLLIN | POLLHUP | POLLERR)))
            owned_capture(cleanup.out_fd, &out_cap_state);
        if (!out_cap_state.open) cleanup.out_fd = -1;
        if (err_index >= 0 && (pfds[err_index].revents & (POLLIN | POLLHUP | POLLERR)))
            owned_capture(cleanup.err_fd, &err_cap_state);
        if (!err_cap_state.open) cleanup.err_fd = -1;

        if (!child_done) {
            siginfo_t info;
            memset(&info, 0, sizeof(info));
            int wait_rc;
            do wait_rc = waitid(P_PID, (id_t)pid, &info, WEXITED | WNOHANG | WNOWAIT);
            while (wait_rc < 0 && errno == EINTR);
            if (wait_rc == 0 && info.si_pid == pid) {
                /* Keep the leader unreaped while terminating descendants: the
                 * retained child pins pgid against reuse. */
                if (!owned_signal_group_pinned(pid, pid, cleanup.pidfd, SIGKILL)) {
                    receipt->runtime_error = ESTALE;
                    break;
                }
                pid_t waited;
                do waited = wait4(pid, &status, 0, &child_usage); while (waited < 0 && errno == EINTR);
                if (waited != pid) { receipt->runtime_error = errno ? errno : ECHILD; break; }
                child_usage_available = 1;
                child_done = 1; cleanup.reaped = 1; receipt->reaped = 1;
                drain_deadline = owned_add_sat((uint64_t)owned_now_ms(), RT_OWNED_POST_REAP_DRAIN_MS);
            } else if (wait_rc < 0) {
                receipt->runtime_error = errno; break;
            }
        }
        now = owned_now_ms();
        int cancel_requested = 0;
        pthread_mutex_lock(&rt_owned_lock);
        if (cleanup.slot < RT_OWNED_PROCESS_SLOTS &&
            rt_owned_slots[cleanup.slot].generation == cleanup.generation)
            cancel_requested = rt_owned_slots[cleanup.slot].cancel_requested;
        pthread_mutex_unlock(&rt_owned_lock);
        int supervisor_cancel = cancel_requested || (cancel_after_ms > 0 && now - started >= cancel_after_ms);
        if (!child_done && (supervisor_cancel || (timeout_ms > 0 && now - started >= timeout_ms)) && !receipt->term_sent) {
            receipt->timed_out = supervisor_cancel ? 0 : 1;
            if (supervisor_cancel) limit_violations |= RT_PROCESS_LIMIT_VIOLATION_EXTERNAL_CANCEL;
            else limit_violations |= RT_PROCESS_LIMIT_VIOLATION_WALL_TIMEOUT;
#ifdef __linux__
            receipt->identity_revalidated = owned_pidfd_live(cleanup.pidfd) && getpgid(pid) == pid;
#else
            receipt->identity_revalidated = getpgid(pid) == pid && owned_start_identity(pid) == identity;
#endif
            if (!receipt->identity_revalidated || !owned_signal_group(pid, pid, cleanup.pidfd, SIGTERM)) {
                receipt->runtime_error = ESTALE; break;
            }
            receipt->term_sent = 1; term_at = now;
        }
        if (!child_done && receipt->term_sent && now - term_at >= RT_OWNED_TERM_GRACE_MS && !receipt->kill_sent) {
            if (!owned_signal_group(pid, pid, cleanup.pidfd, SIGKILL)) { receipt->runtime_error = ESTALE; break; }
            receipt->kill_sent = 1;
        }
    }

    if (!cleanup.reaped) {
        (void)owned_signal_group(pid, pid, cleanup.pidfd, SIGKILL);
        pid_t waited;
        do waited = wait4(pid, &status, 0, &child_usage); while (waited < 0 && errno == EINTR);
        if (waited == pid) { cleanup.reaped = 1; receipt->reaped = 1; child_usage_available = 1; }
        else if (receipt->runtime_error == 0) receipt->runtime_error = errno ? errno : ECHILD;
    }
    if (receipt->reaped) {
        if (WIFEXITED(status)) receipt->exit_code = WEXITSTATUS(status);
        else if (WIFSIGNALED(status)) {
            int sig = WTERMSIG(status);
            receipt->exit_code = 128 + sig;
#ifdef SIGXCPU
            if (sig == SIGXCPU) limit_violations |= RT_PROCESS_LIMIT_VIOLATION_CPU_TIME;
#endif
            if (!receipt->timed_out && !(limit_violations & RT_PROCESS_LIMIT_VIOLATION_EXTERNAL_CANCEL))
                limit_violations |= RT_PROCESS_LIMIT_VIOLATION_ABNORMAL_EXIT;
        }
    }
    if (obs_v2 && child_usage_available) {
        obs_v2->evidence_flags |= RT_PROCESS_EVIDENCE_DIRECT_CHILD_RUSAGE;
        obs_v2->user_cpu_ms = owned_timeval_ms(child_usage.ru_utime);
        obs_v2->system_cpu_ms = owned_timeval_ms(child_usage.ru_stime);
        obs_v2->peak_direct_child_rss_bytes = owned_direct_child_rss_bytes(&child_usage);
    }
    if (obs_v2 && receipt->reaped && WIFSIGNALED(status)) {
        obs_v2->termination_signal = WTERMSIG(status);
    }

done:
    /* Prevent cancellation between manual cleanup and popping its handler. */
    (void)pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL);
    owned_capture_finish(&out_cap_state, &receipt->stdout_bytes_seen,
                         &receipt->stdout_bytes_kept, &receipt->stdout_truncated);
    owned_capture_finish(&err_cap_state, &receipt->stderr_bytes_seen,
                         &receipt->stderr_bytes_kept, &receipt->stderr_truncated);
    owned_cleanup(&cleanup);
    if (obs_v2) {
        obs_v2->runtime_error = receipt->runtime_error;
        obs_v2->limit_violations = limit_violations;
        obs_v2->applied_limits_mask = applied_limits_mask;
        rt_owned_v2_store_last(obs_v2);
    }
    pthread_cleanup_pop(0);
    (void)pthread_setcancelstate(old_cancel_state, NULL);
    if (old_cancel_state == PTHREAD_CANCEL_ENABLE) pthread_testcancel();
    return receipt->runtime_error == 0;
#endif
}

bool rt_process_run_owned_bounded(const char* cmd, const char* const* argv,
                                  int64_t timeout_ms, uint64_t max_output_bytes,
                                  char* out, uint64_t out_cap,
                                  char* err, uint64_t err_cap,
                                  RtOwnedProcessReceipt* receipt) {
    return owned_run_bounded_v2_impl(cmd, argv, timeout_ms, max_output_bytes, NULL,
                                     out, out_cap, err, err_cap, receipt, NULL);
}

bool rt_process_run_owned_contained_bounded_v2(const char* cmd, const char* const* argv,
                                               int64_t timeout_ms, uint64_t max_output_bytes,
                                               const RtOwnedProcessLimitsV2* limits,
                                               char* out, uint64_t out_cap,
                                               char* err, uint64_t err_cap,
                                               RtOwnedProcessReceipt* receipt,
                                               RtOwnedProcessObservationV2* observation) {
    RtOwnedProcessLimitsV2 pending;
    const RtOwnedProcessLimitsV2* effective_limits = limits;
    if (!effective_limits && rt_owned_v2_take_pending_limits(&pending)) {
        effective_limits = &pending;
    }
    if (!observation) {
        rt_owned_v2_has_last_observation = 0;
        return false;
    }
    return owned_run_bounded_v2_impl(cmd, argv, timeout_ms, max_output_bytes, effective_limits,
                                     out, out_cap, err, err_cap, receipt, observation);
}

bool rt_process_run_owned_observed_bounded(const char* cmd, const char* const* argv,
                                           int64_t timeout_ms, uint64_t max_output_bytes,
                                           char* out, uint64_t out_cap,
                                           char* err, uint64_t err_cap,
                                           RtOwnedProcessReceipt* receipt,
                                           RtOwnedProcessObservationV1* observation) {
    RtOwnedProcessLimitsV2 pending;
    int has_pending = rt_owned_v2_take_pending_limits(&pending);
    if (!observation) {
        rt_owned_v2_has_last_observation = 0;
        return false;
    }
    RtOwnedProcessObservationV2 obs_v2;
    bool ok = owned_run_bounded_v2_impl(cmd, argv, timeout_ms, max_output_bytes,
                                        has_pending ? &pending : NULL,
                                        out, out_cap, err, err_cap, receipt, &obs_v2);
    rt_owned_v2_copy_to_v1(&obs_v2, observation);
    return ok;
}

/* Stable language ABI. Keep the policy receipt numeric and versioned so the
 * Simple facade can reject layouts it does not understand. */
#ifndef RT_PROCESS_OWNED_CORE_ONLY
static int64_t* owned_run_bounded_value_impl(const char* cmd_data, uint64_t cmd_len, SplArray* args,
                                             int64_t timeout_ms,
                                             int64_t max_output_bytes,
                                             int include_observation,
                                             SplArray* limits_arr) {
    RtOwnedProcessLimitsV2 pending_limits;
    int has_pending_limits = 0;
    if (include_observation == 1) {
        has_pending_limits = rt_owned_v2_take_pending_limits(&pending_limits);
    }
    if (include_observation >= 1) {
        rt_owned_v2_has_last_observation = 0;
    }
    if (!cmd_data || cmd_len > SIZE_MAX - 1 || timeout_ms < 0 || max_output_bytes < 0) return NULL;
    if (!args || memchr(cmd_data, '\0', (size_t)cmd_len) != NULL) return NULL;
    if (timeout_ms > RT_OWNED_ABI_MAX_TIMEOUT_MS) timeout_ms = RT_OWNED_ABI_MAX_TIMEOUT_MS;
    if (max_output_bytes > RT_OWNED_ABI_MAX_OUTPUT_BYTES) max_output_bytes = RT_OWNED_ABI_MAX_OUTPUT_BYTES;
    RtOwnedProcessLimitsV2 limits;
    if (include_observation == 2 && !rt_owned_v2_decode_limits_array(limits_arr, &limits)) return NULL;
    char* cmd = (char*)RT_OWNED_HOST_MALLOC((size_t)cmd_len + 1);
    if (!cmd) return NULL;
    memcpy(cmd, cmd_data, (size_t)cmd_len); cmd[cmd_len] = '\0';
    int64_t argc = rt_array_len(args);
    if (argc < 0 || (uint64_t)argc > SIZE_MAX / sizeof(char*) - 2) { RT_OWNED_HOST_FREE(cmd); return NULL; }
    char** argv = (char**)RT_OWNED_HOST_CALLOC((size_t)argc + 2, sizeof(char*));
    char* out = NULL;
    char* err = NULL;
    SplArray* fields = NULL;
    int64_t* tuple = NULL;
    int64_t stdout_value = 0;
    int64_t stderr_value = 0;
    if (!argv) goto fail;
    argv[0] = cmd;
    for (int64_t i = 0; i < argc; i++) {
        int64_t value = rt_array_get(args, i);
        int64_t arg_len = rt_string_len(value);
        const uint8_t* arg_data = rt_string_data(value);
        if (arg_len < 0 || !arg_data || (uint64_t)arg_len > SIZE_MAX - 1 ||
            memchr(arg_data, '\0', (size_t)arg_len) != NULL) {
            goto fail;
        }
        argv[i + 1] = (char*)RT_OWNED_HOST_MALLOC((size_t)arg_len + 1);
        if (!argv[i + 1]) goto fail;
        memcpy(argv[i + 1], arg_data, (size_t)arg_len);
        argv[i + 1][arg_len] = '\0';
    }

    uint64_t limit = (uint64_t)max_output_bytes;
    if (limit == UINT64_MAX || limit > SIZE_MAX - 1) goto fail;
    size_t capacity = (size_t)limit + 1;
    out = (char*)RT_OWNED_HOST_MALLOC(capacity);
    err = (char*)RT_OWNED_HOST_MALLOC(capacity);
    if (!out || !err) goto fail;

    RtOwnedProcessReceipt receipt;
    RtOwnedProcessObservationV1 observation;
    RtOwnedProcessObservationV2 observation_v2;
    bool ok;
    if (include_observation == 2) {
        ok = rt_process_run_owned_contained_bounded_v2(
            cmd, (const char* const*)argv, timeout_ms, limit, &limits,
            out, capacity, err, capacity, &receipt, &observation_v2);
        rt_owned_v2_copy_to_v1(&observation_v2, &observation);
    } else if (include_observation == 1) {
        ok = rt_process_run_owned_contained_bounded_v2(
            cmd, (const char* const*)argv, timeout_ms, limit,
            has_pending_limits ? &pending_limits : NULL,
            out, capacity, err, capacity, &receipt, &observation_v2);
        rt_owned_v2_copy_to_v1(&observation_v2, &observation);
    } else {
        ok = rt_process_run_owned_bounded(
            cmd, (const char* const*)argv, timeout_ms, limit,
            out, capacity, err, capacity, &receipt);
    }
    int64_t field_count = include_observation == 2 ? 34 : (include_observation == 1 ? 30 : 19);
    fields = rt_array_new(field_count);
    if (!fields) goto fail;
#define OWNED_PUSH(value) do { if (!rt_array_push(fields, rt_value_int((int64_t)(value)))) goto fail; } while (0)
    OWNED_PUSH(receipt.version); OWNED_PUSH(receipt.slot); OWNED_PUSH(receipt.generation);
    OWNED_PUSH(receipt.pid); OWNED_PUSH(receipt.process_group_id); OWNED_PUSH(receipt.start_identity);
    OWNED_PUSH(receipt.stdout_bytes_seen); OWNED_PUSH(receipt.stderr_bytes_seen);
    OWNED_PUSH(receipt.stdout_bytes_kept); OWNED_PUSH(receipt.stderr_bytes_kept);
    OWNED_PUSH(receipt.exit_code); OWNED_PUSH(receipt.timed_out); OWNED_PUSH(receipt.term_sent);
    OWNED_PUSH(receipt.kill_sent); OWNED_PUSH(receipt.identity_revalidated); OWNED_PUSH(receipt.reaped);
    OWNED_PUSH(receipt.stdout_truncated); OWNED_PUSH(receipt.stderr_truncated);
    OWNED_PUSH(receipt.runtime_error);
    if (include_observation == 1) {
        OWNED_PUSH(observation.version); OWNED_PUSH(observation.evidence_flags);
        OWNED_PUSH(observation.user_cpu_ms); OWNED_PUSH(observation.system_cpu_ms);
        OWNED_PUSH(observation.peak_direct_child_rss_bytes);
        OWNED_PUSH(observation.peak_tree_charge_bytes); OWNED_PUSH(observation.io_read_bytes);
        OWNED_PUSH(observation.io_write_bytes); OWNED_PUSH(observation.pids_peak);
        OWNED_PUSH(observation.termination_signal);
        OWNED_PUSH(observation.runtime_error);
    } else if (include_observation == 2) {
        OWNED_PUSH(observation_v2.version); OWNED_PUSH(observation_v2.evidence_flags);
        OWNED_PUSH(observation_v2.user_cpu_ms); OWNED_PUSH(observation_v2.system_cpu_ms);
        OWNED_PUSH(observation_v2.peak_direct_child_rss_bytes);
        OWNED_PUSH(observation_v2.peak_tree_charge_bytes); OWNED_PUSH(observation_v2.io_read_bytes);
        OWNED_PUSH(observation_v2.io_write_bytes); OWNED_PUSH(observation_v2.pids_peak);
        OWNED_PUSH(observation_v2.termination_signal);
        OWNED_PUSH(observation_v2.runtime_error);
        OWNED_PUSH(observation_v2.limit_violations);
        OWNED_PUSH(observation_v2.total_processes);
        OWNED_PUSH(observation_v2.active_processes_at_exit);
        OWNED_PUSH(observation_v2.applied_limits_mask);
    }
#undef OWNED_PUSH
    (void)ok; /* runtime_error carries provider failure without hiding output. */

    stdout_value = rt_string_new((const uint8_t*)out, receipt.stdout_bytes_kept);
    stderr_value = rt_string_new((const uint8_t*)err, receipt.stderr_bytes_kept);
    if (!stdout_value || !stderr_value) goto fail;
    tuple = owned_tuple3_value(stdout_value, stderr_value, fields);
    if (!tuple) goto fail;
    for (int64_t i = 1; i <= argc; i++) RT_OWNED_HOST_FREE(argv[i]);
    RT_OWNED_HOST_FREE(argv); RT_OWNED_HOST_FREE(cmd);
    RT_OWNED_HOST_FREE(out); RT_OWNED_HOST_FREE(err);
    return tuple;

fail:
    if (argv) {
        for (int64_t i = 1; i <= argc; i++) RT_OWNED_HOST_FREE(argv[i]);
    }
    RT_OWNED_HOST_FREE(argv); RT_OWNED_HOST_FREE(cmd);
    RT_OWNED_HOST_FREE(out); RT_OWNED_HOST_FREE(err);
    if (stdout_value) (void)RT_OWNED_FREE_VALUE(stdout_value);
    if (stderr_value) (void)RT_OWNED_FREE_VALUE(stderr_value);
    if (fields) rt_array_free(fields);
    return NULL;
}

int64_t* rt_process_run_owned_bounded_value(const char* cmd_data, uint64_t cmd_len, SplArray* args,
                                            int64_t timeout_ms, int64_t max_output_bytes) {
    return owned_run_bounded_value_impl(cmd_data, cmd_len, args, timeout_ms, max_output_bytes, 0, NULL);
}

int64_t* rt_process_run_owned_observed_bounded_value(const char* cmd_data, uint64_t cmd_len,
                                                     SplArray* args, int64_t timeout_ms,
                                                     int64_t max_output_bytes) {
    return owned_run_bounded_value_impl(cmd_data, cmd_len, args, timeout_ms, max_output_bytes, 1, NULL);
}

int64_t* rt_process_run_owned_contained_bounded_v2_value(const char* cmd_data, uint64_t cmd_len,
                                                         SplArray* args, int64_t timeout_ms,
                                                         int64_t max_output_bytes, SplArray* limits) {
    return owned_run_bounded_value_impl(cmd_data, cmd_len, args, timeout_ms, max_output_bytes, 2, limits);
}
#endif

#if defined(RT_OWNED_DARWIN_V4) && !defined(RT_OWNED_EXTERNAL_PIN)
/* Darwin executable pin for observation V4 (POV4_CAP_DARWIN_SNAPSHOT_EXEC).
 * Darwin has no memfd, file seals or fexecve, so a pin is a private snapshot:
 * a fresh mkdtemp directory (0700) holding a copy of the image (0500, one
 * link, owned by the effective uid). The V4 owner launches it by pathname,
 * re-checks dev/ino and digest, and proves the suspended child's main-image
 * vnode. Weaker than the Linux sealed memfd: a same-UID process can still
 * chmod and rewrite the snapshot, so same-UID processes are trusted. Every
 * acquisition re-validates the snapshot identity and permissions. Rewriting a
 * snapshot that already ran also invalidates its vnode's code-signing state,
 * so the next exec is SIGKILLed: denial on tamper, not a seal. Lives here, not
 * in runtime_process.c, so the seed runtime links the same C owner. */
#define OWNED_DARWIN_PIN_SLOTS 16
#define OWNED_DARWIN_PIN_MAX_BYTES ((off_t)512 * 1024 * 1024)
#include "runtime_process_owned_darwin_bundle_private.h"
typedef struct OwnedDarwinPin {
    uint64_t handle;
    uint64_t refs;    /* launched children not yet collected */
    int retired;      /* closed by its owner; files kept for the children */
    int fd;
    dev_t device;
    ino_t inode;
    char directory[PATH_MAX];
    char path[PATH_MAX];
    OwnedDarwinBundle bundle;
} OwnedDarwinPin;
static OwnedDarwinPin owned_darwin_pins[OWNED_DARWIN_PIN_SLOTS];
static pthread_mutex_t owned_darwin_pins_lock = PTHREAD_MUTEX_INITIALIZER;

static int owned_darwin_pin_is_macho(int fd) {
    uint32_t magic = 0;
    if (pread(fd, &magic, sizeof(magic), 0) != (ssize_t)sizeof(magic)) return 0;
    /* Thin 64-bit Mach-O, or a big-endian fat header (32/64-bit offsets). */
    return magic == 0xfeedfacfU || magic == 0xbebafecaU || magic == 0xbfbafecaU;
}

static int owned_darwin_pin_valid(const OwnedDarwinPin* pin, int fd) {
    struct stat held, named, directory;
    return fstat(fd, &held) == 0 && S_ISREG(held.st_mode) &&
        held.st_dev == pin->device && held.st_ino == pin->inode &&
        held.st_uid == geteuid() && (held.st_mode & 07777) == 0500 &&
        held.st_nlink == 1 && held.st_size > 0 &&
        lstat(pin->path, &named) == 0 && S_ISREG(named.st_mode) &&
        named.st_dev == pin->device && named.st_ino == pin->inode &&
        lstat(pin->directory, &directory) == 0 && S_ISDIR(directory.st_mode) &&
        directory.st_uid == geteuid() && (directory.st_mode & 07777) == 0700 &&
        owned_darwin_check_bundle(pin->directory, &pin->bundle, 0);
}

static void owned_darwin_pin_discard(OwnedDarwinPin* pin) {
    if (pin->fd >= 0) close(pin->fd);
    if (pin->path[0]) (void)unlink(pin->path);
    if (pin->directory[0]) {
        (void)owned_darwin_check_bundle(pin->directory, &pin->bundle, 1);
        (void)rmdir(pin->directory);
    }
    memset(pin, 0, sizeof(*pin));
    pin->fd = -1;
}

/* Copies the image into a fresh snapshot. A source that changes size while
 * copying is refused: the snapshot is exactly the bytes then digested. */
static int64_t owned_darwin_pin_create(const char* canonical_path) {
    if (!canonical_path || canonical_path[0] != '/') return -1;
    OwnedDarwinPin pin;
    memset(&pin, 0, sizeof(pin)); pin.fd = -1;
    int source = open(canonical_path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
    if (source < 0) return -1;
    struct stat st;
    if (fstat(source, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size <= 0 ||
        st.st_size > OWNED_DARWIN_PIN_MAX_BYTES ||
        (st.st_mode & (S_IXUSR | S_IXGRP | S_IXOTH)) == 0 ||
        !owned_darwin_pin_is_macho(source)) {
        close(source); return -1;
    }
    const char* base = getenv("TMPDIR");
    if (!base || !*base) base = "/tmp";
    char physical[PATH_MAX];
    if (!realpath(base, physical) ||
        snprintf(pin.directory, sizeof(pin.directory), "%s/simple-pin-XXXXXXXX",
                 physical) >= (int)sizeof(pin.directory) ||
        !mkdtemp(pin.directory)) {
        pin.directory[0] = '\0'; close(source); return -1;
    }
    if (snprintf(pin.path, sizeof(pin.path), "%s/image", pin.directory) >= (int)sizeof(pin.path)) {
        pin.path[0] = '\0'; close(source); owned_darwin_pin_discard(&pin); return -1;
    }
    int ok = 0;
    off_t copied = 0;
    /* Try zero-block APFS CoW clonefile first; fall back to read/write across filesystems. */
    if (fclonefileat(source, AT_FDCWD, pin.path, CLONE_NOFOLLOW) == 0) {
        pin.fd = open(pin.path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
        if (pin.fd >= 0 && fchmod(pin.fd, 0500) == 0) {
            ok = 1;
            copied = st.st_size;
        } else {
            if (pin.fd >= 0) { close(pin.fd); pin.fd = -1; }
            (void)unlink(pin.path);
        }
    }
    if (!ok) {
        int writer = open(pin.path, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
        ok = writer >= 0;
        uint8_t buffer[16384];
        while (ok && copied < st.st_size) {
            size_t want = (size_t)(st.st_size - copied);
            if (want > sizeof(buffer)) want = sizeof(buffer);
            ssize_t count = pread(source, buffer, want, copied);
            if (count < 0 && errno == EINTR) continue;
            if (count <= 0) { ok = 0; break; }
            ssize_t done = 0;
            while (ok && done < count) {
                ssize_t written = write(writer, buffer + done, (size_t)(count - done));
                if (written < 0 && errno == EINTR) continue;
                if (written <= 0) ok = 0; else done += written;
            }
            copied += count;
        }
        uint8_t probe;
        if (ok && pread(source, &probe, 1, copied) != 0) ok = 0;
        if (ok && fchmod(writer, 0500) != 0) ok = 0;
        if (writer >= 0 && close(writer) != 0) ok = 0;
        if (ok) pin.fd = open(pin.path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
    }
    close(source);
    struct stat snapshot;
    if (!ok || pin.fd < 0 || fstat(pin.fd, &snapshot) != 0 || snapshot.st_size != copied) {
        owned_darwin_pin_discard(&pin); return -1;
    }
    pin.device = snapshot.st_dev; pin.inode = snapshot.st_ino;
    if (!owned_darwin_pin_is_macho(pin.fd) ||
        !owned_darwin_stage_bundle(canonical_path, &st, pin.directory, pin.fd, &pin.bundle) ||
        !owned_darwin_pin_valid(&pin, pin.fd)) {
        owned_darwin_pin_discard(&pin); return -1;
    }
    if (pthread_mutex_lock(&owned_darwin_pins_lock) != 0) { owned_darwin_pin_discard(&pin); return -1; }
    int free_slot = -1;
    for (int i = 0; i < OWNED_DARWIN_PIN_SLOTS; i++)
        if (owned_darwin_pins[i].handle == 0) { free_slot = i; break; }
    uint64_t candidate = 0;
    for (int attempt = 0; free_slot >= 0 && attempt < 16 && candidate == 0; attempt++) {
        arc4random_buf(&candidate, sizeof(candidate));
        candidate &= UINT64_C(0x0fffffffffffffff);
        for (int i = 0; i < OWNED_DARWIN_PIN_SLOTS && candidate; i++)
            if (owned_darwin_pins[i].handle == candidate) candidate = 0;
    }
    if (free_slot < 0 || candidate == 0) {
        pthread_mutex_unlock(&owned_darwin_pins_lock);
        owned_darwin_pin_discard(&pin); errno = EAGAIN; return -1;
    }
    pin.handle = candidate;
    owned_darwin_pins[free_slot] = pin;
    pthread_mutex_unlock(&owned_darwin_pins_lock);
    return (int64_t)candidate;
}

int64_t rt_process_pin_executable_owned(const char* canonical_path) {
    return owned_darwin_pin_create(canonical_path);
}

int64_t rt_process_pin_executable_owned_value(const uint8_t* path, uint64_t path_len) {
    if (!path || path_len == 0 || path_len >= PATH_MAX || path[0] != '/' ||
        memchr(path, '\0', (size_t)path_len)) return -1;
    char copied[PATH_MAX];
    memcpy(copied, path, (size_t)path_len); copied[path_len] = '\0';
    return owned_darwin_pin_create(copied);
}

int64_t rt_process_acquire_pinned_executable(int64_t handle) {
    if (handle <= 0 || pthread_mutex_lock(&owned_darwin_pins_lock) != 0) return -1;
    int duplicate = -1;
    OwnedDarwinPin copy;
    memset(&copy, 0, sizeof(copy));
    for (int i = 0; i < OWNED_DARWIN_PIN_SLOTS; i++) {
        if (owned_darwin_pins[i].handle == (uint64_t)handle && !owned_darwin_pins[i].retired) {
            duplicate = fcntl(owned_darwin_pins[i].fd, F_DUPFD_CLOEXEC, 3);
            copy = owned_darwin_pins[i];
            break;
        }
    }
    pthread_mutex_unlock(&owned_darwin_pins_lock);
    if (duplicate < 0) return -1;
    if (!owned_darwin_pin_valid(&copy, duplicate)) {
        close(duplicate); errno = ESTALE; return -1;
    }
    return duplicate;
}

SplArray* rt_process_pinned_executable_sha256_value(int64_t handle) {
    int fd = (int)rt_process_acquire_pinned_executable(handle);
    if (fd < 0) return NULL;
    uint8_t digest[32];
    int hashed = pov4_darwin_hash_fd(fd, digest);
    close(fd);
    if (!hashed) return NULL;
    SplArray* result = rt_array_new(32);
    if (!result) return NULL;
    for (int i = 0; i < 32; i++)
        if (!rt_array_push(result, rt_value_int(digest[i]))) { rt_array_free(result); return NULL; }
    return result;
}

SplArray* rt_process_pinned_executable_producer_sha256_value(int64_t handle) {
    return rt_process_pinned_executable_sha256_value(handle);
}

bool rt_process_close_pinned_executable_owned(int64_t handle) {
    if (handle <= 0 || pthread_mutex_lock(&owned_darwin_pins_lock) != 0) return false;
    OwnedDarwinPin pin;
    memset(&pin, 0, sizeof(pin)); pin.fd = -1;
    for (int i = 0; i < OWNED_DARWIN_PIN_SLOTS; i++) {
        if (owned_darwin_pins[i].handle == (uint64_t)handle && !owned_darwin_pins[i].retired) {
            if (owned_darwin_pins[i].refs > 0) {
                owned_darwin_pins[i].retired = 1;
                pthread_mutex_unlock(&owned_darwin_pins_lock);
                return true;
            }
            pin = owned_darwin_pins[i];
            memset(&owned_darwin_pins[i], 0, sizeof(owned_darwin_pins[i]));
            break;
        }
    }
    pthread_mutex_unlock(&owned_darwin_pins_lock);
    if (pin.handle == 0) return false;
    int ok = close(pin.fd) == 0;
    ok = unlink(pin.path) == 0 && ok;
    ok = owned_darwin_check_bundle(pin.directory, &pin.bundle, 1) && ok;
    ok = rmdir(pin.directory) == 0 && ok;
    return ok;
}

int rt_process_close_pinned_executable_owned_value(int64_t handle) {
    return rt_process_close_pinned_executable_owned(handle) ? 1 : 0;
}

static uint64_t owned_darwin_pin_retain(int fd, char *const *environment) {
    struct stat held;
    if (fd < 0 || fstat(fd, &held) != 0) return 0;
    uint64_t ref = 0;
    if (pthread_mutex_lock(&owned_darwin_pins_lock) != 0) return 0;
    for (int i = 0; i < OWNED_DARWIN_PIN_SLOTS; i++) {
        OwnedDarwinPin* pin = &owned_darwin_pins[i];
        if (pin->handle && !pin->retired && pin->device == held.st_dev &&
            pin->inode == held.st_ino) {
            if (pin->bundle.present) {
                int clean = owned_darwin_check_bundle(pin->directory, &pin->bundle, 0);
                for (size_t j = 0; clean && environment && environment[j]; ++j)
                    if (!strncmp(environment[j], "DYLD_", 5) ||
                        !strncmp(environment[j], "LD_LIBRARY_PATH=", 16))
                        clean = 0;
                if (!clean) break;
            }
            pin->refs++; ref = pin->handle; break;
        }
    }
    pthread_mutex_unlock(&owned_darwin_pins_lock);
    return ref;
}

static void owned_darwin_pin_release(uint64_t ref) {
    if (ref == 0 || pthread_mutex_lock(&owned_darwin_pins_lock) != 0) return;
    OwnedDarwinPin pin;
    memset(&pin, 0, sizeof(pin)); pin.fd = -1;
    for (int i = 0; i < OWNED_DARWIN_PIN_SLOTS; i++) {
        if (owned_darwin_pins[i].handle == ref && owned_darwin_pins[i].refs > 0) {
            if (--owned_darwin_pins[i].refs == 0 && owned_darwin_pins[i].retired) {
                pin = owned_darwin_pins[i];
                memset(&owned_darwin_pins[i], 0, sizeof(owned_darwin_pins[i]));
            }
            break;
        }
    }
    pthread_mutex_unlock(&owned_darwin_pins_lock);
    if (pin.handle) owned_darwin_pin_discard(&pin);
}
#elif defined(RT_OWNED_DARWIN_V4)
/* Harnesses with RT_OWNED_EXTERNAL_PIN own their snapshot lifetime. */
static uint64_t owned_darwin_pin_retain(int fd, char *const *environment) { (void)fd; (void)environment; return 0; }
static void owned_darwin_pin_release(uint64_t ref) { (void)ref; }
#endif

#if defined(__linux__) && !defined(RT_OWNED_EXTERNAL_PIN)
/* Linux executable pin (sealed memfd + fexecve) and its owned-handle table.
 * Lives here, not in runtime_process.c, for the same reason the Darwin pin
 * above does: the Rust seed/Stage 2 runtime crate (compiler_rust/runtime/
 * build.rs) compiles this file but never runtime_process.c, so until this move
 * the crate exported fail-closed Rust stubs instead and every profile HIR
 * worker on Linux reported "owned executable pin was rejected"
 * (doc/08_tracking/bug/profile_hir_workers_linux_pin_rejects_dynamic_elf_2026-11-12.md).
 * Harnesses that stub the pin define RT_OWNED_EXTERNAL_PIN. */
#include <elf.h>
#include <link.h>
#include <sys/sysmacros.h>
#ifndef SYS_memfd_create
#error "Linux executable pin requires SYS_memfd_create"
#endif
/* glibc exposes the seal ABI only under _GNU_SOURCE, which this translation
 * unit does not define (the crate build passes no -D_GNU_SOURCE). Without
 * these the pin used to compile to a silent `return -1`. Values are the stable
 * Linux UAPI (include/uapi/linux/fcntl.h). */
#ifndef F_ADD_SEALS
#define F_ADD_SEALS (1024 + 9)
#endif
#ifndef F_GET_SEALS
#define F_GET_SEALS (1024 + 10)
#endif
#ifndef F_SEAL_SEAL
#define F_SEAL_SEAL 0x0001
#endif
#ifndef F_SEAL_SHRINK
#define F_SEAL_SHRINK 0x0002
#endif
#ifndef F_SEAL_GROW
#define F_SEAL_GROW 0x0004
#endif
#ifndef F_SEAL_WRITE
#define F_SEAL_WRITE 0x0008
#endif

#define RT_PINNED_EXEC_MAX 16
struct RtPinnedExecutable {
    uint64_t handle;
    int fd;
    /* Private-library class: the image carries an $ORIGIN-only DT_RUNPATH and
     * lib_fds are the sealed memfds of the libraries it resolves there, in
     * preload (breadth-first DT_NEEDED) order. dev/ino name the image memfd
     * so a launch holding only its acquired fd finds this set. */
    int private_class;
    int lib_count;
    int lib_fds[RT_PIN_MAX_LIBS];
    dev_t dev;
    ino_t ino;
    /* "<soname> <sha256 hex>\n" per private library, in preload order
     * (malloc'd; NULL outside the private-library class). */
    char* lib_identity;
};
static struct RtPinnedExecutable s_pinned_executables[RT_PINNED_EXEC_MAX];
static pthread_mutex_t s_pinned_executables_lock = PTHREAD_MUTEX_INITIALIZER;

/* Pinnable ELF image classes (Linux). The pin seals the file bytes in a memfd
 * and later spawns execute exactly those bytes with fexecve.
 *
 *  static  — ET_EXEC with neither PT_INTERP nor PT_DYNAMIC. Everything that
 *            runs is the pinned bytes. Admitted for ELFCLASS32 and ELFCLASS64.
 *  system-loader dynamic (Darwin parity, 2026-11-13) — ELFCLASS64, ET_EXEC or
 *            ET_DYN, with exactly one PT_INTERP and one PT_DYNAMIC. Only the
 *            main image is pinned and digest-bound; the loader named by
 *            PT_INTERP and its DT_NEEDED closure are resolved by the kernel
 *            and the loader at exec and are NOT pinned — the same contract the
 *            Darwin pin gives (Mach-O main image snapshot; dyld and every dylib
 *            unpinned). It is admitted only when library resolution cannot be
 *            steered away from the system loader paths: PT_INTERP is an
 *            absolute path to a root-owned regular file that is not group- or
 *            other-writable; the image carries no DT_RPATH/DT_RUNPATH; every
 *            DT_NEEDED is a bare soname (no '/'). Loader-steering environment
 *            (LD_*) is refused by the owned launch (runtime_process_owned.c).
 *            Each admission prints one `[rt-pin]` line on stderr.
 *  refused — PT_DYNAMIC without PT_INTERP (static PIE, shared objects),
 *            PT_INTERP without PT_DYNAMIC, ELFCLASS32 dynamic images, any
 *            image whose loader closure fails the rules above.
 *
 * `loader_out` (PATH_MAX bytes, may be NULL) receives the admitted PT_INTERP
 * path, or "" for the static class. */
/* Upper bound on a pinned main image (pin, acquire and digest all apply it).
 * It was 64 MiB, which refused every statically LLVM-linked Stage 2 compiler
 * (~177 MB), so every profile HIR worker reported "owned executable pin was
 * rejected" (doc/08_tracking/bug/linux_owned_pin_rejects_images_over_64mib_2026-11-20.md).
 * The bound only limits the sealed memfd copy; 1 GiB leaves headroom. */
#define RT_HAL_PIN_IMAGE_MAX_BYTES ((off_t)1024 * 1024 * 1024)
#define RT_HAL_ELF_MAX_LOADS 64
#define RT_HAL_ELF_MAX_DYN_ENTRIES 4096
#define RT_HAL_ELF_MAX_NEEDED 256
/* The dynamic string table also carries every exported symbol name: the P3a
 * libsimple-compiler.so has 1,433,309 bytes, over the old 1 MiB bound. The
 * table is read once per object and already lies inside the bounded image. */
#define RT_HAL_ELF_MAX_STRTAB (64 * 1024 * 1024)

/* One pass over an ELF64 image's program headers and dynamic section. The
 * dynamic string table is copied out when any NEEDED, RUNPATH or SONAME needs
 * it. Bounds rules are the ones the system-loader class always applied. */
typedef struct HalElfDyn {
    int interp_count, dynamic_count;
    Elf64_Phdr interp;
    char* strings; Elf64_Xword strsz;
    Elf64_Xword needed[RT_HAL_ELF_MAX_NEEDED]; size_t needed_count;
    int rpath_count, runpath_count, soname_count;
    Elf64_Xword runpath, soname;
} HalElfDyn;

static void hal_elf_dyn_free(HalElfDyn* d) { free(d->strings); d->strings = NULL; }

static const char* hal_elf_dyn_string(const HalElfDyn* d, Elf64_Xword offset) {
    if (!d->strings || offset >= d->strsz) return NULL;
    size_t room = (size_t)(d->strsz - offset);
    size_t length = strnlen(d->strings + offset, room);
    return length == room ? NULL : d->strings + offset;
}

static bool hal_elf64_dyn_scan(int fd, off_t size, const Elf64_Ehdr* eh, HalElfDyn* d) {
    memset(d, 0, sizeof(*d));
    Elf64_Phdr dynamic, loads[RT_HAL_ELF_MAX_LOADS];
    int load_count = 0;
    memset(&dynamic, 0, sizeof(dynamic));
    for (Elf64_Half i = 0; i < eh->e_phnum; i++) {
        Elf64_Phdr ph;
        off_t at = (off_t)(eh->e_phoff + (Elf64_Off)i * sizeof(ph));
        if (pread(fd, &ph, sizeof(ph), at) != (ssize_t)sizeof(ph)) return false;
        if (ph.p_type == PT_INTERP) { d->interp = ph; d->interp_count++; }
        else if (ph.p_type == PT_DYNAMIC) { dynamic = ph; d->dynamic_count++; }
        else if (ph.p_type == PT_LOAD) {
            if (load_count == RT_HAL_ELF_MAX_LOADS) return false;
            loads[load_count++] = ph;
        }
    }
    if (d->dynamic_count != 1) return false;
    if (dynamic.p_filesz < sizeof(Elf64_Dyn) || dynamic.p_filesz % sizeof(Elf64_Dyn) != 0 ||
        dynamic.p_offset > (Elf64_Off)size || dynamic.p_filesz > (Elf64_Xword)size - dynamic.p_offset ||
        dynamic.p_filesz / sizeof(Elf64_Dyn) > RT_HAL_ELF_MAX_DYN_ENTRIES) return false;
    Elf64_Addr strtab = 0; Elf64_Xword strsz = 0;
    for (Elf64_Xword off = 0; off < dynamic.p_filesz; off += sizeof(Elf64_Dyn)) {
        Elf64_Dyn e;
        if (pread(fd, &e, sizeof(e), (off_t)(dynamic.p_offset + off)) != (ssize_t)sizeof(e)) return false;
        if (e.d_tag == DT_NULL) break;
        if (e.d_tag == DT_RPATH) d->rpath_count++;
        else if (e.d_tag == DT_RUNPATH) { d->runpath_count++; d->runpath = e.d_un.d_val; }
        else if (e.d_tag == DT_SONAME) { d->soname_count++; d->soname = e.d_un.d_val; }
        else if (e.d_tag == DT_STRTAB) strtab = e.d_un.d_ptr;
        else if (e.d_tag == DT_STRSZ) strsz = e.d_un.d_val;
        else if (e.d_tag == DT_NEEDED) {
            if (d->needed_count == RT_HAL_ELF_MAX_NEEDED) return false;
            d->needed[d->needed_count++] = e.d_un.d_val;
        }
    }
    if (d->needed_count == 0 && d->runpath_count == 0 && d->soname_count == 0) return true;
    if (strtab == 0 || strsz == 0 || strsz > RT_HAL_ELF_MAX_STRTAB) return false;
    off_t string_offset = -1;
    for (int i = 0; i < load_count; i++) {
        if (strtab >= loads[i].p_vaddr && strtab - loads[i].p_vaddr < loads[i].p_filesz &&
            strsz <= loads[i].p_filesz - (strtab - loads[i].p_vaddr)) {
            string_offset = (off_t)(loads[i].p_offset + (strtab - loads[i].p_vaddr));
            break;
        }
    }
    if (string_offset < 0 || string_offset > size || strsz > (Elf64_Xword)(size - string_offset))
        return false;
    d->strings = (char*)malloc((size_t)strsz);
    if (!d->strings) return false;
    d->strsz = strsz;
    if (pread(fd, d->strings, (size_t)strsz, string_offset) != (ssize_t)strsz) { hal_elf_dyn_free(d); return false; }
    return true;
}

/* A DT_RUNPATH the private-library class admits: every ':'-separated entry is
 * exactly `$ORIGIN` or `$ORIGIN/<a>/<b>...` with each component non-empty,
 * not `.` or `..`, and free of `$`. So an empty entry (the cwd), an absolute
 * or relative path, `${ORIGIN}`, `$LIB`/`$PLATFORM` and any `..` escape are
 * refused before a single directory is opened. */
static bool hal_runpath_origin_only(const char* runpath) {
    if (!runpath) return false;
    const char* p = runpath;
    for (;;) {
        const char* end = strchr(p, ':');
        size_t length = end ? (size_t)(end - p) : strlen(p);
        if (length < 7 || memcmp(p, "$ORIGIN", 7) != 0) return false;
        size_t i = 7;
        if (i < length && p[i] != '/') return false;
        while (i < length) {
            size_t start = ++i;
            while (i < length && p[i] != '/') { if (p[i] == '$') return false; i++; }
            size_t component = i - start;
            if (component == 0) return false;
            if (p[start] == '.' && (component == 1 || (component == 2 && p[start + 1] == '.'))) return false;
        }
        if (!end) return true;
        p = end + 1;
    }
}

/* Library search may not be steered: no DT_RPATH ever; a DT_RUNPATH only in
 * the private-library class and only $ORIGIN-relative; every NEEDED a bare
 * soname. */
static bool hal_elf_dyn_search_ok(const HalElfDyn* d, int allow_origin_runpath) {
    if (d->rpath_count != 0) return false;
    if (d->runpath_count != 0) {
        if (!allow_origin_runpath || d->runpath_count != 1 ||
            !hal_runpath_origin_only(hal_elf_dyn_string(d, d->runpath))) return false;
    }
    for (size_t i = 0; i < d->needed_count; i++) {
        const char* name = hal_elf_dyn_string(d, d->needed[i]);
        if (!name || !name[0] || strchr(name, '/')) return false;
    }
    return true;
}

static bool hal_elf64_loader_closure_ok(int fd, off_t size, const Elf64_Ehdr* eh,
                                           char* loader_out, int allow_origin_runpath) {
    HalElfDyn d;
    if (!hal_elf64_dyn_scan(fd, size, eh, &d)) { hal_elf_dyn_free(&d); return false; }
    bool ok = d.interp_count == 1 && hal_elf_dyn_search_ok(&d, allow_origin_runpath);
    hal_elf_dyn_free(&d);
    if (!ok) return false;
    /* Loader: the exact path the kernel will open at exec. */
    Elf64_Phdr interp = d.interp;
    if (interp.p_filesz < 2 || interp.p_filesz > PATH_MAX ||
        interp.p_offset > (Elf64_Off)size || interp.p_filesz > (Elf64_Xword)size - interp.p_offset)
        return false;
    char loader[PATH_MAX];
    if (pread(fd, loader, (size_t)interp.p_filesz, (off_t)interp.p_offset) != (ssize_t)interp.p_filesz)
        return false;
    if (loader[interp.p_filesz - 1] != '\0' || loader[0] != '/' ||
        strlen(loader) != (size_t)interp.p_filesz - 1) return false;
    struct stat ld;
    if (stat(loader, &ld) != 0 || !S_ISREG(ld.st_mode) || ld.st_uid != 0 ||
        (ld.st_mode & (S_IWGRP | S_IWOTH)) != 0) return false;
    if (loader_out) memcpy(loader_out, loader, (size_t)interp.p_filesz);
    return true;
}

static bool hal_elf64_header(int fd, off_t size, Elf64_Ehdr* eh) {
    unsigned char ident[EI_NIDENT];
    if (pread(fd, ident, sizeof(ident), 0) != (ssize_t)sizeof(ident) ||
        memcmp(ident, ELFMAG, SELFMAG) != 0 || ident[EI_DATA] != ELFDATA2LSB ||
        ident[EI_CLASS] != ELFCLASS64) return false;
    return pread(fd, eh, sizeof(*eh), 0) == (ssize_t)sizeof(*eh) &&
        eh->e_phentsize == sizeof(Elf64_Phdr) && eh->e_phnum != 0 && eh->e_phoff <= (Elf64_Off)size &&
        (uint64_t)eh->e_phnum * sizeof(Elf64_Phdr) <= (uint64_t)size - eh->e_phoff;
}

static bool hal_pinnable_elf_fd(int fd, off_t size, char* loader_out, int allow_origin_runpath) {
    if (loader_out) loader_out[0] = '\0';
    unsigned char ident[EI_NIDENT];
    if (pread(fd, ident, sizeof(ident), 0) != (ssize_t)sizeof(ident) ||
        memcmp(ident, ELFMAG, SELFMAG) != 0 || ident[EI_DATA] != ELFDATA2LSB)
        return false;
    if (ident[EI_CLASS] == ELFCLASS64) {
        Elf64_Ehdr eh;
        if (!hal_elf64_header(fd, size, &eh) || (eh.e_type != ET_EXEC && eh.e_type != ET_DYN)) return false;
        bool has_interp = false, has_dynamic = false;
        for (Elf64_Half i = 0; i < eh.e_phnum; i++) {
            Elf64_Phdr ph;
            off_t at = (off_t)(eh.e_phoff + (Elf64_Off)i * sizeof(ph));
            if (pread(fd, &ph, sizeof(ph), at) != (ssize_t)sizeof(ph)) return false;
            if (ph.p_type == PT_INTERP) has_interp = true;
            if (ph.p_type == PT_DYNAMIC) has_dynamic = true;
        }
        if (!has_interp && !has_dynamic) return eh.e_type == ET_EXEC;
        if (has_interp && has_dynamic)
            return hal_elf64_loader_closure_ok(fd, size, &eh, loader_out, allow_origin_runpath);
        return false;
    }
    if (ident[EI_CLASS] == ELFCLASS32) {
        Elf32_Ehdr eh;
        if (pread(fd, &eh, sizeof(eh), 0) != (ssize_t)sizeof(eh) ||
            eh.e_type != ET_EXEC || eh.e_phentsize != sizeof(Elf32_Phdr) ||
            eh.e_phnum == 0 || eh.e_phoff > (Elf32_Off)size ||
            (uint64_t)eh.e_phnum * sizeof(Elf32_Phdr) > (uint64_t)size - eh.e_phoff) return false;
        for (Elf32_Half i = 0; i < eh.e_phnum; i++) {
            Elf32_Phdr ph;
            off_t at = (off_t)(eh.e_phoff + (Elf32_Off)i * sizeof(ph));
            if (pread(fd, &ph, sizeof(ph), at) != (ssize_t)sizeof(ph)) return false;
            if (ph.p_type == PT_INTERP || ph.p_type == PT_DYNAMIC) return false;
        }
        return true;
    }
    return false;
}

#define RT_PIN_SEALS (F_SEAL_WRITE | F_SEAL_GROW | F_SEAL_SHRINK | F_SEAL_SEAL)

/* The sealed private libraries an owned pin carries (see RtPinLaunchLibs). */
typedef struct RtPinLibSet {
    int private_class;
    int count;
    int fds[RT_PIN_MAX_LIBS];
    char* identity;
} RtPinLibSet;

static void pin_lib_set_close(RtPinLibSet* set) {
    for (int i = 0; set && i < set->count; i++) if (set->fds[i] >= 0) close(set->fds[i]);
    if (set) { set->count = 0; free(set->identity); set->identity = NULL; }
}

static int64_t pinned_handle_install(int fd, RtPinLibSet* set) {
    struct stat image;
    if (fstat(fd, &image) != 0) return -1;
    if (pthread_mutex_lock(&s_pinned_executables_lock) != 0) return -1;
    int free_slot = -1;
    for (int i = 0; i < RT_PINNED_EXEC_MAX; i++) {
        if (s_pinned_executables[i].handle == 0 && free_slot < 0) free_slot = i;
    }
    if (free_slot < 0) { pthread_mutex_unlock(&s_pinned_executables_lock); errno = EAGAIN; return -1; }
    uint64_t candidate = 0;
    for (int attempt = 0; attempt < 16 && candidate == 0; attempt++) {
        uint64_t random = 0;
        ssize_t count = syscall(SYS_getrandom, &random, sizeof(random), 0);
        if (count == (ssize_t)sizeof(random))
            candidate = random & UINT64_C(0x0fffffffffffffff);
        else if (count < 0 && errno == EINTR) attempt--;
        else break;
        for (int i = 0; i < RT_PINNED_EXEC_MAX && candidate; i++)
            if (s_pinned_executables[i].handle == candidate) candidate = 0;
    }
    if (!candidate) { pthread_mutex_unlock(&s_pinned_executables_lock); errno = EAGAIN; return -1; }
    struct RtPinnedExecutable* slot = &s_pinned_executables[free_slot];
    memset(slot, 0, sizeof(*slot));
    slot->handle = candidate;
    slot->fd = fd;
    slot->dev = image.st_dev;
    slot->ino = image.st_ino;
    slot->private_class = set ? set->private_class : 0;
    slot->lib_count = set ? set->count : 0;
    for (int i = 0; i < slot->lib_count; i++) slot->lib_fds[i] = set->fds[i];
    if (set) { slot->lib_identity = set->identity; set->identity = NULL; }
    pthread_mutex_unlock(&s_pinned_executables_lock);
    return (int64_t)candidate;
}

static int pin_fd_fully_sealed(int fd) {
    int seals = fcntl(fd, F_GET_SEALS);
    return seals >= 0 && (seals & RT_PIN_SEALS) == RT_PIN_SEALS;
}

int64_t rt_process_acquire_pinned_executable(int64_t handle) {
    if (handle <= 0) return -1;
    if (pthread_mutex_lock(&s_pinned_executables_lock) != 0) return -1;
    int duplicate = -1, private_class = 0;
    for (int i = 0; i < RT_PINNED_EXEC_MAX; i++) {
        if (s_pinned_executables[i].handle == (uint64_t)handle) {
            duplicate = fcntl(s_pinned_executables[i].fd, F_DUPFD_CLOEXEC, 3);
            private_class = s_pinned_executables[i].private_class;
            break;
        }
    }
    pthread_mutex_unlock(&s_pinned_executables_lock);
    if (duplicate < 0) return -1;
    struct stat st;
    if (fstat(duplicate, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size <= 0 ||
        st.st_size > RT_HAL_PIN_IMAGE_MAX_BYTES || !pin_fd_fully_sealed(duplicate) ||
        !hal_pinnable_elf_fd(duplicate, st.st_size, NULL, private_class)) {
        close(duplicate); errno = ESTALE; return -1;
    }
    return duplicate;
}

/* Streams a sealed image through the shared owned_sha256_block. Until
 * 2026-11-13 this used a private copy whose round-constant table had 63 entries
 * (0xc76c51a3 missing), so the "digest" was not SHA-256 and matched only
 * itself. */
static int pin_fd_sha256(int fd, off_t size, uint8_t out[32]) {
    uint32_t state[8]={0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    uint8_t block[64], buffer[4096]; uint64_t total = 0; off_t offset = 0; size_t used = 0;
    while (offset < size) {
        size_t want = (size_t)(size - offset);
        if (want > sizeof(buffer)) want = sizeof(buffer);
        ssize_t n = pread(fd, buffer, want, offset);
        if (n < 0) { if (errno == EINTR) continue; return 0; }
        if (n == 0) return 0;
        if (UINT64_MAX - total < (uint64_t)n) return 0;
        total += (uint64_t)n; offset += n;
        for (ssize_t i=0;i<n;i++) { block[used++] = buffer[i]; if (used == 64) { owned_sha256_block(state, block); used = 0; } }
    }
    if (total != (uint64_t)size || total > UINT64_MAX / 8) return 0;
    block[used++] = 0x80;
    if (used > 56) { while (used < 64) block[used++] = 0; owned_sha256_block(state, block); used = 0; }
    while (used < 56) block[used++] = 0;
    uint64_t bits = total * 8;
    for (int i=7;i>=0;i--) block[used++] = (uint8_t)(bits >> (8*i));
    owned_sha256_block(state, block);
    for (int i=0;i<8;i++) for (int j=0;j<4;j++) out[i*4+j] = (uint8_t)(state[i] >> (24 - 8*j));
    return 1;
}

static bool pin_image_sha256(int fd, uint8_t digest[32]) {
    struct stat image;
    return fstat(fd, &image) == 0 && S_ISREG(image.st_mode) && image.st_size > 0 &&
        image.st_size <= RT_HAL_PIN_IMAGE_MAX_BYTES && pin_fd_sha256(fd, image.st_size, digest);
}

static SplArray* pin_digest_value(const uint8_t digest[32]) {
    SplArray* result = rt_array_new(32);
    if (!result) return NULL;
    for (int i = 0; i < 32; i++)
        if (!rt_array_push(result, rt_value_int(digest[i]))) { rt_array_free(result); return NULL; }
    return result;
}

/* Capture the closure of this slot, including the distinction between an
 * executable-only pin and a private RUNPATH with no private dependencies. */
static bool pin_identity_snapshot(int64_t handle, int* private_class, char** lines) {
    *private_class = 0;
    *lines = NULL;
    if (pthread_mutex_lock(&s_pinned_executables_lock) != 0) return false;
    bool found = false;
    for (int i = 0; i < RT_PINNED_EXEC_MAX; i++) {
        const struct RtPinnedExecutable* pin = &s_pinned_executables[i];
        if (pin->handle != (uint64_t)handle) continue;
        *private_class = pin->private_class;
        if (pin->lib_identity) *lines = strdup(pin->lib_identity);
        found = !pin->lib_identity || *lines;
        break;
    }
    pthread_mutex_unlock(&s_pinned_executables_lock);
    return found;
}

/* A file path alone is no proof of the producer's loaded dependency. Hash
 * only after the opened file matches the kernel's mapping device and inode.
 * The closed pin manifest supplies the comparison digest. */
static bool pin_map_matches(const char* path, unsigned int device_major,
                            unsigned int device_minor, unsigned long long inode,
                            const char* expected) {
    int fd = open(path, O_RDONLY | O_CLOEXEC | O_NOFOLLOW);
    if (fd < 0) return false;
    struct stat st;
    uint8_t digest[32];
    bool ok = fstat(fd, &st) == 0 && major(st.st_dev) == device_major &&
        minor(st.st_dev) == device_minor && (unsigned long long)st.st_ino == inode &&
        pin_image_sha256(fd, digest);
    close(fd);
    if (!ok) return false;
    const char hex[] = "0123456789abcdef";
    for (int i = 0; i < 32; i++)
        if (expected[2 * i] != hex[digest[i] >> 4] ||
            expected[2 * i + 1] != hex[digest[i] & 0x0f]) return false;
    return true;
}

typedef struct RtPinLoadedLib {
    const char* name;
    const char* digest;
    uintptr_t load_address;
    bool loaded;
    bool matched;
} RtPinLoadedLib;

typedef struct RtPinLoadedSet {
    RtPinLoadedLib libs[RT_PIN_MAX_LIBS];
    int count;
} RtPinLoadedSet;

static int pin_note_loaded_library(struct dl_phdr_info* info, size_t size, void* context) {
    (void)size;
    RtPinLoadedSet* set = context;
    const char* path = info->dlpi_name;
    if (!path || !*path) return 0;
    const char* slash = strrchr(path, '/');
    const char* name = slash ? slash + 1 : path;
    for (int i = 0; i < set->count; i++) {
        RtPinLoadedLib* lib = &set->libs[i];
        if (strcmp(lib->name, name)) continue;
        if (lib->loaded) return 1;
        for (int j = 0; j < info->dlpi_phnum; j++) {
            const ElfW(Phdr)* header = &info->dlpi_phdr[j];
            if (header->p_type != PT_LOAD || header->p_offset != 0 || !header->p_filesz) continue;
            lib->load_address = (uintptr_t)info->dlpi_addr + (uintptr_t)header->p_vaddr;
            lib->loaded = true;
            return 0;
        }
        return 1;
    }
    /* A missing bundle file must not silently select a different system
     * object. Include every loaded partition library in the producer pin. */
    return strncmp(name, "libsimple-", 10) == 0;
}

static bool pin_matches_loaded_private_libraries(char* manifest) {
    RtPinLoadedSet set = {0};
    for (char* row = manifest; row && *row; ) {
        char* separator = strchr(row, ' '), *end = strchr(row, '\n');
        if (!separator || !end || end - separator != 65 || set.count == RT_PIN_MAX_LIBS) return false;
        *separator = '\0';
        RtPinLoadedLib* lib = &set.libs[set.count++];
        lib->name = row;
        lib->digest = separator + 1;
        row = end + 1;
    }
    if (dl_iterate_phdr(pin_note_loaded_library, &set)) return false;
    for (int i = 0; i < set.count; i++)
        if (!set.libs[i].loaded) return false;

    FILE* maps = fopen("/proc/self/maps", "r");
    if (!maps) return false;
    char line[PATH_MAX + 256];
    bool ok = true;
    while (ok && fgets(line, sizeof(line), maps)) {
        unsigned long start, end, offset;
        unsigned int device_major, device_minor;
        unsigned long long inode;
        char mode[5];
        int path_offset = 0;
        char* newline = strchr(line, '\n');
        if (!newline || sscanf(line, "%lx-%lx %4s %lx %x:%x %llu %n",
                &start, &end, mode, &offset, &device_major, &device_minor, &inode, &path_offset) != 7) {
            ok = false;
            break;
        }
        if (offset != 0 || !inode || path_offset <= 0 || line[path_offset] != '/') continue;
        *newline = '\0';
        const char* path = line + path_offset;
        for (int i = 0; ok && i < set.count; i++) {
            RtPinLoadedLib* lib = &set.libs[i];
            if (lib->load_address < start || lib->load_address >= end) continue;
            ok = !lib->matched && pin_map_matches(path, device_major, device_minor, inode, lib->digest);
            lib->matched = ok;
        }
    }
    if (ferror(maps)) ok = false;
    fclose(maps);
    for (int i = 0; ok && i < set.count; i++) ok = set.libs[i].matched;
    return ok;
}

/* Worker source-closure receipts bind the main executable's SHA-256. For a
 * dynlib producer, report that SHA only after the pin's sealed members match
 * those loaded by the calling compiler. V4 gets the independent bundle SHA. */
SplArray* rt_process_pinned_executable_producer_sha256_value(int64_t handle) {
    int fd = (int)rt_process_acquire_pinned_executable(handle);
    if (fd < 0) return NULL;
    uint8_t digest[32];
    bool ok = pin_image_sha256(fd, digest);
    close(fd);
    int private_class;
    char* lines;
    if (!ok || !pin_identity_snapshot(handle, &private_class, &lines)) return NULL;
    if (private_class) {
        int current = open("/proc/self/exe", O_RDONLY | O_CLOEXEC);
        uint8_t current_digest[32];
        ok = current >= 0 && pin_image_sha256(current, current_digest) &&
            !memcmp(digest, current_digest, sizeof(digest)) &&
            pin_matches_loaded_private_libraries(lines);
        if (current >= 0) close(current);
    }
    free(lines);
    return ok ? pin_digest_value(digest) : NULL;
}

/* A private library pin includes each sealed soname and member SHA-256 in
 * preload order. Executable-only pins keep the historical digest. */
SplArray* rt_process_pinned_executable_sha256_value(int64_t handle) {
    int fd = (int)rt_process_acquire_pinned_executable(handle);
    if (fd < 0) return NULL;
    uint8_t digest[32];
    bool ok = pin_image_sha256(fd, digest);
    close(fd);
    int private_class;
    char* lines;
    if (!ok || !pin_identity_snapshot(handle, &private_class, &lines)) return NULL;
    if (lines) {
        size_t length = sizeof("simple-pin-closure-v1\n") + 65 + strlen(lines);
        char* closure = malloc(length);
        if (!closure) { free(lines); return NULL; }
        int used = snprintf(closure, length, "simple-pin-closure-v1\n");
        for (int i = 0; i < 32; i++) used += snprintf(closure + used, length - (size_t)used, "%02x", digest[i]);
        snprintf(closure + used, length - (size_t)used, "\n%s", lines);
        owned_sha256((const uint8_t*)closure, strlen(closure), digest);
        free(closure);
        free(lines);
    }
    return pin_digest_value(digest);
}

bool rt_process_close_pinned_executable_owned(int64_t handle) {
    if (handle <= 0 || pthread_mutex_lock(&s_pinned_executables_lock) != 0)
        return false;
    int fd = -1;
    RtPinLibSet libs; libs.count = 0; libs.identity = NULL;
    for (int i = 0; i < RT_PINNED_EXEC_MAX; i++) {
        if (s_pinned_executables[i].handle == (uint64_t)handle) {
            fd = s_pinned_executables[i].fd;
            libs.count = s_pinned_executables[i].lib_count;
            for (int j = 0; j < libs.count; j++) libs.fds[j] = s_pinned_executables[i].lib_fds[j];
            libs.identity = s_pinned_executables[i].lib_identity;
            memset(&s_pinned_executables[i], 0, sizeof(s_pinned_executables[i]));
            break;
        }
    }
    pthread_mutex_unlock(&s_pinned_executables_lock);
    pin_lib_set_close(&libs);
    return fd >= 0 && close(fd) == 0;
}

/* Copy `size` bytes of `source` into a memfd and seal it (0500, all four
 * seals). Returns the sealed fd or -1. */
static int pin_seal_copy(int source, off_t size, const char* name) {
    int pinned = (int)syscall(SYS_memfd_create, name, 0x0003U);
    if (pinned < 0) return -1;
    uint8_t buffer[65536];
    off_t copied = 0;
    for (;;) {
        ssize_t count = read(source, buffer, sizeof(buffer));
        if (count == 0) break;
        if (count < 0) {
            if (errno == EINTR) continue;
            close(pinned); return -1;
        }
        if (copied > size - count) { close(pinned); errno = EFBIG; return -1; }
        ssize_t offset = 0;
        while (offset < count) {
            ssize_t written = write(pinned, buffer + offset, (size_t)(count - offset));
            if (written < 0 && errno == EINTR) continue;
            if (written <= 0) { close(pinned); return -1; }
            offset += written;
        }
        copied += count;
    }
    struct stat pinned_stat;
    if (copied != size || lseek(pinned, 0, SEEK_SET) < 0 || fchmod(pinned, 0500) != 0 ||
        fcntl(pinned, F_ADD_SEALS, RT_PIN_SEALS) != 0 ||
        fstat(pinned, &pinned_stat) != 0 || pinned_stat.st_size != copied || !pin_fd_fully_sealed(pinned)) {
        close(pinned); return -1;
    }
    return pinned;
}

/* Canonical directory of an open directory fd (Linux /proc readlink; no
 * realpath, which this translation unit's feature macros do not expose). */
static int pin_dir_canonical(int dirfd, char out[PATH_MAX]) {
    char link[64];
    snprintf(link, sizeof(link), "/proc/self/fd/%d", dirfd);
    ssize_t n = readlink(link, out, PATH_MAX - 1);
    if (n <= 0 || out[0] != '/') return 0;
    out[n] = '\0';
    return 1;
}

static int pin_dir_within(const char* dir, const char* root) {
    size_t length = strlen(root);
    if (length == 1 && root[0] == '/') return 1;
    return strncmp(dir, root, length) == 0 && (dir[length] == '\0' || dir[length] == '/');
}

/* glibc's own components must come from the system next to the PT_INTERP
 * loader they were built with; a private copy beside the executable is the
 * classic shadowing injection, so the private-library class refuses it. */
static int pin_is_c_runtime_soname(const char* name) {
    static const char* const stems[] = {"libc.so", "libm.so", "libmvec.so", "libpthread.so", "libdl.so",
        "librt.so", "libresolv.so", "libutil.so", "libanl.so", "libnsl.so", "libcrypt.so",
        "libthread_db.so", "libBrokenLocale.so", "libnss_", "ld-linux", "ld64.so", "ld.so"};
    for (size_t i = 0; i < sizeof(stems) / sizeof(stems[0]); i++)
        if (strncmp(name, stems[i], strlen(stems[i])) == 0) return 1;
    return 0;
}

/* One private library: a regular ELF64 ET_DYN of the executable's machine,
 * SONAME exactly the DT_NEEDED name it was found for, its own search path held
 * to the same $ORIGIN-only rule. */
static bool pin_private_lib_ok(int fd, off_t size, uint16_t machine, const char* name, HalElfDyn* d) {
    Elf64_Ehdr eh;
    memset(d, 0, sizeof(*d));
    if (!hal_elf64_header(fd, size, &eh) || eh.e_type != ET_DYN || eh.e_machine != machine) return false;
    if (!hal_elf64_dyn_scan(fd, size, &eh, d)) { hal_elf_dyn_free(d); return false; }
    const char* soname = d->soname_count == 1 ? hal_elf_dyn_string(d, d->soname) : NULL;
    if (!soname || strcmp(soname, name) != 0 || !hal_elf_dyn_search_ok(d, 1)) { hal_elf_dyn_free(d); return false; }
    return true;
}

/* Walks the DT_NEEDED closure of a private-library image breadth first, the
 * order the loader maps it. A name is looked up in each $ORIGIN entry of the
 * object that needs it, $ORIGIN being that object's own canonical directory.
 * A directory must canonicalise inside the executable's directory; a library
 * found there is opened O_NOFOLLOW (a symlink is refused, not followed),
 * validated, sealed, and validated again from the sealed copy, whose own
 * DT_NEEDED and RUNPATH continue the walk. A name found in no $ORIGIN entry
 * is left to the system loader paths exactly as in the system-loader class.
 * Any other outcome refuses the whole pin. `why` names the refusal. */
static bool pin_private_closure(int exe_fd, off_t exe_size, const char* exe_dir, RtPinLibSet* set,
                                const char** why) {
    struct { char dir[PATH_MAX]; HalElfDyn dyn; char name[256]; } *objects = NULL;
    int object_count = 0;
    bool ok = false;
    Elf64_Ehdr eh;
    *why = "executable dynamic section";
    objects = calloc(RT_PIN_MAX_LIBS + 1, sizeof(*objects));
    if (!objects || !hal_elf64_header(exe_fd, exe_size, &eh) ||
        !hal_elf64_dyn_scan(exe_fd, exe_size, &eh, &objects[0].dyn)) goto done;
    object_count = 1;
    snprintf(objects[0].dir, PATH_MAX, "%s", exe_dir);
    for (int index = 0; index < object_count; index++) {
        HalElfDyn* owner = &objects[index].dyn;
        const char* runpath = owner->runpath_count ? hal_elf_dyn_string(owner, owner->runpath) : NULL;
        for (size_t n = 0; n < owner->needed_count; n++) {
            const char* name = hal_elf_dyn_string(owner, owner->needed[n]);
            *why = "DT_NEEDED name";
            if (!name || strlen(name) >= sizeof(objects[0].name)) goto done;
            int known = 0;
            for (int k = 1; k < object_count && !known; k++) known = strcmp(objects[k].name, name) == 0;
            if (known || !runpath) continue;
            const char* p = runpath;
            for (;;) {
                const char* end = strchr(p, ':');
                size_t length = end ? (size_t)(end - p) : strlen(p);
                char candidate[PATH_MAX];
                if ((size_t)snprintf(candidate, sizeof(candidate), "%s%.*s", objects[index].dir,
                                     (int)(length - 7), p + 7) >= sizeof(candidate)) { *why = "path length"; goto done; }
                int dirfd = open(candidate, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
                if (dirfd < 0) {
                    if (errno != ENOENT && errno != ENOTDIR) { *why = "RUNPATH directory unreadable"; goto done; }
                } else {
                    char canonical[PATH_MAX];
                    if (!pin_dir_canonical(dirfd, canonical) || !pin_dir_within(canonical, exe_dir)) {
                        close(dirfd); *why = "RUNPATH directory outside the executable directory"; goto done;
                    }
                    int lib = openat(dirfd, name, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
                    int lib_errno = errno;
                    close(dirfd);
                    if (lib < 0 && lib_errno != ENOENT) { *why = "private library is a symlink or unreadable"; goto done; }
                    if (lib >= 0 && pin_is_c_runtime_soname(name)) {
                        close(lib); *why = "a C runtime library (libc/libm/ld.so family) in an $ORIGIN directory"; goto done;
                    }
                    if (lib >= 0) {
                        struct stat ls; HalElfDyn probe;
                        *why = "private library not admissible";
                        if (fstat(lib, &ls) != 0 || !S_ISREG(ls.st_mode) || ls.st_size <= 0 ||
                            ls.st_size > RT_HAL_PIN_IMAGE_MAX_BYTES) { close(lib); goto done; }
                        if (!pin_private_lib_ok(lib, ls.st_size, eh.e_machine, name, &probe)) { close(lib); goto done; }
                        hal_elf_dyn_free(&probe);
                        if (object_count > RT_PIN_MAX_LIBS) { close(lib); *why = "too many private libraries"; goto done; }
                        int sealed = pin_seal_copy(lib, ls.st_size, "simple-rthal-lib");
                        close(lib);
                        if (sealed < 0) { *why = "private library seal"; goto done; }
                        set->fds[set->count++] = sealed;
                        if (!pin_private_lib_ok(sealed, ls.st_size, eh.e_machine, name, &objects[object_count].dyn)) goto done;
                        snprintf(objects[object_count].dir, PATH_MAX, "%s", canonical);
                        snprintf(objects[object_count].name, sizeof(objects[0].name), "%s", name);
                        object_count++;
                        break;
                    }
                }
                if (!end) break;
                p = end + 1;
            }
        }
    }
    ok = true;
done:
    for (int i = 0; objects && i <= RT_PIN_MAX_LIBS; i++) hal_elf_dyn_free(&objects[i].dyn);
    /* The pinning process's own loader steering must not disagree with the
     * closure: LD_PRELOAD (any) or an LD_LIBRARY_PATH entry (searched before
     * DT_RUNPATH; empty = cwd) holding a file named like a private library
     * means the producer this process admitted is not the set sealed here. */
    if (ok && object_count > 1) {
        const char* preload = getenv("LD_PRELOAD");
        const char* search = getenv("LD_LIBRARY_PATH");
        if (preload && preload[0]) { ok = false; *why = "LD_PRELOAD is set in the pinning process"; }
        for (const char* p = search; ok && p; ) {
            const char* end = strpbrk(p, ":;");
            size_t length = end ? (size_t)(end - p) : strlen(p);
            for (int i = 1; ok && i < object_count; i++) {
                char probe[PATH_MAX];
                int n = length ? snprintf(probe, sizeof(probe), "%.*s/%s", (int)length, p, objects[i].name)
                               : snprintf(probe, sizeof(probe), "%s", objects[i].name);
                struct stat ps;
                if (n < 0 || (size_t)n >= sizeof(probe) || lstat(probe, &ps) == 0) {
                    ok = false; *why = "LD_LIBRARY_PATH in the pinning process shadows a private library";
                }
            }
            p = end ? end + 1 : NULL;
        }
    }
    if (ok && object_count > 1) {
        size_t cap = (size_t)(object_count - 1) * (sizeof(objects[0].name) + 66) + 1, used = 0;
        set->identity = (char*)malloc(cap);
        if (!set->identity) { ok = false; *why = "private library identity"; }
        for (int i = 1; ok && i < object_count; i++) {
            uint8_t digest[32]; struct stat ls;
            if (fstat(set->fds[i - 1], &ls) != 0 || !pin_fd_sha256(set->fds[i - 1], ls.st_size, digest)) { ok = false; *why = "private library digest"; break; }
            used += (size_t)snprintf(set->identity + used, cap - used, "%s ", objects[i].name);
            for (int b = 0; b < 32; b++) used += (size_t)snprintf(set->identity + used, cap - used, "%02x", digest[b]);
            used += (size_t)snprintf(set->identity + used, cap - used, "\n");
            fprintf(stderr, "[rt-pin]   private library %s sha256=%.64s (%s)\n", objects[i].name,
                    set->identity + used - 65, objects[i].dir);
        }
    }
    free(objects);
    return ok;
}

/* Linux-only race-free executable pinning for the RT/HAL comparator host.
 * The caller hashes /proc/self/fd/<returned-fd>; later spawns execute this same
 * open file description with fexecve, so pathname replacement cannot change
 * the admitted image. The descriptor remains caller-owned and reusable.
 * `set` is NULL for the raw pin, which has no slot to carry private libraries
 * and so still refuses every DT_RUNPATH image. */
static int pin_image(const char* canonical_path, RtPinLibSet* set) {
    if (set) memset(set, 0, sizeof(*set));
    if (!canonical_path || canonical_path[0] != '/') return -1;
    int allow_private = set != NULL;
    int source = open(canonical_path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
    if (source < 0) return -1;
    struct stat st;
    memset(&st, 0, sizeof(st));
    if (fstat(source, &st) != 0 || !S_ISREG(st.st_mode) ||
        st.st_size <= 0 || st.st_size > RT_HAL_PIN_IMAGE_MAX_BYTES ||
        (st.st_mode & (S_IXUSR | S_IXGRP | S_IXOTH)) == 0 ||
        !hal_pinnable_elf_fd(source, st.st_size, NULL, allow_private)) {
        /* Say why, mirroring the admission line: a bare "pin was rejected"
         * upstream gives no clue which rule refused the image. */
        fprintf(stderr, "[rt-pin] refused: %s (size %lld, limit %lld, or not an admissible "
                "executable ELF): %s\n",
                (S_ISREG(st.st_mode) && st.st_size > RT_HAL_PIN_IMAGE_MAX_BYTES) ? "image too large"
                                                                                  : "image not admissible",
                (long long)st.st_size, (long long)RT_HAL_PIN_IMAGE_MAX_BYTES, canonical_path);
        close(source);
        return -1;
    }
    int pinned = pin_seal_copy(source, st.st_size, "simple-rthal");
    close(source);
    char loader[PATH_MAX];
    struct stat pinned_stat;
    if (pinned < 0 || fstat(pinned, &pinned_stat) != 0 ||
        !hal_pinnable_elf_fd(pinned, pinned_stat.st_size, loader, allow_private)) {
        if (pinned >= 0) close(pinned);
        return -1;
    }
    if (allow_private) {
        /* The class is decided from the SEALED bytes: an image with a
         * DT_RUNPATH (already held to $ORIGIN-only above) is private-class. */
        Elf64_Ehdr eh; HalElfDyn d; memset(&d, 0, sizeof(d));
        int has_runpath = hal_elf64_header(pinned, pinned_stat.st_size, &eh) &&
            hal_elf64_dyn_scan(pinned, pinned_stat.st_size, &eh, &d) && d.runpath_count == 1;
        hal_elf_dyn_free(&d);
        if (has_runpath) {
            set->private_class = 1;
            char dir_path[PATH_MAX], exe_dir[PATH_MAX];
            const char* slash = strrchr(canonical_path, '/');
            size_t length = (size_t)(slash - canonical_path);
            int dirfd = -1;
            const char* why = "executable directory";
            snprintf(dir_path, sizeof(dir_path), "%.*s", (int)(length ? length : 1), canonical_path);
            if (length < sizeof(dir_path) && (dirfd = open(dir_path, O_RDONLY | O_DIRECTORY | O_CLOEXEC)) >= 0 &&
                pin_dir_canonical(dirfd, exe_dir)) {
                close(dirfd); dirfd = -1;
                fprintf(stderr, "[rt-pin] dynlib ELF admission (private-library class): %s\n", canonical_path);
                if (pin_private_closure(pinned, pinned_stat.st_size, exe_dir, set, &why)) {
                    fprintf(stderr, "[rt-pin] dynlib ELF admitted (private-library class): main image and %d "
                            "$ORIGIN librar%s sealed; the pinned launch preloads exactly those; loader %s and "
                            "system DT_NEEDED libraries are not pinned: %s\n",
                            set->count, set->count == 1 ? "y" : "ies", loader, canonical_path);
                    return pinned;
                }
            }
            if (dirfd >= 0) close(dirfd);
            fprintf(stderr, "[rt-pin] refused: private library closure not admissible (%s): %s\n",
                    why, canonical_path);
            pin_lib_set_close(set);
            close(pinned);
            return -1;
        }
    }
    if (loader[0] != '\0') {
        /* The weaker class is never admitted silently. */
        fprintf(stderr, "[rt-pin] dynamic ELF admitted (system-loader class, Darwin parity): "
                "main image sealed and digest-bound; loader %s and its DT_NEEDED libraries "
                "are not pinned: %s\n", loader, canonical_path);
    }
    return pinned;
}

int64_t rt_process_pin_executable(const char* canonical_path) {
    return (int64_t)pin_image(canonical_path, NULL);
}

int64_t rt_process_pin_executable_owned(const char* canonical_path) {
    RtPinLibSet set;
    int raw_fd = pin_image(canonical_path, &set);
    if (raw_fd < 0) return -1;
    int owner_fd = fcntl(raw_fd, F_DUPFD_CLOEXEC, 3);
    if (owner_fd < 0) { close(raw_fd); pin_lib_set_close(&set); return -1; }
    int64_t handle = pinned_handle_install(owner_fd, &set);
    if (handle < 0) { close(owner_fd); pin_lib_set_close(&set); }
    close(raw_fd);
    return handle;
}

/* Finds the pin slot whose image memfd is `executable_fd` (same inode). */
static int pin_slot_for_fd_locked(int executable_fd) {
    struct stat image;
    if (fstat(executable_fd, &image) != 0) return -1;
    for (int i = 0; i < RT_PINNED_EXEC_MAX; i++)
        if (s_pinned_executables[i].handle != 0 && s_pinned_executables[i].dev == image.st_dev &&
            s_pinned_executables[i].ino == image.st_ino) return i;
    return -1;
}

static int rt_pin_launch_libs_for_fd(int executable_fd, RtPinLaunchLibs* out) {
    memset(out, 0, sizeof(*out));
    if (pthread_mutex_lock(&s_pinned_executables_lock) != 0) return 0;
    int slot = pin_slot_for_fd_locked(executable_fd);
    bool failed = slot < 0;
    if (!failed) {
        for (int i = 0; i < s_pinned_executables[slot].lib_count; i++) {
            int fd = fcntl(s_pinned_executables[slot].lib_fds[i], F_DUPFD_CLOEXEC, 3);
            if (fd < 0) { failed = 1; break; }
            out->fds[out->count++] = fd;
        }
    }
    pthread_mutex_unlock(&s_pinned_executables_lock);
    size_t used = (size_t)snprintf(out->preload, sizeof(out->preload), "LD_PRELOAD=");
    for (int i = 0; !failed && i < out->count; i++) {
        if (!pin_fd_fully_sealed(out->fds[i])) { failed = 1; break; }
        used += (size_t)snprintf(out->preload + used, sizeof(out->preload) - used, "%s/proc/self/fd/%d",
                                 i ? ":" : "", out->fds[i]);
        if (used >= sizeof(out->preload)) failed = 1;
    }
    if (failed) { rt_pin_launch_libs_release(out); errno = ESTALE; return 0; }
    return 1;
}

int64_t rt_process_pin_executable_owned_value(const uint8_t* path, uint64_t path_len) {
    if (!path || path_len == 0 || path_len > 4096 || path_len > SIZE_MAX - 1 ||
        path[0] != '/' || memchr(path, '\0', (size_t)path_len)) return -1;
    char* copied = (char*)malloc((size_t)path_len + 1);
    if (!copied) return -1;
    memcpy(copied, path, (size_t)path_len); copied[path_len] = '\0';
    int64_t handle = rt_process_pin_executable_owned(copied);
    free(copied);
    return handle;
}

int rt_process_close_pinned_executable_owned_value(int64_t handle) {
    return rt_process_close_pinned_executable_owned(handle) ? 1 : 0;
}
#else
/* No Linux pin in this build (another host, or a harness that owns the pin):
 * no pin ever carries private libraries, so every launch is unchanged. */
static int rt_pin_launch_libs_for_fd(int executable_fd, RtPinLaunchLibs* out) {
    (void)executable_fd; memset(out, 0, sizeof(*out)); return 1;
}
#endif /* __linux__ && !RT_OWNED_EXTERNAL_PIN */

#endif /* POSIX owner */

/* Non-POSIX hosts, plus Darwin for every family except observation V4. */
#if !(!defined(_WIN32) && (defined(__unix__) || defined(__APPLE__))) || \
    defined(RT_OWNED_DARWIN_V4)

/* --- Win32 synchronous bounded and asynchronous V2 owned families ------
 * Everything this branch does NOT implement (the V3 atomic-input family,
 * the V3 opaque-handle surface, the observation-v4 family) is deliberately
 * left to the shared fallback stubs below, so a future family added there is
 * automatically covered on Windows too. Only the definitions Win32 really
 * implements are fenced out of that fallback, via
 * RT_OWNED_WIN32_SYNC_IMPLEMENTED. */
#if defined(_WIN32)

/* ---------------------------------------------------------------------------
 * Win32 bounded child capsule.
 *
 * Until 2026-09-13 the guard above was the ONLY non-stub branch, so on Windows
 * every bounded spawn fell into the ENOTSUP `#else` and returned rc=-1 with
 * runtime_error=ENOTSUP. That is the root cause of the ctx_tools /
 * ctx_batch_scale / token_stats spec failures and of check-mcp-native-smoke:
 * `run_in_execution_resource_scope` (src/lib/nogc_sync_mut/io/resource_scope.spl)
 * calls rt_process_run_owned_observed_bounded_value, which could never run a
 * child at all.
 *
 * This branch implements the SYNCHRONOUS bounded family
 * (`rt_process_run_owned_bounded`, `..._observed_bounded`, and the two
 * `*_value` ABI wrappers) — the family the failing specs actually reach. The
 * asynchronous V2 token leases are implemented in the private include below.
 * The opaque V3 facade, sealed pins and observation V4 retain ENOTSUP until their
 * stronger contracts have a Windows provider.
 *
 * Bounded semantics are provided by a job object rather than a process group:
 * JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE means the whole child tree dies with the
 * job, which is Windows' equivalent of the POSIX branch's kill-the-group
 * behaviour, and TerminateJobObject is the deadline action.
 * ------------------------------------------------------------------------- */

#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#include "platform/spl_win_utf16_private.h"
#include "platform/windows_batch_args_private.h"
#include "platform/windows_program_resolve_private.h"
#include "platform/win_crash_mode_private.h"
#include <errno.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

#define RT_OWNED_POST_REAP_DRAIN_MS 100
#define RT_OWNED_ABI_MAX_TIMEOUT_MS 3600000
#define RT_OWNED_ABI_MAX_OUTPUT_BYTES (16U * 1024U * 1024U)
#ifndef RT_OWNED_HOST_MALLOC
#define RT_OWNED_HOST_MALLOC malloc
#define RT_OWNED_HOST_CALLOC calloc
#define RT_OWNED_HOST_FREE free
#endif

/* One pipe end pair plus the capped capture state for that stream. */
typedef struct OwnedWinStream {
    HANDLE read_end;
    HANDLE write_end;
    char* buf;
    uint64_t cap;      /* buffer capacity in bytes, including the NUL slot */
    uint64_t limit;    /* policy cap, which may be smaller than the buffer */
    uint64_t seen;     /* total bytes the child produced */
    uint64_t kept;     /* bytes actually retained in buf */
    int truncated;
} OwnedWinStream;

/* Writes `count` backslashes at dst[*w] (when dst is non-NULL) and advances *w. */
static void owned_win_put_backslashes(char* dst, size_t* w, size_t count) {
    for (size_t i = 0; i < count; i++) {
        if (dst) dst[*w] = '\\';
        (*w)++;
    }
}

/* CommandLineToArgvW inverse. Returns the byte count written (or that WOULD be
 * written when dst is NULL). Getting this wrong is the classic Windows spawn
 * bug: a path containing a space silently splits into two arguments. */
static size_t owned_win_quote_arg(const char* arg, char* dst) {
    size_t w = 0;
    int need_quote = (arg[0] == '\0');
    const char* scan = arg;
    while (*scan && !need_quote) {
        if (*scan == ' ' || *scan == '\t' || *scan == '\n' || *scan == '\v' || *scan == '"') {
            need_quote = 1;
        }
        scan++;
    }
    if (!need_quote) {
        size_t n = strlen(arg);
        if (dst) memcpy(dst, arg, n);
        return n;
    }
    if (dst) dst[w] = '"';
    w++;
    const char* p = arg;
    for (;;) {
        size_t bs = 0;
        while (*p == '\\') { bs++; p++; }
        if (*p == '\0') {
            /* Backslashes immediately before the closing quote are doubled. */
            owned_win_put_backslashes(dst, &w, bs * 2);
            break;
        }
        if (*p == '"') {
            owned_win_put_backslashes(dst, &w, bs * 2 + 1);
            if (dst) dst[w] = '"';
            w++;
            p++;
        } else {
            owned_win_put_backslashes(dst, &w, bs);
            if (dst) dst[w] = *p;
            w++;
            p++;
        }
    }
    if (dst) dst[w] = '"';
    w++;
    return w;
}

/* argv[0] is the program; the caller guarantees a NULL terminator.
 * The program token is written with `\` separators: cmd.exe scans its whole
 * raw command line for switches, ignoring quotes, so `C:/Windows/System32/
 * cmd.exe /c ...` matches `/c` inside `/cmd.exe` and runs `md.exe ...`
 * ("The syntax of the command is incorrect."). The application name is
 * resolved separately (owned_win_resolve_exe), so only the token changes. */
static char* owned_win_build_cmdline(const char* const* argv) {
    size_t total = 0;
    for (size_t i = 0; argv[i]; i++) {
        if (i) total += 1;
        total += owned_win_quote_arg(argv[i], NULL);
    }
    char* line = (char*)RT_OWNED_HOST_MALLOC(total + 1);
    if (!line) return NULL;
    size_t w = 0;
    for (size_t i = 0; argv[i]; i++) {
        if (i) line[w++] = ' ';
        size_t start = w;
        w += owned_win_quote_arg(argv[i], line + w);
        if (i == 0) {
            for (size_t k = start; k < w; k++) if (line[k] == '/') line[k] = '\\';
        }
    }
    line[w] = '\0';
    return line;
}

static WCHAR* owned_win_widen(const char* s) {
    return spl_win_utf8_to_wide(s, -1, 0, RT_OWNED_HOST_MALLOC, RT_OWNED_HOST_FREE, NULL);
}

/* Copy the parent environment into a double-NUL UTF-16 block while stripping
 * _SIMPLE_STACK_SET (case-insensitive per Windows env rules), matching
 * win_filtered_environment / win_piped_strip_stack_env_v1 in runtime_process.c.
 * Returns NULL on OS/allocation failure or size overflow so callers fail closed
 * instead of passing NULL to CreateProcessW and leaking the marker. */
static WCHAR* owned_win_child_environment(void) {
    static const WCHAR hidden[] = L"_SIMPLE_STACK_SET=";
    const size_t hidden_len = sizeof(hidden) / sizeof(hidden[0]) - 1;
    const size_t max_units = SIZE_MAX / sizeof(WCHAR);
    LPWCH source = GetEnvironmentStringsW();
    if (!source) return NULL;
    size_t total = 0;
    for (const WCHAR* entry = source; *entry; ) {
        size_t len = wcslen(entry);
        if (_wcsnicmp(entry, hidden, hidden_len) != 0) {
            if (total > max_units - 2 || len >= max_units - 2 - total) {
                FreeEnvironmentStringsW(source);
                return NULL;
            }
            total += len + 1;
        }
        entry += len + 1;
    }
    /* Double-NUL terminator: allocate at least two NULs even when empty. */
    size_t alloc_units = total == 0 ? 2 : total + 1;
    WCHAR* filtered = (WCHAR*)RT_OWNED_HOST_CALLOC(alloc_units, sizeof(WCHAR));
    if (filtered) {
        WCHAR* out = filtered;
        for (const WCHAR* entry = source; *entry; ) {
            size_t len = wcslen(entry);
            if (_wcsnicmp(entry, hidden, hidden_len) != 0) {
                memcpy(out, entry, (len + 1) * sizeof(WCHAR));
                out += len + 1;
            }
            entry += len + 1;
        }
    }
    FreeEnvironmentStringsW(source);
    return filtered;
}

static int owned_win_is_file(const WCHAR* p) {
    DWORD a = GetFileAttributesW(p);
    return a != INVALID_FILE_ATTRIBUTES && !(a & FILE_ATTRIBUTE_DIRECTORY);
}

/* Resolve an explicit application path, or NULL to let CreateProcessW do its
 * own PATH search from the command line (the right answer for a bare `node` or
 * `cmd`). CreateProcess does NOT append `.exe` to a path that already contains
 * a separator, so a caller passing `bin/simple` must be probed for
 * `bin/simple.exe` here — the runtime twin of the wrapper `.exe` gap. */
static WCHAR* owned_win_resolve_exe(const char* cmd) {
    int has_sep = (strchr(cmd, '/') != NULL) || (strchr(cmd, '\\') != NULL) ||
                  (strchr(cmd, ':') != NULL);
    if (!has_sep) {
        /* Bare name: PATH only, .exe/.com only. CreateProcessW / SearchPathW
         * would also search the application and CURRENT directory, so a
         * planted ./rg.exe could shadow rg (windows_program_resolve_private.h).
         * Batch files are deliberately not found here: the batch gate checks
         * `cmd`, so a bare name must never silently become a .bat. */
        char* found = win_resolve_program_exts(cmd, ".EXE;.COM");
        if (!found) return NULL;
        WCHAR* wf = owned_win_widen(found);
        free(found);
        return wf;
    }
    WCHAR* w = owned_win_widen(cmd);
    if (!w) return NULL;
    for (WCHAR* q = w; *q; q++) {
        if (*q == L'/') *q = L'\\';
    }
    if (owned_win_is_file(w)) return w;
    size_t n = wcslen(w);
    WCHAR* w2 = (WCHAR*)RT_OWNED_HOST_MALLOC((n + 5) * sizeof(WCHAR));
    if (w2) {
        memcpy(w2, w, n * sizeof(WCHAR));
        w2[n] = L'.'; w2[n + 1] = L'e'; w2[n + 2] = L'x'; w2[n + 3] = L'e'; w2[n + 4] = L'\0';
        if (owned_win_is_file(w2)) {
            RT_OWNED_HOST_FREE(w);
            return w2;
        }
        RT_OWNED_HOST_FREE(w2);
    }
    RT_OWNED_HOST_FREE(w);
    /* No such file: the caller reports ENOENT. */
    return NULL;
}

static void owned_win_close(HANDLE* h) {
    if (*h && *h != INVALID_HANDLE_VALUE) {
        CloseHandle(*h);
        *h = NULL;
    }
}

/* Drain one bounded quantum from one pipe. Anonymous pipes have no
 * overlapped mode, so PeekNamedPipe is what keeps this single-threaded loop
 * from blocking in ReadFile. Returns 0 when the pipe reached EOF. */
static int owned_win_drain(OwnedWinStream* s) {
    if (!s->read_end) return 0;
    DWORD remaining = 64U * 1024U;
    while (remaining > 0) {
        DWORD avail = 0;
        if (!PeekNamedPipe(s->read_end, NULL, 0, NULL, &avail, NULL)) {
            owned_win_close(&s->read_end);
            return 0;
        }
        if (avail == 0) return 1;
        char chunk[4096];
        DWORD want = avail > (DWORD)sizeof(chunk) ? (DWORD)sizeof(chunk) : avail;
        if (want > remaining) want = remaining;
        DWORD got = 0;
        if (!ReadFile(s->read_end, chunk, want, &got, NULL) || got == 0) {
            owned_win_close(&s->read_end);
            return 0;
        }
        s->seen += got;
        remaining -= got;
        if (s->cap > 0) {
            uint64_t buffer_room = s->cap - 1 - s->kept;
            uint64_t policy_room = s->kept < s->limit ? s->limit - s->kept : 0;
            uint64_t room = buffer_room < policy_room ? buffer_room : policy_room;
            uint64_t take = got < room ? (uint64_t)got : room;
            if (take) {
                memcpy(s->buf + s->kept, chunk, (size_t)take);
                s->kept += take;
            }
            if ((uint64_t)got > take) s->truncated = 1;
        } else {
            s->truncated = 1;
        }
    }
    /* A continuously writing descendant must yield to leader/deadline checks
     * and the other stream, including during the final best-effort drain. */
    return 1;
}

static int64_t owned_win_filetime_ms(const FILETIME* ft) {
    ULARGE_INTEGER u;
    u.LowPart = ft->dwLowDateTime;
    u.HighPart = ft->dwHighDateTime;
    return (int64_t)(u.QuadPart / 10000ULL); /* 100ns ticks -> ms */
}

static int64_t owned_win_large_int_ms(LARGE_INTEGER li) {
    if (li.QuadPart <= 0) return 0;
    return (int64_t)(li.QuadPart / 10000LL);
}

#ifndef JOB_OBJECT_MSG_END_OF_JOB_TIME
#define JOB_OBJECT_MSG_END_OF_JOB_TIME 1
#endif
#ifndef JOB_OBJECT_MSG_END_OF_PROCESS_TIME
#define JOB_OBJECT_MSG_END_OF_PROCESS_TIME 2
#endif
#ifndef JOB_OBJECT_MSG_ACTIVE_PROCESS_LIMIT
#define JOB_OBJECT_MSG_ACTIVE_PROCESS_LIMIT 3
#endif
#ifndef JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO
#define JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO 4
#endif
#ifndef JOB_OBJECT_MSG_NEW_PROCESS
#define JOB_OBJECT_MSG_NEW_PROCESS 6
#endif
#ifndef JOB_OBJECT_MSG_EXIT_PROCESS
#define JOB_OBJECT_MSG_EXIT_PROCESS 7
#endif
#ifndef JOB_OBJECT_MSG_ABNORMAL_EXIT_PROCESS
#define JOB_OBJECT_MSG_ABNORMAL_EXIT_PROCESS 8
#endif
#ifndef JOB_OBJECT_MSG_PROCESS_MEMORY_LIMIT
#define JOB_OBJECT_MSG_PROCESS_MEMORY_LIMIT 9
#endif
#ifndef JOB_OBJECT_MSG_JOB_MEMORY_LIMIT
#define JOB_OBJECT_MSG_JOB_MEMORY_LIMIT 10
#endif

#define OWNED_WIN_SYNC_SLOTS 16
typedef struct OwnedWinSyncSlot {
    int active;
    uint64_t generation;
    int64_t pid;
    uint64_t identity;
    HANDLE job;
    int cancel_requested;
} OwnedWinSyncSlot;

static SRWLOCK owned_win_sync_lock = SRWLOCK_INIT;
static OwnedWinSyncSlot owned_win_sync_slots[OWNED_WIN_SYNC_SLOTS];

static int owned_win_sync_register(int64_t pid, uint64_t identity, HANDLE job,
                                   uint64_t* slot_out, uint64_t* gen_out) {
    AcquireSRWLockExclusive(&owned_win_sync_lock);
    for (int i = 0; i < OWNED_WIN_SYNC_SLOTS; i++) {
        if (!owned_win_sync_slots[i].active) {
            uint64_t next = owned_win_sync_slots[i].generation + 1;
            if (next == 0) next = 1;
            owned_win_sync_slots[i].active = 1;
            owned_win_sync_slots[i].generation = next;
            owned_win_sync_slots[i].pid = pid;
            owned_win_sync_slots[i].identity = identity;
            owned_win_sync_slots[i].job = job;
            owned_win_sync_slots[i].cancel_requested = 0;
            *slot_out = (uint64_t)i;
            *gen_out = next;
            ReleaseSRWLockExclusive(&owned_win_sync_lock);
            return 1;
        }
    }
    ReleaseSRWLockExclusive(&owned_win_sync_lock);
    return 0;
}

static void owned_win_sync_unregister(uint64_t slot, uint64_t gen) {
    if (slot >= OWNED_WIN_SYNC_SLOTS || gen == 0) return;
    AcquireSRWLockExclusive(&owned_win_sync_lock);
    if (owned_win_sync_slots[slot].active && owned_win_sync_slots[slot].generation == gen) {
        owned_win_sync_slots[slot].active = 0;
        owned_win_sync_slots[slot].pid = 0;
        owned_win_sync_slots[slot].identity = 0;
        owned_win_sync_slots[slot].job = NULL;
        owned_win_sync_slots[slot].cancel_requested = 0;
    }
    ReleaseSRWLockExclusive(&owned_win_sync_lock);
}

static int owned_win_sync_cancel_requested(uint64_t slot, uint64_t gen) {
    if (slot >= OWNED_WIN_SYNC_SLOTS || gen == 0) return 0;
    AcquireSRWLockShared(&owned_win_sync_lock);
    int requested = (owned_win_sync_slots[slot].active &&
                     owned_win_sync_slots[slot].generation == gen &&
                     owned_win_sync_slots[slot].cancel_requested) ? 1 : 0;
    ReleaseSRWLockShared(&owned_win_sync_lock);
    return requested;
}

static void owned_win_drain_iocp(HANDLE iocp, DWORD first_wait_ms,
                                 uint64_t* limit_violations,
                                 int64_t* live_procs, int64_t* peak_live_procs,
                                 int* active_zero_seen) {
    if (!iocp) return;
    DWORD wait = first_wait_ms;
    for (;;) {
        DWORD msg = 0;
        ULONG_PTR key = 0;
        LPOVERLAPPED ov = NULL;
        BOOL ok = GetQueuedCompletionStatus(iocp, &msg, &key, &ov, wait);
        wait = 0;
        if (!ok && !ov) break;
        switch (msg) {
        case JOB_OBJECT_MSG_END_OF_JOB_TIME:
        case JOB_OBJECT_MSG_END_OF_PROCESS_TIME:
            *limit_violations |= RT_PROCESS_LIMIT_VIOLATION_CPU_TIME;
            break;
        case JOB_OBJECT_MSG_ACTIVE_PROCESS_LIMIT:
            *limit_violations |= RT_PROCESS_LIMIT_VIOLATION_ACTIVE_PROCESS;
            break;
        case JOB_OBJECT_MSG_PROCESS_MEMORY_LIMIT:
            *limit_violations |= RT_PROCESS_LIMIT_VIOLATION_PROCESS_MEMORY;
            break;
        case JOB_OBJECT_MSG_JOB_MEMORY_LIMIT:
            *limit_violations |= RT_PROCESS_LIMIT_VIOLATION_JOB_MEMORY;
            break;
        case JOB_OBJECT_MSG_NEW_PROCESS:
            (*live_procs)++;
            if (*live_procs > *peak_live_procs) *peak_live_procs = *live_procs;
            break;
        case JOB_OBJECT_MSG_EXIT_PROCESS:
            if (*live_procs > 0) (*live_procs)--;
            break;
        case JOB_OBJECT_MSG_ABNORMAL_EXIT_PROCESS:
            if (*live_procs > 0) (*live_procs)--;
            *limit_violations |= RT_PROCESS_LIMIT_VIOLATION_ABNORMAL_EXIT;
            break;
        case JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO:
            if (active_zero_seen) *active_zero_seen = 1;
            break;
        default:
            break;
        }
    }
}

static bool owned_win_run_bounded_v2_impl(const char* cmd, const char* const* argv,
                                          int64_t timeout_ms, uint64_t max_output_bytes,
                                          const RtOwnedProcessLimitsV2* limits,
                                          char* out, uint64_t out_cap,
                                          char* err, uint64_t err_cap,
                                          RtOwnedProcessReceipt* receipt,
                                          RtOwnedProcessObservationV2* obs_v2) {
    rt_owned_v2_has_last_observation = 0;
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt));
    if (obs_v2) {
        memset(obs_v2, 0, sizeof(*obs_v2));
        obs_v2->version = RT_OWNED_PROCESS_OBSERVATION_V2_VERSION;
    }
    receipt->version = RT_OWNED_PROCESS_RECEIPT_VERSION;
    receipt->exit_code = -1;
    /* Validation mirrors the POSIX branch byte for byte, including
     * negative timeouts being EINVAL; zero leaves useful work unlimited. */
    if (!cmd || !argv || !argv[0] || timeout_ms < 0 ||
        (out_cap && !out) || (err_cap && !err) ||
        (limits && (limits->version != RT_OWNED_PROCESS_LIMITS_VERSION ||
                    limits->max_process_memory_bytes < 0 ||
                    limits->max_job_memory_bytes < 0 ||
                    limits->max_active_processes < 0 ||
                    limits->max_cpu_ms < 0 ||
                    limits->max_fds < 0 ||
                    limits->cancel_after_ms < 0 ||
                    (uint64_t)limits->max_process_memory_bytes > (uint64_t)SIZE_MAX ||
                    (uint64_t)limits->max_job_memory_bytes > (uint64_t)SIZE_MAX ||
                    (uint64_t)limits->max_active_processes > (uint64_t)UINT32_MAX ||
                    limits->max_cpu_ms > INT64_MAX / 10000LL))) {
        receipt->runtime_error = EINVAL;
        if (obs_v2) {
            obs_v2->runtime_error = EINVAL;
            rt_owned_v2_store_last(obs_v2);
        }
        return false;
    }
    if (timeout_ms > RT_OWNED_ABI_MAX_TIMEOUT_MS) timeout_ms = RT_OWNED_ABI_MAX_TIMEOUT_MS;
    if (out_cap) out[0] = '\0';
    if (err_cap) err[0] = '\0';
    /* Apply the policy cap independently from the caller's storage capacity.
     * This mirrors the POSIX implementation and keeps direct ABI callers from
     * retaining more output than max_output_bytes declares. */
    uint64_t out_limit = out_cap > 0 && max_output_bytes > out_cap - 1
        ? out_cap - 1 : max_output_bytes;
    uint64_t err_limit = err_cap > 0 && max_output_bytes > err_cap - 1
        ? err_cap - 1 : max_output_bytes;

    OwnedWinStream so = {NULL, NULL, out, out_cap, out_limit, 0, 0, 0};
    OwnedWinStream se = {NULL, NULL, err, err_cap, err_limit, 0, 0, 0};
    HANDLE job = NULL;
    HANDLE iocp = NULL;
    HANDLE child_stdin = INVALID_HANDLE_VALUE;
    char* cmdline = NULL;
    WCHAR* wcmdline = NULL;
    WCHAR* wapp = NULL;
    WCHAR* env_block = NULL;
    LPPROC_THREAD_ATTRIBUTE_LIST attrs = NULL;
    PROCESS_INFORMATION pi;
    memset(&pi, 0, sizeof(pi));
    int rt_err = 0;
    uint64_t applied_limits_mask = 0;
    uint64_t limit_violations = 0;
    int64_t live_procs = 0;
    int64_t peak_live_procs = 0;
    int active_zero_seen = 0;
    int64_t cancel_after_ms = limits ? limits->cancel_after_ms : 0;
    uint64_t sync_slot = 0;
    uint64_t sync_gen = 0;
    int sync_registered = 0;

    SECURITY_ATTRIBUTES sa;
    sa.nLength = sizeof(sa);
    sa.lpSecurityDescriptor = NULL;
    sa.bInheritHandle = TRUE;

    if (!CreatePipe(&so.read_end, &so.write_end, &sa, 0) ||
        !CreatePipe(&se.read_end, &se.write_end, &sa, 0)) {
        rt_err = EMFILE;
        goto done;
    }
    /* The parent's read ends must NOT be inheritable, or the child holds a
     * duplicate of them and the reader never observes EOF. */
    if (!SetHandleInformation(so.read_end, HANDLE_FLAG_INHERIT, 0) ||
        !SetHandleInformation(se.read_end, HANDLE_FLAG_INHERIT, 0)) {
        rt_err = EINVAL;
        goto done;
    }

    /* A bounded child gets an empty stdin, never the parent's. */
    child_stdin = CreateFileW(L"NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE,
                              &sa, OPEN_EXISTING, 0, NULL);
    if (child_stdin == INVALID_HANDLE_VALUE) {
        rt_err = ENOENT;
        goto done;
    }

    job = CreateJobObjectW(NULL, NULL);
    if (!job) { rt_err = EAGAIN; goto done; }
    iocp = CreateIoCompletionPort(INVALID_HANDLE_VALUE, NULL, 0, 1);
    if (!iocp) { rt_err = EAGAIN; goto done; }
    JOBOBJECT_ASSOCIATE_COMPLETION_PORT port_info;
    port_info.CompletionKey = (PVOID)job;
    port_info.CompletionPort = iocp;
    if (!SetInformationJobObject(job, JobObjectAssociateCompletionPortInformation,
                                 &port_info, sizeof(port_info))) {
        rt_err = EINVAL;
        goto done;
    }

    JOBOBJECT_EXTENDED_LIMIT_INFORMATION jeli;
    memset(&jeli, 0, sizeof(jeli));
    DWORD expected_flags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
    applied_limits_mask |= RT_PROCESS_APPLIED_LIMIT_KILL_ON_CLOSE;
    if (limits) {
        if (limits->max_process_memory_bytes > 0) {
            expected_flags |= JOB_OBJECT_LIMIT_PROCESS_MEMORY;
            jeli.ProcessMemoryLimit = (SIZE_T)limits->max_process_memory_bytes;
            applied_limits_mask |= RT_PROCESS_APPLIED_LIMIT_PROCESS_MEMORY;
        }
        if (limits->max_job_memory_bytes > 0) {
            expected_flags |= JOB_OBJECT_LIMIT_JOB_MEMORY;
            jeli.JobMemoryLimit = (SIZE_T)limits->max_job_memory_bytes;
            applied_limits_mask |= RT_PROCESS_APPLIED_LIMIT_JOB_MEMORY;
        }
        if (limits->max_active_processes > 0) {
            expected_flags |= JOB_OBJECT_LIMIT_ACTIVE_PROCESS;
            jeli.BasicLimitInformation.ActiveProcessLimit = (DWORD)limits->max_active_processes;
            applied_limits_mask |= RT_PROCESS_APPLIED_LIMIT_ACTIVE_PROCESS;
        }
        if (limits->max_cpu_ms > 0) {
            expected_flags |= JOB_OBJECT_LIMIT_JOB_TIME;
            jeli.BasicLimitInformation.PerJobUserTimeLimit.QuadPart =
                (LONGLONG)limits->max_cpu_ms * 10000LL;
            applied_limits_mask |= RT_PROCESS_APPLIED_LIMIT_CPU_TIME;
        }
    }
    jeli.BasicLimitInformation.LimitFlags = expected_flags;
    if (!SetInformationJobObject(job, JobObjectExtendedLimitInformation, &jeli, sizeof(jeli))) {
        DWORD gle = GetLastError();
        rt_err = (gle == ERROR_ACCESS_DENIED) ? EPERM : EINVAL;
        goto done;
    }
    JOBOBJECT_EXTENDED_LIMIT_INFORMATION verify_jeli;
    memset(&verify_jeli, 0, sizeof(verify_jeli));
    if (!QueryInformationJobObject(job, JobObjectExtendedLimitInformation,
                                   &verify_jeli, sizeof(verify_jeli), NULL) ||
        (verify_jeli.BasicLimitInformation.LimitFlags & expected_flags) != expected_flags) {
        rt_err = EPERM;
        goto done;
    }

    /* .bat/.cmd targets are re-parsed by cmd.exe: refuse metacharacters
     * (platform/windows_batch_args_private.h). */
    if (!win_cmd_batch_args_allowed(cmd, argv, -1)) { rt_err = EINVAL; goto done; }
    cmdline = owned_win_build_cmdline(argv);
    if (!cmdline) { rt_err = ENOMEM; goto done; }
    wcmdline = owned_win_widen(cmdline);
    if (!wcmdline) { rt_err = ENOMEM; goto done; }
    wapp = owned_win_resolve_exe(cmd);
    /* Never fall back to CreateProcessW's own search (it includes the current
     * directory): an unresolved program is ENOENT. */
    if (!wapp) { rt_err = ENOENT; goto done; }
    env_block = owned_win_child_environment();
    if (!env_block) { rt_err = ENOMEM; goto done; }

    /* Inherit EXACTLY the three std handles. A bare bInheritHandles=TRUE hands
     * the child every inheritable handle in the process, so two concurrent
     * bounded spawns leak each other's pipe write ends and neither reader ever
     * sees EOF — the shape that makes a concurrent scale test hang to timeout. */
    SIZE_T attr_size = 0;
    InitializeProcThreadAttributeList(NULL, 1, 0, &attr_size);
    attrs = (LPPROC_THREAD_ATTRIBUTE_LIST)RT_OWNED_HOST_MALLOC(attr_size);
    if (!attrs) { rt_err = ENOMEM; goto done; }
    if (!InitializeProcThreadAttributeList(attrs, 1, 0, &attr_size)) {
        RT_OWNED_HOST_FREE(attrs);
        attrs = NULL;
        rt_err = EINVAL;
        goto done;
    }
    HANDLE inherit[3];
    inherit[0] = child_stdin;
    inherit[1] = so.write_end;
    inherit[2] = se.write_end;
    if (!UpdateProcThreadAttribute(attrs, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
                                   inherit, sizeof(inherit), NULL, NULL)) {
        rt_err = EINVAL;
        goto done;
    }

    STARTUPINFOEXW si;
    memset(&si, 0, sizeof(si));
    si.StartupInfo.cb = sizeof(si);
    si.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    si.StartupInfo.hStdInput = child_stdin;
    si.StartupInfo.hStdOutput = so.write_end;
    si.StartupInfo.hStdError = se.write_end;
    si.lpAttributeList = attrs;

    /* CREATE_SUSPENDED so the child is inside the job before it can fork any
     * grandchild that would otherwise escape the bound. */
    rt_win_suppress_crash_modal();
    if (!CreateProcessW(wapp, wcmdline, NULL, NULL, TRUE,
                        EXTENDED_STARTUPINFO_PRESENT | CREATE_SUSPENDED | CREATE_NO_WINDOW |
                        CREATE_UNICODE_ENVIRONMENT,
                        env_block, NULL, &si.StartupInfo, &pi)) {
        DWORD gle = GetLastError();
        rt_err = (gle == ERROR_FILE_NOT_FOUND || gle == ERROR_PATH_NOT_FOUND) ? ENOENT
               : (gle == ERROR_ACCESS_DENIED) ? EACCES
               : EINVAL;
        memset(&pi, 0, sizeof(pi));
        goto done;
    }
    receipt->pid = (int64_t)pi.dwProcessId;
    receipt->process_group_id = (int64_t)pi.dwProcessId;
    receipt->start_identity = (uint64_t)pi.dwProcessId;

    if (!AssignProcessToJobObject(job, pi.hProcess)) {
        /* Without the job the bound cannot be honoured; refuse rather than run
         * an unbounded child. */
        TerminateProcess(pi.hProcess, 1);
        rt_err = EPERM;
        goto done;
    }
    if (owned_win_sync_register(receipt->pid, receipt->start_identity, job, &sync_slot, &sync_gen)) {
        sync_registered = 1;
        receipt->slot = sync_slot;
        receipt->generation = sync_gen;
    }
    ResumeThread(pi.hThread);

    /* The parent must drop its copies of the write ends or the reads below
     * never reach EOF, because the parent itself keeps the pipe open. */
    owned_win_close(&so.write_end);
    owned_win_close(&se.write_end);
    owned_win_close(&child_stdin);

    ULONGLONG started = GetTickCount64();
    ULONGLONG reaped_at = 0;
    int child_done = 0;
    for (;;) {
        int so_open = owned_win_drain(&so);
        int se_open = owned_win_drain(&se);
        owned_win_drain_iocp(iocp, 0, &limit_violations, &live_procs, &peak_live_procs, &active_zero_seen);
        if (!child_done && WaitForSingleObject(pi.hProcess, 0) == WAIT_OBJECT_0) {
            child_done = 1;
            reaped_at = GetTickCount64();
        }
        if (child_done && !so_open && !se_open) break;
        /* Unlimited useful work does not grant descendants an unlimited pipe
         * drain after leader exit. Keep the existing finite cleanup budget. */
        if (child_done && timeout_ms == 0 &&
                GetTickCount64() - reaped_at >= RT_OWNED_POST_REAP_DRAIN_MS) {
            if (so_open) so.truncated = 1;
            if (se_open) se.truncated = 1;
            if (TerminateJobObject(job, 1)) {
                receipt->term_sent = 1;
                receipt->kill_sent = 1;
            } else rt_err = EIO;
            break;
        }
        ULONGLONG elapsed = GetTickCount64() - started;
        int external_cancel = (sync_registered && owned_win_sync_cancel_requested(sync_slot, sync_gen)) ||
                              (cancel_after_ms > 0 && elapsed >= (ULONGLONG)cancel_after_ms);
        if (!receipt->kill_sent && external_cancel) {
            receipt->timed_out = 0;
            receipt->term_sent = 1;
            receipt->kill_sent = 1;
            limit_violations |= RT_PROCESS_LIMIT_VIOLATION_EXTERNAL_CANCEL;
            TerminateJobObject(job, 1);
        } else if (!receipt->kill_sent && timeout_ms > 0 && elapsed >= (ULONGLONG)timeout_ms) {
            receipt->timed_out = 1;
            receipt->term_sent = 1;
            receipt->kill_sent = 1;
            limit_violations |= RT_PROCESS_LIMIT_VIOLATION_WALL_TIMEOUT;
            /* Windows has no graceful group signal; the job terminate IS the
             * kill, so term_sent and kill_sent are set together rather than
             * pretending a TERM grace period happened. */
            TerminateJobObject(job, 1);
        }
        if (child_done && receipt->kill_sent) break;
        Sleep(2);
    }
    /* One last drain after the child exited: bytes can still sit in the pipe. */
    (void)owned_win_drain(&so);
    (void)owned_win_drain(&se);

    if (WaitForSingleObject(pi.hProcess, receipt->kill_sent ? 2000 : 0) == WAIT_OBJECT_0 || child_done) {
        DWORD code = 0;
        if (GetExitCodeProcess(pi.hProcess, &code) && code != STILL_ACTIVE) {
            receipt->exit_code = (int64_t)(int32_t)code;
            receipt->reaped = 1;
        }
    }
    if (receipt->timed_out) receipt->exit_code = -1;

    /* Drain any limit-violation or process-exit completion packets posted at exit. */
    owned_win_drain_iocp(iocp, active_zero_seen ? 0 : 15, &limit_violations,
                         &live_procs, &peak_live_procs, &active_zero_seen);
    if (sync_registered && owned_win_sync_cancel_requested(sync_slot, sync_gen)) {
        receipt->term_sent = 1;
        receipt->kill_sent = 1;
        limit_violations |= RT_PROCESS_LIMIT_VIOLATION_EXTERNAL_CANCEL;
    }

    if (obs_v2) {
        int64_t proc_sys_ms = 0;
        int64_t proc_user_ms = 0;
        FILETIME ct, xt, kt, ut;
        if (GetProcessTimes(pi.hProcess, &ct, &xt, &kt, &ut)) {
            proc_sys_ms = owned_win_filetime_ms(&kt);
            proc_user_ms = owned_win_filetime_ms(&ut);
            obs_v2->system_cpu_ms = proc_sys_ms;
            obs_v2->user_cpu_ms = proc_user_ms;
            obs_v2->evidence_flags |= RT_PROCESS_EVIDENCE_DIRECT_CHILD_RUSAGE;
        }
        JOBOBJECT_BASIC_AND_IO_ACCOUNTING_INFORMATION acct;
        memset(&acct, 0, sizeof(acct));
        if (QueryInformationJobObject(job, JobObjectBasicAndIoAccountingInformation,
                                      &acct, sizeof(acct), NULL)) {
            int64_t job_user_ms = owned_win_large_int_ms(acct.BasicInfo.TotalUserTime);
            int64_t job_sys_ms = owned_win_large_int_ms(acct.BasicInfo.TotalKernelTime);
            if (job_user_ms > obs_v2->user_cpu_ms) obs_v2->user_cpu_ms = job_user_ms;
            if (job_sys_ms > obs_v2->system_cpu_ms) obs_v2->system_cpu_ms = job_sys_ms;
            obs_v2->io_read_bytes = (int64_t)acct.IoInfo.ReadTransferCount;
            obs_v2->io_write_bytes = (int64_t)acct.IoInfo.WriteTransferCount;
            obs_v2->total_processes = (int64_t)acct.BasicInfo.TotalProcesses;
            obs_v2->active_processes_at_exit = (int64_t)acct.BasicInfo.ActiveProcesses;
            int64_t concurrent_peak = peak_live_procs;
            if (obs_v2->active_processes_at_exit > concurrent_peak) {
                concurrent_peak = obs_v2->active_processes_at_exit;
            }
            if (concurrent_peak == 0 && obs_v2->total_processes > 0) {
                concurrent_peak = 1;
            }
            obs_v2->pids_peak = concurrent_peak;
            obs_v2->evidence_flags |= RT_PROCESS_EVIDENCE_DIRECT_CHILD_RUSAGE |
                                      RT_PROCESS_EVIDENCE_TREE_PIDS;
        }
        JOBOBJECT_EXTENDED_LIMIT_INFORMATION peak;
        memset(&peak, 0, sizeof(peak));
        if (QueryInformationJobObject(job, JobObjectExtendedLimitInformation,
                                      &peak, sizeof(peak), NULL)) {
            obs_v2->peak_tree_charge_bytes = (int64_t)peak.PeakJobMemoryUsed;
            obs_v2->peak_direct_child_rss_bytes = (int64_t)peak.PeakProcessMemoryUsed;
            obs_v2->evidence_flags |= RT_PROCESS_EVIDENCE_TREE_CHARGE;
        }
        /* Windows delivers no POSIX termination signal; leaving this 0 is the
         * honest answer, not a relabelling of the timeout kill. */
        obs_v2->termination_signal = 0;
        obs_v2->limit_violations = limit_violations;
        obs_v2->applied_limits_mask = applied_limits_mask;
    }

done:
    if (sync_registered) owned_win_sync_unregister(sync_slot, sync_gen);
    receipt->stdout_bytes_seen = so.seen;
    receipt->stderr_bytes_seen = se.seen;
    receipt->stdout_bytes_kept = so.kept;
    receipt->stderr_bytes_kept = se.kept;
    receipt->stdout_truncated = so.truncated;
    receipt->stderr_truncated = se.truncated;
    receipt->runtime_error = rt_err;

    if (pi.hThread) CloseHandle(pi.hThread);
    if (pi.hProcess) CloseHandle(pi.hProcess);
    if (attrs) {
        DeleteProcThreadAttributeList(attrs);
        RT_OWNED_HOST_FREE(attrs);
    }
    owned_win_close(&so.read_end);
    owned_win_close(&so.write_end);
    owned_win_close(&se.read_end);
    owned_win_close(&se.write_end);
    /* owned_win_close NULLs as it closes, so this is correct on both the
     * success path (already closed before the read loop) and every goto. A
     * bare CloseHandle here would be handed NULL after a successful run. */
    owned_win_close(&child_stdin);
    /* Closing the job kills anything still alive in it (KILL_ON_JOB_CLOSE). */
    if (job) CloseHandle(job);
    if (iocp) CloseHandle(iocp);
    if (out_cap) out[so.kept < out_cap ? so.kept : out_cap - 1] = '\0';
    if (err_cap) err[se.kept < err_cap ? se.kept : err_cap - 1] = '\0';
    RT_OWNED_HOST_FREE(cmdline);
    RT_OWNED_HOST_FREE(wcmdline);
    RT_OWNED_HOST_FREE(wapp);
    RT_OWNED_HOST_FREE(env_block);
    if (obs_v2) {
        if (!obs_v2->runtime_error) obs_v2->runtime_error = rt_err;
        rt_owned_v2_store_last(obs_v2);
    }
    return rt_err == 0;
}

bool rt_process_run_owned_bounded(const char* cmd, const char* const* argv,
                                  int64_t timeout_ms, uint64_t max_output_bytes,
                                  char* out, uint64_t out_cap,
                                  char* err, uint64_t err_cap,
                                  RtOwnedProcessReceipt* receipt) {
    return owned_win_run_bounded_v2_impl(cmd, argv, timeout_ms, max_output_bytes, NULL,
                                         out, out_cap, err, err_cap, receipt, NULL);
}

bool rt_process_run_owned_contained_bounded_v2(const char* cmd, const char* const* argv,
                                               int64_t timeout_ms, uint64_t max_output_bytes,
                                               const RtOwnedProcessLimitsV2* limits,
                                               char* out, uint64_t out_cap,
                                               char* err, uint64_t err_cap,
                                               RtOwnedProcessReceipt* receipt,
                                               RtOwnedProcessObservationV2* observation) {
    RtOwnedProcessLimitsV2 pending;
    const RtOwnedProcessLimitsV2* effective_limits = limits;
    if (!effective_limits && rt_owned_v2_take_pending_limits(&pending)) {
        effective_limits = &pending;
    }
    if (!observation) {
        rt_owned_v2_has_last_observation = 0;
        return false;
    }
    return owned_win_run_bounded_v2_impl(cmd, argv, timeout_ms, max_output_bytes, effective_limits,
                                         out, out_cap, err, err_cap, receipt, observation);
}

bool rt_process_run_owned_observed_bounded(const char* cmd, const char* const* argv,
                                           int64_t timeout_ms, uint64_t max_output_bytes,
                                           char* out, uint64_t out_cap,
                                           char* err, uint64_t err_cap,
                                           RtOwnedProcessReceipt* receipt,
                                           RtOwnedProcessObservationV1* observation) {
    RtOwnedProcessLimitsV2 pending;
    int has_pending = rt_owned_v2_take_pending_limits(&pending);
    if (!observation) {
        rt_owned_v2_has_last_observation = 0;
        return false;
    }
    RtOwnedProcessObservationV2 obs_v2;
    bool ok = owned_win_run_bounded_v2_impl(cmd, argv, timeout_ms, max_output_bytes,
                                            has_pending ? &pending : NULL,
                                            out, out_cap, err, err_cap, receipt, &obs_v2);
    rt_owned_v2_copy_to_v1(&obs_v2, observation);
    return ok;
}

bool rt_process_owned_terminate(int64_t pid, uint64_t identity) {
    if (pid <= 0 || identity == 0 || (uint64_t)pid != identity) return false;
    HANDLE h = OpenProcess(PROCESS_TERMINATE, FALSE, (DWORD)pid);
    if (!h) return false;
    BOOL ok = TerminateProcess(h, 1);
    CloseHandle(h);
    return ok ? true : false;
}
bool rt_process_owned_cancel(uint64_t slot, uint64_t generation, int64_t pid,
                             uint64_t identity, RtOwnedProcessCancelReceipt* receipt) {
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_CANCEL_RECEIPT_VERSION;
    receipt->pid = pid;
    receipt->start_identity = identity;
    if (slot < OWNED_WIN_SYNC_SLOTS && generation != 0) {
        AcquireSRWLockExclusive(&owned_win_sync_lock);
        OwnedWinSyncSlot* entry = &owned_win_sync_slots[slot];
        if (entry->active && entry->generation == generation &&
            entry->pid == pid && entry->identity == identity && entry->job) {
            entry->cancel_requested = 1;
            BOOL ok = TerminateJobObject(entry->job, 1);
            ReleaseSRWLockExclusive(&owned_win_sync_lock);
            if (ok) {
                receipt->accepted = 1;
                receipt->term_sent = 1;
                return true;
            }
            receipt->runtime_error = EIO;
            return false;
        }
        ReleaseSRWLockExclusive(&owned_win_sync_lock);
    }
    if (rt_process_owned_terminate(pid, identity)) {
        receipt->accepted = 1;
        receipt->term_sent = 1;
        return true;
    }
    receipt->runtime_error = ESRCH;
    return false;
}

bool rt_process_owned_cancel_value(uint64_t slot, uint64_t generation,
                                   int64_t pid, uint64_t identity) {
    RtOwnedProcessCancelReceipt receipt;
    return rt_process_owned_cancel(slot, generation, pid, identity, &receipt);
}
#ifndef RT_PROCESS_OWNED_CORE_ONLY
/* Same stable numeric ABI as the POSIX branch: 19 receipt words, then 11
 * observation words (and 4 extra v2 words when include_observation == 2).
 * The order below MUST stay identical to owned_run_bounded_value_impl above —
 * the Simple facade indexes it. */
static int64_t* owned_win_run_bounded_value_impl(const char* cmd_data, uint64_t cmd_len,
                                                 SplArray* args, int64_t timeout_ms,
                                                 int64_t max_output_bytes,
                                                 int include_observation,
                                                 SplArray* limits_arr) {
    RtOwnedProcessLimitsV2 pending_limits;
    int has_pending_limits = 0;
    if (include_observation == 1) {
        has_pending_limits = rt_owned_v2_take_pending_limits(&pending_limits);
    }
    if (include_observation >= 1) {
        rt_owned_v2_has_last_observation = 0;
    }
    if (!cmd_data || cmd_len > SIZE_MAX - 1 || timeout_ms < 0 || max_output_bytes < 0) return NULL;
    if (!args || memchr(cmd_data, '\0', (size_t)cmd_len) != NULL) return NULL;
    if (timeout_ms > RT_OWNED_ABI_MAX_TIMEOUT_MS) timeout_ms = RT_OWNED_ABI_MAX_TIMEOUT_MS;
    if (max_output_bytes > (int64_t)RT_OWNED_ABI_MAX_OUTPUT_BYTES) {
        max_output_bytes = (int64_t)RT_OWNED_ABI_MAX_OUTPUT_BYTES;
    }
    RtOwnedProcessLimitsV2 limits;
    if (include_observation == 2 && !rt_owned_v2_decode_limits_array(limits_arr, &limits)) return NULL;
    char* cmd = (char*)RT_OWNED_HOST_MALLOC((size_t)cmd_len + 1);
    if (!cmd) return NULL;
    memcpy(cmd, cmd_data, (size_t)cmd_len);
    cmd[cmd_len] = '\0';
    int64_t argc = rt_array_len(args);
    if (argc < 0 || (uint64_t)argc > SIZE_MAX / sizeof(char*) - 2) {
        RT_OWNED_HOST_FREE(cmd);
        return NULL;
    }
    char** argv = (char**)RT_OWNED_HOST_CALLOC((size_t)argc + 2, sizeof(char*));
    char* out = NULL;
    char* err = NULL;
    SplArray* fields = NULL;
    int64_t* tuple = NULL;
    int64_t stdout_value = 0;
    int64_t stderr_value = 0;
    RtOwnedProcessReceipt receipt;
    RtOwnedProcessObservationV1 observation;
    RtOwnedProcessObservationV2 observation_v2;
    if (!argv) goto fail;
    argv[0] = cmd;
    for (int64_t i = 0; i < argc; i++) {
        int64_t value = rt_array_get(args, i);
        int64_t arg_len = rt_string_len(value);
        const uint8_t* arg_data = rt_string_data(value);
        if (arg_len < 0 || !arg_data || (uint64_t)arg_len > SIZE_MAX - 1 ||
            memchr(arg_data, '\0', (size_t)arg_len) != NULL) {
            goto fail;
        }
        argv[i + 1] = (char*)RT_OWNED_HOST_MALLOC((size_t)arg_len + 1);
        if (!argv[i + 1]) goto fail;
        memcpy(argv[i + 1], arg_data, (size_t)arg_len);
        argv[i + 1][arg_len] = '\0';
    }

    uint64_t limit = (uint64_t)max_output_bytes;
    if (limit > SIZE_MAX - 1) goto fail;
    size_t capacity = (size_t)limit + 1;
    out = (char*)RT_OWNED_HOST_MALLOC(capacity);
    err = (char*)RT_OWNED_HOST_MALLOC(capacity);
    if (!out || !err) goto fail;

    if (include_observation == 2) {
        (void)rt_process_run_owned_contained_bounded_v2(
            cmd, (const char* const*)argv, timeout_ms, limit, &limits,
            out, capacity, err, capacity, &receipt, &observation_v2);
    } else if (include_observation == 1) {
        (void)rt_process_run_owned_contained_bounded_v2(
            cmd, (const char* const*)argv, timeout_ms, limit,
            has_pending_limits ? &pending_limits : NULL,
            out, capacity, err, capacity, &receipt, &observation_v2);
        rt_owned_v2_copy_to_v1(&observation_v2, &observation);
    } else {
        memset(&observation, 0, sizeof(observation));
        (void)rt_process_run_owned_bounded(cmd, (const char* const*)argv, timeout_ms, limit,
                                           out, capacity, err, capacity, &receipt);
    }
    int64_t field_count = include_observation == 2 ? 34 : (include_observation == 1 ? 30 : 19);
    fields = rt_array_new(field_count);
    if (!fields) goto fail;
#define OWNED_WIN_PUSH(value) do { if (!rt_array_push(fields, rt_value_int((int64_t)(value)))) goto fail; } while (0)
    OWNED_WIN_PUSH(receipt.version); OWNED_WIN_PUSH(receipt.slot); OWNED_WIN_PUSH(receipt.generation);
    OWNED_WIN_PUSH(receipt.pid); OWNED_WIN_PUSH(receipt.process_group_id);
    OWNED_WIN_PUSH(receipt.start_identity);
    OWNED_WIN_PUSH(receipt.stdout_bytes_seen); OWNED_WIN_PUSH(receipt.stderr_bytes_seen);
    OWNED_WIN_PUSH(receipt.stdout_bytes_kept); OWNED_WIN_PUSH(receipt.stderr_bytes_kept);
    OWNED_WIN_PUSH(receipt.exit_code); OWNED_WIN_PUSH(receipt.timed_out);
    OWNED_WIN_PUSH(receipt.term_sent); OWNED_WIN_PUSH(receipt.kill_sent);
    OWNED_WIN_PUSH(receipt.identity_revalidated); OWNED_WIN_PUSH(receipt.reaped);
    OWNED_WIN_PUSH(receipt.stdout_truncated); OWNED_WIN_PUSH(receipt.stderr_truncated);
    OWNED_WIN_PUSH(receipt.runtime_error);
    if (include_observation == 1) {
        OWNED_WIN_PUSH(observation.version); OWNED_WIN_PUSH(observation.evidence_flags);
        OWNED_WIN_PUSH(observation.user_cpu_ms); OWNED_WIN_PUSH(observation.system_cpu_ms);
        OWNED_WIN_PUSH(observation.peak_direct_child_rss_bytes);
        OWNED_WIN_PUSH(observation.peak_tree_charge_bytes);
        OWNED_WIN_PUSH(observation.io_read_bytes); OWNED_WIN_PUSH(observation.io_write_bytes);
        OWNED_WIN_PUSH(observation.pids_peak); OWNED_WIN_PUSH(observation.termination_signal);
        OWNED_WIN_PUSH(observation.runtime_error);
    } else if (include_observation == 2) {
        OWNED_WIN_PUSH(observation_v2.version); OWNED_WIN_PUSH(observation_v2.evidence_flags);
        OWNED_WIN_PUSH(observation_v2.user_cpu_ms); OWNED_WIN_PUSH(observation_v2.system_cpu_ms);
        OWNED_WIN_PUSH(observation_v2.peak_direct_child_rss_bytes);
        OWNED_WIN_PUSH(observation_v2.peak_tree_charge_bytes);
        OWNED_WIN_PUSH(observation_v2.io_read_bytes); OWNED_WIN_PUSH(observation_v2.io_write_bytes);
        OWNED_WIN_PUSH(observation_v2.pids_peak); OWNED_WIN_PUSH(observation_v2.termination_signal);
        OWNED_WIN_PUSH(observation_v2.runtime_error);
        OWNED_WIN_PUSH(observation_v2.limit_violations);
        OWNED_WIN_PUSH(observation_v2.total_processes);
        OWNED_WIN_PUSH(observation_v2.active_processes_at_exit);
        OWNED_WIN_PUSH(observation_v2.applied_limits_mask);
    }
#undef OWNED_WIN_PUSH

    stdout_value = rt_string_new((const uint8_t*)out, receipt.stdout_bytes_kept);
    stderr_value = rt_string_new((const uint8_t*)err, receipt.stderr_bytes_kept);
    if (!stdout_value || !stderr_value) goto fail;
    tuple = owned_tuple3_value(stdout_value, stderr_value, fields);
    if (!tuple) goto fail;
    for (int64_t i = 1; i <= argc; i++) RT_OWNED_HOST_FREE(argv[i]);
    RT_OWNED_HOST_FREE(argv); RT_OWNED_HOST_FREE(cmd);
    RT_OWNED_HOST_FREE(out); RT_OWNED_HOST_FREE(err);
    return tuple;

fail:
    if (argv) {
        for (int64_t i = 1; i <= argc; i++) RT_OWNED_HOST_FREE(argv[i]);
    }
    RT_OWNED_HOST_FREE(argv); RT_OWNED_HOST_FREE(cmd);
    RT_OWNED_HOST_FREE(out); RT_OWNED_HOST_FREE(err);
    if (stdout_value) (void)RT_OWNED_FREE_VALUE(stdout_value);
    if (stderr_value) (void)RT_OWNED_FREE_VALUE(stderr_value);
    if (fields) rt_array_free(fields);
    return NULL;
}

int64_t* rt_process_run_owned_bounded_value(const char* cmd_data, uint64_t cmd_len, SplArray* args,
                                            int64_t timeout_ms, int64_t max_output_bytes) {
    return owned_win_run_bounded_value_impl(cmd_data, cmd_len, args, timeout_ms,
                                            max_output_bytes, 0, NULL);
}

int64_t* rt_process_run_owned_observed_bounded_value(const char* cmd_data, uint64_t cmd_len,
                                                     SplArray* args, int64_t timeout_ms,
                                                     int64_t max_output_bytes) {
    return owned_win_run_bounded_value_impl(cmd_data, cmd_len, args, timeout_ms,
                                            max_output_bytes, 1, NULL);
}

int64_t* rt_process_run_owned_contained_bounded_v2_value(const char* cmd_data, uint64_t cmd_len,
                                                         SplArray* args, int64_t timeout_ms,
                                                         int64_t max_output_bytes, SplArray* limits) {
    return owned_win_run_bounded_value_impl(cmd_data, cmd_len, args, timeout_ms,
                                            max_output_bytes, 2, limits);
}
#endif /* RT_PROCESS_OWNED_CORE_ONLY */

#define RT_OWNED_WIN32_SYNC_IMPLEMENTED 1
#include "runtime_process_owned_windows_async_private.h"
#ifndef RT_PROCESS_OWNED_CORE_ONLY
#define RT_OWNED_WIN32_V4_IMPLEMENTED 1
#include "runtime_process_observation_v4_win32_impl.h"
#endif
#endif /* _WIN32 */

#include <errno.h>
#include <string.h>

#if !defined(RT_OWNED_WIN32_ASYNC_IMPLEMENTED) && !defined(RT_OWNED_DARWIN_V4)
bool rt_process_owned_start_v2(const char* cmd, const char* const* argv,
                               int64_t timeout_ms, int64_t term_grace_ms,
                               uint64_t max_output_bytes,
                               RtOwnedProcessTokenV2* token,
                               RtOwnedProcessStartReceiptV2* receipt) {
    (void)cmd; (void)argv; (void)timeout_ms; (void)term_grace_ms; (void)max_output_bytes;
    if (!token || !receipt) return false;
    memset(token, 0, sizeof(*token)); memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_ASYNC_VERSION; receipt->runtime_error = ENOTSUP;
    return false;
}
#endif

#ifndef RT_OWNED_WIN32_INPUT_IMPLEMENTED
bool rt_process_owned_start_v3(const char* cmd, const char* const* argv,
                               const uint8_t* input, uint64_t input_len,
                               int64_t timeout_ms, int64_t term_grace_ms,
                               uint64_t max_output_bytes,
                               RtOwnedProcessTokenV2* token,
                               RtOwnedProcessStartReceiptV2* receipt) {
    (void)cmd; (void)argv; (void)input; (void)input_len; (void)timeout_ms;
    (void)term_grace_ms; (void)max_output_bytes;
    if (!token || !receipt) return false;
    memset(token, 0, sizeof(*token)); memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_INPUT_VERSION; receipt->runtime_error = ENOTSUP;
    return false;
}

#endif

bool rt_process_owned_start_pinned_v3(int64_t executable_handle,
                                      const char* const* argv,
                                      const uint8_t* input, uint64_t input_len,
                                      int64_t timeout_ms, int64_t term_grace_ms,
                                      uint64_t max_output_bytes,
                                      RtOwnedProcessTokenV2* token,
                                      RtOwnedProcessStartReceiptV2* receipt) {
    (void)executable_handle; (void)argv; (void)input; (void)input_len;
    (void)timeout_ms; (void)term_grace_ms; (void)max_output_bytes;
    if (!token || !receipt) return false;
    memset(token, 0, sizeof(*token)); memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_INPUT_VERSION; receipt->runtime_error = ENOTSUP;
    return false;
}

#ifndef RT_OWNED_WIN32_INPUT_IMPLEMENTED
bool rt_process_owned_input_receipt_v3(RtOwnedProcessTokenV2 token,
                                       RtOwnedProcessInputReceiptV3* receipt) {
    (void)token;
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt)); receipt->version = RT_OWNED_PROCESS_INPUT_VERSION;
    receipt->runtime_error = ENOTSUP;
    return false;
}

#endif

/* Win32 implements this for real above; only the non-unix fallback needs the
 * ENOTSUP answer. */
#if !defined(RT_OWNED_WIN32_SYNC_IMPLEMENTED) && !defined(RT_OWNED_DARWIN_V4)
bool rt_process_run_owned_observed_bounded(const char* cmd, const char* const* argv,
                                           int64_t timeout_ms, uint64_t max_output_bytes,
                                           char* out, uint64_t out_cap, char* err,
                                           uint64_t err_cap, RtOwnedProcessReceipt* receipt,
                                           RtOwnedProcessObservationV1* observation) {
    rt_owned_v2_has_pending_limits = 0;
    rt_owned_v2_has_last_observation = 0;
    if (!observation) return false;
    memset(observation, 0, sizeof(*observation));
    observation->version = RT_OWNED_PROCESS_OBSERVATION_VERSION;
    observation->runtime_error = ENOTSUP;
    return rt_process_run_owned_bounded(cmd, argv, timeout_ms, max_output_bytes,
                                        out, out_cap, err, err_cap, receipt);
}

bool rt_process_run_owned_contained_bounded_v2(const char* cmd, const char* const* argv,
                                               int64_t timeout_ms, uint64_t max_output_bytes,
                                               const RtOwnedProcessLimitsV2* limits,
                                               char* out, uint64_t out_cap, char* err,
                                               uint64_t err_cap, RtOwnedProcessReceipt* receipt,
                                               RtOwnedProcessObservationV2* observation) {
    if (!limits) rt_owned_v2_has_pending_limits = 0;
    rt_owned_v2_has_last_observation = 0;
    if (!observation) return false;
    memset(observation, 0, sizeof(*observation));
    observation->version = RT_OWNED_PROCESS_OBSERVATION_V2_VERSION;
    observation->runtime_error = ENOTSUP;
    return rt_process_run_owned_bounded(cmd, argv, timeout_ms, max_output_bytes,
                                        out, out_cap, err, err_cap, receipt);
}
#endif

#if !defined(RT_OWNED_WIN32_ASYNC_IMPLEMENTED) && !defined(RT_OWNED_DARWIN_V4)
bool rt_process_owned_poll_v2(RtOwnedProcessTokenV2 token, int64_t wait_ms,
                              char* out, uint64_t out_cap, char* err,
                              uint64_t err_cap,
                              RtOwnedProcessPollReceiptV2* receipt) {
    (void)token; (void)wait_ms; (void)out; (void)out_cap; (void)err; (void)err_cap;
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_ASYNC_VERSION; receipt->runtime_error = ENOTSUP;
    return false;
}

bool rt_process_owned_cancel_v2(RtOwnedProcessTokenV2 token,
                                RtOwnedProcessCancelReceipt* receipt) {
    (void)token;
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_ASYNC_VERSION; receipt->runtime_error = ENOTSUP;
    return false;
}

bool rt_process_owned_result_v2(RtOwnedProcessTokenV2 token,
                                RtOwnedProcessResultV2* result) {
    (void)token;
    if (!result) return false;
    memset(result, 0, sizeof(*result));
    result->version = RT_OWNED_PROCESS_ASYNC_VERSION; result->exit_code = -1; result->runtime_error = ENOTSUP;
    return false;
}

bool rt_process_owned_observation_v1(RtOwnedProcessTokenV2 token,
                                     RtOwnedProcessObservationV1* observation) {
    if (!observation) return false;
    memset(observation, 0, sizeof(*observation));
    observation->version = RT_OWNED_PROCESS_OBSERVATION_VERSION;
    observation->runtime_error = ENOTSUP;
    (void)token;
    return false;
}

bool rt_process_owned_collect_v2(RtOwnedProcessTokenV2 token,
                                 RtOwnedProcessResultV2* result) {
    return rt_process_owned_result_v2(token, result);
}
#endif

#if !defined(RT_OWNED_WIN32_SYNC_IMPLEMENTED) && !defined(RT_OWNED_DARWIN_V4)
bool rt_process_run_owned_bounded(const char* cmd, const char* const* argv,
                                  int64_t timeout_ms, uint64_t max_output_bytes,
                                  char* out, uint64_t out_cap, char* err,
                                  uint64_t err_cap, RtOwnedProcessReceipt* receipt) {
    (void)cmd; (void)argv; (void)timeout_ms; (void)max_output_bytes;
    (void)out; (void)out_cap; (void)err; (void)err_cap;
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_RECEIPT_VERSION;
    receipt->exit_code = -1;
    receipt->runtime_error = ENOTSUP;
    return false;
}

bool rt_process_owned_terminate(int64_t pid, uint64_t identity) {
    (void)pid; (void)identity;
    return false;
}

bool rt_process_owned_cancel(uint64_t slot, uint64_t generation, int64_t pid,
                             uint64_t identity, RtOwnedProcessCancelReceipt* receipt) {
    (void)slot; (void)generation; (void)pid; (void)identity;
    if (!receipt) return false;
    memset(receipt, 0, sizeof(*receipt));
    receipt->version = RT_OWNED_PROCESS_CANCEL_RECEIPT_VERSION;
    receipt->pid = pid;
    receipt->start_identity = identity;
    receipt->runtime_error = ENOTSUP;
    return false;
}

bool rt_process_owned_cancel_value(uint64_t slot, uint64_t generation,
                                   int64_t pid, uint64_t identity) {
    (void)slot; (void)generation; (void)pid; (void)identity;
    return false;
}
#endif


#ifndef RT_PROCESS_OWNED_CORE_ONLY
#if !defined(RT_OWNED_WIN32_SYNC_IMPLEMENTED) && !defined(RT_OWNED_DARWIN_V4)
int64_t* rt_process_run_owned_bounded_value(const char* cmd, uint64_t cmd_len, SplArray* args,
                                            int64_t timeout_ms,
                                            int64_t max_output_bytes) {
    (void)cmd; (void)cmd_len; (void)args; (void)timeout_ms; (void)max_output_bytes;
    SplArray* fields = rt_array_new(19);
    if (!fields) return NULL;
    const int64_t values[19] = {
        RT_OWNED_PROCESS_RECEIPT_VERSION, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        -1, 0, 0, 0, 0, 0, 0, 0, ENOTSUP,
    };
    for (int i = 0; i < 19; i++) {
        if (!rt_array_push(fields, rt_value_int(values[i]))) {
            rt_array_free(fields);
            return NULL;
        }
    }
    int64_t stdout_value = rt_string_new((const uint8_t*)"", 0);
    int64_t stderr_value = rt_string_new((const uint8_t*)"", 0);
    int64_t* tuple = (stdout_value && stderr_value)
        ? owned_tuple3_value(stdout_value, stderr_value, fields) : NULL;
    if (!tuple) {
        if (stdout_value) (void)RT_OWNED_FREE_VALUE(stdout_value);
        if (stderr_value) (void)RT_OWNED_FREE_VALUE(stderr_value);
        rt_array_free(fields);
        return NULL;
    }
    return tuple;
}

int64_t* rt_process_run_owned_observed_bounded_value(const char* cmd, uint64_t cmd_len,
                                                     SplArray* args, int64_t timeout_ms,
                                                     int64_t max_output_bytes) {
    rt_owned_v2_has_pending_limits = 0;
    rt_owned_v2_has_last_observation = 0;
    (void)cmd; (void)cmd_len; (void)args; (void)timeout_ms; (void)max_output_bytes;
    SplArray* fields = rt_array_new(30);
    if (!fields) return NULL;
    const int64_t values[30] = {
        RT_OWNED_PROCESS_RECEIPT_VERSION, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        -1, 0, 0, 0, 0, 0, 0, 0, ENOTSUP,
        RT_OWNED_PROCESS_OBSERVATION_VERSION, 0, 0, 0, 0, 0, 0, 0, 0, 0, ENOTSUP,
    };
    for (int i = 0; i < 30; i++) {
        if (!rt_array_push(fields, rt_value_int(values[i]))) {
            rt_array_free(fields);
            return NULL;
        }
    }
    int64_t stdout_value = rt_string_new((const uint8_t*)"", 0);
    int64_t stderr_value = rt_string_new((const uint8_t*)"", 0);
    int64_t* tuple = (stdout_value && stderr_value)
        ? owned_tuple3_value(stdout_value, stderr_value, fields) : NULL;
    if (!tuple) {
        if (stdout_value) (void)RT_OWNED_FREE_VALUE(stdout_value);
        if (stderr_value) (void)RT_OWNED_FREE_VALUE(stderr_value);
        rt_array_free(fields);
        return NULL;
    }
    return tuple;
}

int64_t* rt_process_run_owned_contained_bounded_v2_value(const char* cmd, uint64_t cmd_len,
                                                         SplArray* args, int64_t timeout_ms,
                                                         int64_t max_output_bytes, SplArray* limits) {
    rt_owned_v2_has_last_observation = 0;
    (void)cmd; (void)cmd_len; (void)args; (void)timeout_ms; (void)max_output_bytes; (void)limits;
    SplArray* fields = rt_array_new(34);
    if (!fields) return NULL;
    const int64_t values[34] = {
        RT_OWNED_PROCESS_RECEIPT_VERSION, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        -1, 0, 0, 0, 0, 0, 0, 0, ENOTSUP,
        RT_OWNED_PROCESS_OBSERVATION_V2_VERSION, 0, 0, 0, 0, 0, 0, 0, 0, 0, ENOTSUP,
        0, 0, 0, 0,
    };
    for (int i = 0; i < 34; i++) {
        if (!rt_array_push(fields, rt_value_int(values[i]))) {
            rt_array_free(fields);
            return NULL;
        }
    }
    int64_t stdout_value = rt_string_new((const uint8_t*)"", 0);
    int64_t stderr_value = rt_string_new((const uint8_t*)"", 0);
    int64_t* tuple = (stdout_value && stderr_value)
        ? owned_tuple3_value(stdout_value, stderr_value, fields) : NULL;
    if (!tuple) {
        if (stdout_value) (void)RT_OWNED_FREE_VALUE(stdout_value);
        if (stderr_value) (void)RT_OWNED_FREE_VALUE(stderr_value);
        rt_array_free(fields);
        return NULL;
    }
    return tuple;
}
#endif /* RT_OWNED_WIN32_SYNC_IMPLEMENTED */

static SplArray* owned_v3_unsupported_words(int64_t count, int64_t error_index) {
    SplArray* values = rt_array_new(count);
    if (!values) return NULL;
    for (int64_t i = 0; i < count; i++) {
        int64_t value = i == 0 ? RT_OWNED_PROCESS_OPAQUE_V3_VERSION : 0;
        if (i == error_index) value = ENOTSUP;
        if (!rt_array_push(values, rt_value_int(value))) {
            rt_array_free(values); return NULL;
        }
    }
    return values;
}

SplArray* rt_process_owned_v3_capabilities_value(void) {
    const int64_t fields[] = {
        RT_OWNED_PROCESS_OBSERVATION_ADAPTER_VERSION, 0, 0,
    };
    SplArray* values = rt_array_new(3);
    if (!values) return SIMPLE_RT_NONNULL("rt_process_owned_v3_capabilities_value", NULL);
    for (int i = 0; i < 3; i++)
        if (!rt_array_push(values, rt_value_int(fields[i]))) {
            rt_array_free(values); return SIMPLE_RT_NONNULL("rt_process_owned_v3_capabilities_value", NULL);
        }
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_capabilities_value", values);
}

SplArray* rt_process_owned_v3_set_capture_limits_value(int64_t handle,
                                                        int64_t stdout_limit,
                                                        int64_t stderr_limit) {
    (void)handle; (void)stdout_limit; (void)stderr_limit;
    SplArray* values = owned_v3_unsupported_words(3, 2);
    if (values)
        (void)rt_array_set(values, 0,
            rt_value_int(RT_OWNED_PROCESS_OBSERVATION_ADAPTER_VERSION));
    return values;
}

SplArray* rt_process_owned_v3_observation_value(int64_t handle) {
    (void)handle;
    const int64_t fields[] = {
        RT_OWNED_PROCESS_OBSERVATION_ADAPTER_VERSION,
        0, -1, RT_OWNED_PROCESS_OBSERVATION_VERSION,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ENOTSUP,
    };
    SplArray* values = rt_array_new(15);
    if (!values) return SIMPLE_RT_NONNULL("rt_process_owned_v3_observation_value", NULL);
    for (int i = 0; i < 15; i++)
        if (!rt_array_push(values, rt_value_int(fields[i]))) {
            rt_array_free(values); return SIMPLE_RT_NONNULL("rt_process_owned_v3_observation_value", NULL);
        }
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_observation_value", values);
}

#if defined(_WIN32) && defined(RT_OWNED_WIN32_ASYNC_IMPLEMENTED) && \
    defined(RT_OWNED_WIN32_INPUT_IMPLEMENTED)
/* ===== Windows opaque V3 adapter =====
 * Maps a positive opaque handle to the private Windows V2/V3 core token.
 * Mirrors the POSIX adapter (reserve -> start -> publish; shared ref for
 * observation; exclusive consume for collect/release) under one SRWLOCK.
 * The core token never leaves C; Simple only ever sees the opaque handle. */
#define RT_OWNED_WIN32_V3_ADAPTER 1
#define OWNED_WIN_V3_SLOTS OWNED_WIN_ASYNC_SLOTS
#define OWNED_WIN_V3_MAX_ARGS 4096
#define OWNED_WIN_V3_MAX_ARG_BYTES (1024U * 1024U)
#define OWNED_WIN_V3_MAX_POLL_BYTES (64U * 1024U)

typedef struct OwnedWinV3Slot {
    uint64_t handle;
    RtOwnedProcessTokenV2 token;
    int active, closing, published;
    uint32_t refs;
} OwnedWinV3Slot;

static OwnedWinV3Slot owned_win_v3_slots[OWNED_WIN_V3_SLOTS];
static SRWLOCK owned_win_v3_lock = SRWLOCK_INIT;

static SplArray* owned_win_v3_values(const int64_t* values, int64_t count) {
    SplArray* result = rt_array_new(count);
    if (!result) return NULL;
    for (int64_t i = 0; i < count; i++)
        if (!rt_array_push(result, rt_value_int(values[i]))) { rt_array_free(result); return NULL; }
    return result;
}

static SplArray* owned_win_v3_poll_tuple(SplArray* out, SplArray* err, SplArray* receipt) {
    SplArray* tuple = (out && err && receipt) ? rt_array_new(3) : NULL;
    if (tuple && rt_array_push(tuple, (int64_t)(uintptr_t)out) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)err) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)receipt)) return tuple;
    if (tuple) rt_array_free(tuple);
    if (out) rt_array_free(out);
    if (err) rt_array_free(err);
    if (receipt) rt_array_free(receipt);
    return NULL;
}

static SplArray* owned_win_v3_poll_error(int error) {
    int64_t fields[17] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION };
    fields[16] = error;
    return owned_win_v3_poll_tuple(rt_array_new(0), rt_array_new(0), owned_win_v3_values(fields, 17));
}

static int owned_win_v3_reserve(uint32_t* index, uint64_t* handle) {
    AcquireSRWLockExclusive(&owned_win_v3_lock);
    uint32_t free_index = OWNED_WIN_V3_SLOTS;
    for (uint32_t i = 0; i < OWNED_WIN_V3_SLOTS; i++)
        if (!owned_win_v3_slots[i].active) { free_index = i; break; }
    if (free_index == OWNED_WIN_V3_SLOTS) { ReleaseSRWLockExclusive(&owned_win_v3_lock); return 0; }
    for (int attempt = 0; attempt < 16; attempt++) {
        RtOwnedProcessTokenV2 entropy = {0, 0};
        if (!owned_win_random_token(&entropy)) break;
        /* Keep handles in Simple's immediate positive integer range. */
        uint64_t candidate = entropy.low & UINT64_C(0x0fffffffffffffff);
        int live = 0;
        for (uint32_t i = 0; i < OWNED_WIN_V3_SLOTS; i++)
            if (owned_win_v3_slots[i].active && owned_win_v3_slots[i].handle == candidate) live = 1;
        if (candidate && !live) {
            OwnedWinV3Slot* slot = &owned_win_v3_slots[free_index];
            memset(slot, 0, sizeof(*slot));
            slot->handle = candidate; slot->active = 1; /* reserved, not visible */
            *index = free_index; *handle = candidate;
            ReleaseSRWLockExclusive(&owned_win_v3_lock);
            return 1;
        }
    }
    ReleaseSRWLockExclusive(&owned_win_v3_lock);
    return 0;
}

static void owned_win_v3_drop(uint32_t index) {
    AcquireSRWLockExclusive(&owned_win_v3_lock);
    if (index < OWNED_WIN_V3_SLOTS) memset(&owned_win_v3_slots[index], 0, sizeof(owned_win_v3_slots[index]));
    ReleaseSRWLockExclusive(&owned_win_v3_lock);
}

static void owned_win_v3_publish(uint32_t index, RtOwnedProcessTokenV2 token) {
    AcquireSRWLockExclusive(&owned_win_v3_lock);
    owned_win_v3_slots[index].token = token;
    owned_win_v3_slots[index].published = 1;
    ReleaseSRWLockExclusive(&owned_win_v3_lock);
}

/* consume=0 takes a shared observation ref; consume=1 takes the slot
 * exclusively (no outstanding refs) and marks it closing. */
static int owned_win_v3_take(int64_t raw_handle, int consume, RtOwnedProcessTokenV2* token, uint32_t* index) {
    if (raw_handle <= 0) return 0;
    AcquireSRWLockExclusive(&owned_win_v3_lock);
    for (uint32_t i = 0; i < OWNED_WIN_V3_SLOTS; i++) {
        OwnedWinV3Slot* slot = &owned_win_v3_slots[i];
        if (slot->active && slot->published && !slot->closing &&
            slot->handle == (uint64_t)raw_handle && (!consume || slot->refs == 0)) {
            if (consume) slot->closing = 1; else slot->refs++;
            *token = slot->token; *index = i;
            ReleaseSRWLockExclusive(&owned_win_v3_lock);
            return 1;
        }
    }
    ReleaseSRWLockExclusive(&owned_win_v3_lock);
    return 0;
}

static void owned_win_v3_release_ref(uint32_t index) {
    AcquireSRWLockExclusive(&owned_win_v3_lock);
    if (owned_win_v3_slots[index].refs) owned_win_v3_slots[index].refs--;
    ReleaseSRWLockExclusive(&owned_win_v3_lock);
}

static void owned_win_v3_end_consume(uint32_t index, int consumed) {
    AcquireSRWLockExclusive(&owned_win_v3_lock);
    if (consumed) memset(&owned_win_v3_slots[index], 0, sizeof(owned_win_v3_slots[index]));
    else owned_win_v3_slots[index].closing = 0;
    ReleaseSRWLockExclusive(&owned_win_v3_lock);
}

static void owned_win_v3_free_argv(char** argv, int64_t argc) {
    if (!argv) return;
    for (int64_t i = 0; i <= argc + 1; i++) free(argv[i]);
    free(argv);
}

static char** owned_win_v3_copy_argv(const char* command_data, uint64_t command_len,
                                     SplArray* args, int64_t* argc_out, int* error_out) {
    *argc_out = -1; *error_out = EINVAL;
    if (!command_data || !args || command_len == 0 || command_len > OWNED_WIN_V3_MAX_ARG_BYTES ||
        memchr(command_data, '\0', (size_t)command_len)) return NULL;
    int64_t argc = rt_array_len(args);
    if (argc < 0 || argc > OWNED_WIN_V3_MAX_ARGS) return NULL;
    char** argv = (char**)calloc((size_t)argc + 2, sizeof(char*));
    if (!argv) { *error_out = ENOMEM; return NULL; }
    argv[0] = (char*)malloc((size_t)command_len + 1);
    if (!argv[0]) { owned_win_v3_free_argv(argv, argc); *error_out = ENOMEM; return NULL; }
    memcpy(argv[0], command_data, (size_t)command_len); argv[0][command_len] = '\0';
    for (int64_t i = 0; i < argc; i++) {
        int64_t value = rt_array_get(args, i);
        int64_t length = rt_string_len(value);
        const uint8_t* data = rt_string_data(value);
        if (length < 0 || !data || (uint64_t)length > OWNED_WIN_V3_MAX_ARG_BYTES ||
            memchr(data, '\0', (size_t)length)) { owned_win_v3_free_argv(argv, argc); return NULL; }
        argv[i + 1] = (char*)malloc((size_t)length + 1);
        if (!argv[i + 1]) { owned_win_v3_free_argv(argv, argc); *error_out = ENOMEM; return NULL; }
        memcpy(argv[i + 1], data, (size_t)length); argv[i + 1][length] = '\0';
    }
    *argc_out = argc; *error_out = 0;
    return argv;
}

static SplArray* owned_win_v3_result_values(const RtOwnedProcessResultV2* result) {
    const int64_t values[] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, result->exit_code,
        result->timed_out, result->cancel_requested, result->term_sent, result->kill_sent,
        result->identity_revalidated, result->reaped, result->stdout_truncated,
        result->stderr_truncated, (int64_t)result->stdout_bytes_seen,
        (int64_t)result->stderr_bytes_seen, (int64_t)result->stdout_bytes_kept,
        (int64_t)result->stderr_bytes_kept, result->runtime_error };
    return owned_win_v3_values(values, 15);
}

/* A start whose receipt projection cannot be allocated must not orphan the
 * child: cancel, drain and collect the core lease before reporting NULL. */
static void owned_win_v3_discard(RtOwnedProcessTokenV2 token) {
    RtOwnedProcessCancelReceipt cancel; RtOwnedProcessPollReceiptV2 poll; RtOwnedProcessResultV2 result;
    char out[8192], err[8192];
    (void)rt_process_owned_cancel_v2(token, &cancel);
    for (int i = 0; i < 4096; i++) {
        memset(&poll, 0, sizeof(poll));
        (void)rt_process_owned_poll_v2(token, 50, out, sizeof(out), err, sizeof(err), &poll);
        if (poll.terminal && poll.stdout_bytes_delivered == 0 && poll.stderr_bytes_delivered == 0) break;
    }
    (void)rt_process_owned_collect_v2(token, &result);
}

static SplArray* owned_win_v3_start(const char* command_data, uint64_t command_len,
                                    SplArray* args, SplArray* input, int64_t timeout_ms,
                                    int64_t term_grace_ms, int64_t max_output_bytes) {
    int64_t values[4] = {0, RT_OWNED_PROCESS_OPAQUE_V3_VERSION, 0, EINVAL};
    int64_t argc = -1, input_len = -1; int copy_error = EINVAL;
    uint8_t* input_copy = NULL; uint32_t index = 0; uint64_t handle = 0;
    RtOwnedProcessTokenV2 token = {0, 0}; RtOwnedProcessStartReceiptV2 receipt;
    memset(&receipt, 0, sizeof(receipt));
    /* Allocate the fixed projection before any authority exists. */
    SplArray* projected = owned_win_v3_values(values, 4);
    if (!projected) return NULL;
    char** argv = owned_win_v3_copy_argv(command_data, command_len, args, &argc, &copy_error);
    if (!argv) { values[3] = copy_error; goto done; }
    input_len = input ? rt_array_len(input) : -1;
    if (input_len < 0 || (uint64_t)input_len > RT_OWNED_PROCESS_MAX_INPUT_BYTES ||
        max_output_bytes < 0 || (uint64_t)max_output_bytes > RT_OWNED_ABI_MAX_OUTPUT_BYTES) goto done;
    if (rt_array_bytes_validate((int64_t)(uintptr_t)input) != input_len) goto done;
    if (input_len) {
        input_copy = (uint8_t*)malloc((size_t)input_len);
        if (!input_copy) { values[3] = ENOMEM; goto done; }
        if (rt_array_bytes_copy_checked((int64_t)(uintptr_t)input, input_copy, input_len) != input_len) goto done;
    }
    if (!owned_win_v3_reserve(&index, &handle)) { values[3] = EAGAIN; goto done; }
    if (!rt_process_owned_start_v3(argv[0], (const char* const*)argv, input_copy,
                                   (uint64_t)input_len, timeout_ms, term_grace_ms,
                                   (uint64_t)max_output_bytes, &token, &receipt)) {
        values[3] = receipt.runtime_error ? receipt.runtime_error : EIO;
        owned_win_v3_drop(index); goto done;
    }
    owned_win_v3_publish(index, token);
    values[0] = (int64_t)handle; values[2] = 1; values[3] = 0;
done:
    free(input_copy);
    owned_win_v3_free_argv(argv, argc);
    for (int i = 0; i < 4; i++) {
        if (!rt_array_set(projected, i, rt_value_int(values[i]))) {
            rt_array_free(projected);
            if (values[2]) {
                RtOwnedProcessTokenV2 owned; uint32_t slot;
                if (owned_win_v3_take(values[0], 1, &owned, &slot)) {
                    owned_win_v3_discard(owned); owned_win_v3_end_consume(slot, 1);
                }
            }
            return NULL;
        }
    }
    return projected;
}

static SplArray* owned_win_v3_poll(int64_t handle, int64_t wait_ms,
                                   int64_t stdout_capacity, int64_t stderr_capacity) {
    RtOwnedProcessTokenV2 token; uint32_t index;
    if (wait_ms < 0 || wait_ms > 1000) return owned_win_v3_poll_error(EINVAL);
    if (stdout_capacity < 0 || stderr_capacity < 0 || stdout_capacity > OWNED_WIN_V3_MAX_POLL_BYTES ||
        stderr_capacity > OWNED_WIN_V3_MAX_POLL_BYTES) return owned_win_v3_poll_error(EINVAL);
    if (!owned_win_v3_take(handle, 0, &token, &index)) return owned_win_v3_poll_error(RT_OWNED_PROCESS_WINDOWS_STALE_ERROR);
    char* out = (char*)malloc((size_t)stdout_capacity + 1);
    char* err = (char*)malloc((size_t)stderr_capacity + 1);
    if (!out || !err) {
        free(out); free(err); owned_win_v3_release_ref(index);
        return owned_win_v3_poll_error(ENOMEM);
    }
    RtOwnedProcessPollReceiptV2 receipt;
    memset(&receipt, 0, sizeof(receipt));
    receipt.version = RT_OWNED_PROCESS_ASYNC_VERSION;
    if (!rt_process_owned_poll_v2(token, wait_ms, out,
            (uint64_t)stdout_capacity + (stdout_capacity ? 1 : 0), err,
            (uint64_t)stderr_capacity + (stderr_capacity ? 1 : 0), &receipt) &&
        receipt.runtime_error == 0)
        receipt.runtime_error = EIO;
    owned_win_v3_release_ref(index);
    int64_t fields[] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, receipt.live, receipt.terminal,
        receipt.cancel_requested, receipt.timed_out, receipt.term_sent, receipt.kill_sent, receipt.reaped,
        receipt.stdout_truncated, receipt.stderr_truncated, (int64_t)receipt.stdout_bytes_seen,
        (int64_t)receipt.stderr_bytes_seen, (int64_t)receipt.stdout_bytes_kept,
        (int64_t)receipt.stderr_bytes_kept, (int64_t)receipt.stdout_bytes_delivered,
        (int64_t)receipt.stderr_bytes_delivered, receipt.runtime_error };
    uint64_t out_count = receipt.stdout_bytes_delivered, err_count = receipt.stderr_bytes_delivered;
    if (out_count > (uint64_t)stdout_capacity) out_count = (uint64_t)stdout_capacity;
    if (err_count > (uint64_t)stderr_capacity) err_count = (uint64_t)stderr_capacity;
    SplArray* out_value = rt_array_new((int64_t)out_count);
    SplArray* err_value = rt_array_new((int64_t)err_count);
    int ok = out_value && err_value;
    for (uint64_t i = 0; ok && i < out_count; i++)
        ok = rt_array_push(out_value, rt_value_int((unsigned char)out[i]));
    for (uint64_t i = 0; ok && i < err_count; i++)
        ok = rt_array_push(err_value, rt_value_int((unsigned char)err[i]));
    free(out); free(err);
    if (!ok) {
        if (out_value) rt_array_free(out_value);
        if (err_value) rt_array_free(err_value);
        return NULL;
    }
    return owned_win_v3_poll_tuple(out_value, err_value, owned_win_v3_values(fields, 17));
}

static SplArray* owned_win_v3_input(int64_t handle) {
    int64_t values[39] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, 0, 0, 0, 0, 0, RT_OWNED_PROCESS_WINDOWS_STALE_ERROR };
    RtOwnedProcessInputReceiptV3 receipt; RtOwnedProcessTokenV2 token; uint32_t index;
    if (!owned_win_v3_take(handle, 0, &token, &index)) return owned_win_v3_values(values, 39);
    (void)rt_process_owned_input_receipt_v3(token, &receipt); owned_win_v3_release_ref(index);
    values[1] = (int64_t)receipt.input_bytes_accepted; values[2] = (int64_t)receipt.input_bytes_written;
    values[3] = receipt.stdin_closed; values[4] = receipt.terminal; values[5] = receipt.reaped;
    values[6] = receipt.runtime_error;
    for (int i = 0; i < 32; i++) values[7 + i] = receipt.input_sha256[i];
    return owned_win_v3_values(values, 39);
}

static SplArray* owned_win_v3_cancel(int64_t handle) {
    int64_t values[4] = { RT_OWNED_PROCESS_OPAQUE_V3_VERSION, 0, 0, RT_OWNED_PROCESS_WINDOWS_STALE_ERROR };
    RtOwnedProcessCancelReceipt receipt; RtOwnedProcessTokenV2 token; uint32_t index;
    if (!owned_win_v3_take(handle, 0, &token, &index)) return owned_win_v3_values(values, 4);
    (void)rt_process_owned_cancel_v2(token, &receipt); owned_win_v3_release_ref(index);
    values[1] = receipt.accepted; values[2] = receipt.term_sent; values[3] = receipt.runtime_error;
    return owned_win_v3_values(values, 4);
}

/* consume=0: result (observation). consume=1: collect/release, which ends the
 * opaque lease once the core lease is consumed (or reaped with a terminal
 * provider error, matching the POSIX adapter). */
static SplArray* owned_win_v3_result(int64_t handle, int consume, int* consumed_out) {
    RtOwnedProcessResultV2 result; RtOwnedProcessTokenV2 token; uint32_t index;
    memset(&result, 0, sizeof(result));
    if (consumed_out) *consumed_out = 0;
    if (!owned_win_v3_take(handle, consume, &token, &index)) {
        result.exit_code = -1; result.runtime_error = RT_OWNED_PROCESS_WINDOWS_STALE_ERROR;
        return owned_win_v3_result_values(&result);
    }
    if (!consume) {
        (void)rt_process_owned_result_v2(token, &result); owned_win_v3_release_ref(index);
        return owned_win_v3_result_values(&result);
    }
    int consumed = rt_process_owned_collect_v2(token, &result) ? 1 : 0;
    if (!consumed && result.reaped && result.runtime_error != EAGAIN && result.runtime_error != EBUSY)
        consumed = 1;
    owned_win_v3_end_consume(index, consumed);
    if (consumed_out) *consumed_out = consumed;
    return owned_win_v3_result_values(&result);
}
#endif /* Windows opaque V3 adapter */

SplArray* rt_process_owned_v3_start_value(const char* command_data,
        uint64_t command_len, SplArray* args, SplArray* input,
        int64_t timeout_ms, int64_t term_grace_ms, int64_t max_output_bytes) {
#ifdef RT_OWNED_WIN32_V3_ADAPTER
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_value",
        owned_win_v3_start(command_data, command_len, args, input, timeout_ms,
                           term_grace_ms, max_output_bytes));
#else
    (void)command_data; (void)command_len; (void)args; (void)input;
    (void)timeout_ms; (void)term_grace_ms; (void)max_output_bytes;
    SplArray* values = owned_v3_unsupported_words(4, 3);
    if (values) {
        (void)rt_array_set(values, 0, rt_value_int(0));
        (void)rt_array_set(values, 1,
            rt_value_int(RT_OWNED_PROCESS_OPAQUE_V3_VERSION));
    }
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_value", values);
#endif
}

SplArray* rt_process_owned_v3_start_pinned_value(int64_t executable_handle,
        SplArray* args, SplArray* input, int64_t timeout_ms,
        int64_t term_grace_ms, int64_t max_output_bytes) {
    (void)executable_handle; (void)args; (void)input; (void)timeout_ms;
    (void)term_grace_ms; (void)max_output_bytes;
    SplArray* values = rt_array_new(4);
    if (!values) return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_pinned_value", NULL);
    const int64_t fields[] = {0, RT_OWNED_PROCESS_OPAQUE_V3_VERSION, 0, ENOTSUP};
    for (int i = 0; i < 4; i++) if (!rt_array_push(values, rt_value_int(fields[i]))) { rt_array_free(values); return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_pinned_value", NULL); }
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_start_pinned_value", values);
}

SplArray* rt_process_owned_v3_poll_value(int64_t handle, int64_t wait_ms,
        int64_t stdout_capacity, int64_t stderr_capacity) {
#ifdef RT_OWNED_WIN32_V3_ADAPTER
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_poll_value",
        owned_win_v3_poll(handle, wait_ms, stdout_capacity, stderr_capacity));
#else
    (void)handle; (void)wait_ms; (void)stdout_capacity; (void)stderr_capacity;
    SplArray* out = rt_array_new(0); SplArray* err = rt_array_new(0);
    SplArray* receipt = owned_v3_unsupported_words(17, 16);
    SplArray* tuple = rt_array_new(3);
    if (out && err && receipt && tuple &&
        rt_array_push(tuple, (int64_t)(uintptr_t)out) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)err) &&
        rt_array_push(tuple, (int64_t)(uintptr_t)receipt)) return SIMPLE_RT_NONNULL("rt_process_owned_v3_poll_value", tuple);
    rt_array_free(tuple); rt_array_free(out); rt_array_free(err);
    rt_array_free(receipt); return SIMPLE_RT_NONNULL("rt_process_owned_v3_poll_value", NULL);
#endif
}

#ifdef RT_OWNED_WIN32_V3_ADAPTER
SplArray* rt_process_owned_v3_input_value(int64_t handle) {
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_input_value", owned_win_v3_input(handle));
}
SplArray* rt_process_owned_v3_cancel_value(int64_t handle) {
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_cancel_value", owned_win_v3_cancel(handle));
}
SplArray* rt_process_owned_v3_result_value(int64_t handle) {
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_result_value", owned_win_v3_result(handle, 0, NULL));
}
SplArray* rt_process_owned_v3_collect_value(int64_t handle) {
    return SIMPLE_RT_NONNULL("rt_process_owned_v3_collect_value", owned_win_v3_result(handle, 1, NULL));
}
bool rt_process_owned_v3_release_value(int64_t handle) {
    int consumed = 0;
    SplArray* values = owned_win_v3_result(handle, 1, &consumed);
    if (values) rt_array_free(values);
    return consumed != 0;
}
#else
SplArray* rt_process_owned_v3_input_value(int64_t handle) {
    (void)handle; return owned_v3_unsupported_words(39, 6);
}
SplArray* rt_process_owned_v3_cancel_value(int64_t handle) {
    (void)handle; return owned_v3_unsupported_words(4, 3);
}
SplArray* rt_process_owned_v3_result_value(int64_t handle) {
    (void)handle; return owned_v3_unsupported_words(15, 14);
}
SplArray* rt_process_owned_v3_collect_value(int64_t handle) {
    (void)handle; return owned_v3_unsupported_words(15, 14);
}
bool rt_process_owned_v3_release_value(int64_t handle) {
    (void)handle; return 0;
}
#endif /* RT_OWNED_WIN32_V3_ADAPTER */

#ifndef RT_OWNED_DARWIN_V4 /* Darwin implements V4 in the POSIX owner. */
static SplArray* pov4_unavailable_tuple(void) {
    SplArray* out = rt_array_new(0), *err = rt_array_new(0), *binding = rt_array_new(0);
    SplArray* words = rt_array_new(64), *tuple = rt_array_new(4);
    if (!out || !err || !binding || !words || !tuple) goto fail;
    for (int i = 0; i < 64; i++) {
        int64_t value = 0;
        if (i == 0) value = 4;
        else if (i == 1) value = 1;
        else if (i == 2) value = 64;
        else if (i == 3) value = 3;
        else if (i == 8) value = 9;
        else if (i == 10) value = 1;
        else if (i == 11) value = 10;
        else if (i == 12) value = ENOTSUP;
        else if (i == 13) value = 4;
        else if (i == 16 || i == 17 || (i >= 21 && i <= 27)) value = -1;
        else if (i == 42) value = 1;
        else if (i == 49 || i == 54) value = 2;
        if (!rt_array_push(words, rt_value_int(value))) goto fail;
    }
    if (!rt_array_push(tuple, (int64_t)(uintptr_t)out) ||
        !rt_array_push(tuple, (int64_t)(uintptr_t)err) ||
        !rt_array_push(tuple, (int64_t)(uintptr_t)binding) ||
        !rt_array_push(tuple, (int64_t)(uintptr_t)words)) goto fail;
    return tuple;
fail:
    if (tuple) rt_array_free(tuple); if (out) rt_array_free(out);
    if (err) rt_array_free(err); if (binding) rt_array_free(binding);
    if (words) rt_array_free(words); return NULL;
}

#ifndef RT_OWNED_WIN32_V4_IMPLEMENTED /* Win32 V4 provider owns these. */
SplArray* rt_process_observation_v4_capabilities_value(void) {
    const int64_t fields[8] = {4, 8, 0, 0, 0, 0, 0, ENOTSUP};
    SplArray* values = rt_array_new(8); if (!values) return SIMPLE_RT_NONNULL("rt_process_observation_v4_capabilities_value", NULL);
    for (int i=0;i<8;i++) if (!rt_array_push(values, rt_value_int(fields[i]))) {
        rt_array_free(values); return SIMPLE_RT_NONNULL("rt_process_observation_v4_capabilities_value", NULL);
    }
    return SIMPLE_RT_NONNULL("rt_process_observation_v4_capabilities_value", values);
}
#if !defined(__APPLE__) || defined(__unix__)
int64_t rt_process_observation_v4_pin_cwd_value(const char* path_data, uint64_t path_len) {
    (void)path_data; (void)path_len; return 0;
}
SplArray* rt_process_observation_v4_cwd_digest_value(int64_t handle) {
    (void)handle; return SIMPLE_RT_NONNULL("rt_process_observation_v4_cwd_digest_value", rt_array_new(0));
}
int rt_process_observation_v4_close_cwd_value(int64_t handle) { (void)handle; return 0; }
#endif
int64_t rt_process_observation_v4_reserve_value(void) { return -ENOTSUP; }
int64_t rt_process_observation_v4_reserved_matches_value(int64_t token,
    int64_t rh, int64_t rl, int64_t th, int64_t tl) {
    (void)token; (void)rh; (void)rl; (void)th; (void)tl; return -ENOTSUP;
}
int64_t rt_process_observation_v4_reserved_state_value(int64_t token) {
    (void)token; return -ENOTSUP;
}
int64_t rt_process_observation_v4_reserved_start_pinned_value(
    int64_t token, int64_t executable, int64_t cwd, SplArray* binding) {
    (void)token; (void)executable; (void)cwd; (void)binding; return -ENOTSUP;
}
int64_t rt_process_observation_v5_reserved_start_admitted_value(
    int64_t token, int64_t executable, int64_t cwd, SplArray* binding,
    int64_t expires_at_unix_ms) {
    (void)token;(void)executable;(void)cwd;(void)binding;(void)expires_at_unix_ms;
    return -ENOTSUP;
}
SplArray* rt_process_observation_v4_reserved_observe_value(
    int64_t token, int64_t wait_ns, int64_t retire) {
    (void)token; (void)wait_ns; (void)retire; return NULL;
}
SplArray* rt_process_observation_v4_reserved_ack_value(int64_t token, SplArray* digest) {
    (void)token; (void)digest; return NULL;
}
int64_t rt_process_observation_v4_reserved_confirm_release_value(int64_t token) {
    (void)token; return -ENOTSUP;
}
int64_t rt_process_observation_v4_reserved_abandon_value(int64_t token) {
    (void)token; return -ENOTSUP;
}
#endif /* !RT_OWNED_WIN32_V4_IMPLEMENTED */
int64_t rt_process_observation_v6_reserved_start_deferred_admitted_value(
        int64_t t,int64_t e,int64_t c,SplArray* b,int64_t expiry) {
    (void)t;(void)e;(void)c;(void)b;(void)expiry;return -ENOTSUP;
}
int64_t rt_process_observation_v6_reserved_poll_launch_value(int64_t t,int64_t retire) {
    (void)t;(void)retire;return -ENOTSUP;
}

#ifndef RT_OWNED_WIN32_V4_IMPLEMENTED
SplArray* rt_process_observation_v4_start_value(SplArray* binding) {
    (void)binding; return SIMPLE_RT_NONNULL("rt_process_observation_v4_start_value", pov4_unavailable_tuple());
}
SplArray* rt_process_observation_v4_start_pinned_value(int64_t executable_handle,
        int64_t cwd_handle, SplArray* binding) {
    (void)executable_handle; (void)cwd_handle; (void)binding; return SIMPLE_RT_NONNULL("rt_process_observation_v4_start_pinned_value", pov4_unavailable_tuple());
}
#endif
SplArray* rt_process_inspection_v1_start_pinned_value(int64_t executable_handle,
        int64_t cwd_handle, SplArray* binding, SplArray* atomic_input,
        SplArray* expected_input_digest) {
    (void)executable_handle; (void)cwd_handle; (void)binding;
    (void)atomic_input; (void)expected_input_digest;
    return SIMPLE_RT_NONNULL("rt_process_inspection_v1_start_pinned_value", pov4_unavailable_tuple());
}
SplArray* rt_process_inspection_v1_input_receipt_value(SplArray* ticket) {
    (void)ticket;
    SplArray* values = rt_array_new(75);
    if (!values) return SIMPLE_RT_NONNULL("rt_process_inspection_v1_input_receipt_value", NULL);
    for (int i=0;i<75;i++) if (!rt_array_push(values, rt_value_int(i==0 ? 1 : (i==10 ? ENOTSUP : 0)))) {
        rt_array_free(values); return SIMPLE_RT_NONNULL("rt_process_inspection_v1_input_receipt_value", NULL);
    }
    return SIMPLE_RT_NONNULL("rt_process_inspection_v1_input_receipt_value", values);
}
#ifndef RT_OWNED_WIN32_V4_IMPLEMENTED
SplArray* rt_process_observation_v4_poll_value(SplArray* ticket, int64_t wait_ns) {
    (void)ticket; (void)wait_ns; return SIMPLE_RT_NONNULL("rt_process_observation_v4_poll_value", pov4_unavailable_tuple());
}
SplArray* rt_process_observation_v4_cancel_value(SplArray* ticket, int64_t wait_ns) {
    (void)ticket; (void)wait_ns; return SIMPLE_RT_NONNULL("rt_process_observation_v4_cancel_value", pov4_unavailable_tuple());
}
SplArray* rt_process_observation_v4_collect_value(SplArray* ticket, int64_t wait_ns) {
    (void)ticket; (void)wait_ns; return SIMPLE_RT_NONNULL("rt_process_observation_v4_collect_value", pov4_unavailable_tuple());
}
SplArray* rt_process_observation_v4_ack_collect_value(SplArray* ticket, SplArray* digest) {
    (void)ticket; (void)digest; return SIMPLE_RT_NONNULL("rt_process_observation_v4_ack_collect_value", pov4_unavailable_tuple());
}
#endif /* !RT_OWNED_WIN32_V4_IMPLEMENTED */
#endif
#endif

#endif

/* Linux grouped-native owner is an opt-in broker ABI. Keep it in the
 * process-owned translation unit so every self-hosted runtime links the same
 * cgroup/pidfd implementation as the existing owned-process ABI. */
#if defined(__linux__) && !defined(RT_PROCESS_OWNED_CORE_ONLY)
#include "runtime_linux_group_owner_impl.h"
#endif

#if !defined(RT_PROCESS_OWNED_CORE_ONLY)
#include "runtime_sosix_darwin_snapshot_v1_impl.h"
/* SOSIX Darwin Seatbelt activation leaf; unsupported receipt elsewhere. */
#include "runtime_sosix_darwin_sandbox_v1.h"
#endif

/* Group-stream broker mode is explicitly unavailable outside its admitted
 * Linux provider. Keep generic process/SOSIX facades link-complete without
 * fabricating a lease or altering legacy Windows pipe ownership. */
#if !defined(__linux__) && !defined(RT_PROCESS_OWNED_CORE_ONLY)
static SplArray* group_stream_unavailable_v2(int count) {
    SplArray* values=rt_array_new((uint64_t)count);
    if(!values)return NULL;
    for(int i=0;i<count;i++) {
        int64_t word=count==2?(i==1?ENOTSUP:0):(i==0?ENOTSUP:0);
        if(!rt_array_push(values,rt_value_int(word))){rt_array_free(values);return NULL;}
    }
    return values;
}
SplArray* rt_linux_group_available_capacity_v1(const char* path, uint64_t path_len) {
    (void)path; (void)path_len;
    return group_stream_unavailable_v2(3);
}
SplArray* rt_linux_group_parent_acquire_v1(const char* attempt, uint64_t attempt_len,
        const char* identity, uint64_t identity_len) {
    (void)attempt; (void)attempt_len; (void)identity; (void)identity_len;
    return group_stream_unavailable_v2(4);
}
SplArray* rt_linux_group_parent_acquire_at_v2(const char* path, uint64_t path_len,
        const char* attempt, uint64_t attempt_len, const char* identity, uint64_t identity_len) {
    (void)path; (void)path_len; (void)attempt; (void)attempt_len;
    (void)identity; (void)identity_len;
    return group_stream_unavailable_v2(4);
}
int64_t rt_linux_group_parent_release_v1(int64_t token) {
    (void)token; return ENOTSUP;
}
SplArray* rt_linux_group_launch_broker_v1(const char* program, uint64_t program_len,
        const char* digest, uint64_t digest_len, SplArray* args) {
    (void)program; (void)program_len; (void)digest; (void)digest_len; (void)args;
    return group_stream_unavailable_v2(2);
}
SplArray* rt_linux_group_start_v1(const char* program, uint64_t program_len,
        const char* digest, uint64_t digest_len, SplArray* args, SplArray* environment,
        const char* directory, uint64_t directory_len, const char* root, uint64_t root_len,
        const char* identity, uint64_t identity_len, int64_t memory_limit, int64_t timeout_ms,
        const char* stdout_path, uint64_t stdout_len, const char* stderr_path, uint64_t stderr_len) {
    (void)program; (void)program_len; (void)digest; (void)digest_len; (void)args; (void)environment;
    (void)directory; (void)directory_len; (void)root; (void)root_len; (void)identity; (void)identity_len;
    (void)memory_limit; (void)timeout_ms; (void)stdout_path; (void)stdout_len;
    (void)stderr_path; (void)stderr_len;
    return group_stream_unavailable_v2(2);
}
SplArray* rt_linux_group_poll_v1(int64_t token) {
    (void)token; return group_stream_unavailable_v2(10);
}
int64_t rt_linux_group_cancel_v1(int64_t token) {
    (void)token; return ENOTSUP;
}
SplArray* rt_linux_group_collect_v1(int64_t token) {
    (void)token; return group_stream_unavailable_v2(10);
}
int64_t rt_linux_group_stream_admit_profiled_v3(const char*d,int64_t dn,const char*b,int64_t bn,
        const char*p,int64_t pn,SplArray*w) {
    (void)d;(void)dn;(void)b;(void)bn;(void)p;(void)pn;(void)w;return ENOTSUP;
}
int64_t rt_linux_group_stream_verify_broker_profiled_v3(const char*d,int64_t dn,const char*b,int64_t bn,
        const char*p,int64_t pn,SplArray*w) {
    (void)d;(void)dn;(void)b;(void)bn;(void)p;(void)pn;(void)w;return ENOTSUP;
}
SplArray* rt_linux_group_parent_acquire_profiled_at_v3(const char*p,uint64_t pn,const char*a,uint64_t an,const char*i,uint64_t in) {
    (void)p;(void)pn;(void)a;(void)an;(void)i;(void)in;return group_stream_unavailable_v2(4);
}
SplArray* rt_linux_group_launch_stream_broker_profiled_v3(const char*p,int64_t pn,const char*d,int64_t dn,
        SplArray*a,int64_t g,const char*r,int64_t rn,const char*i,int64_t in,
        const char*c,int64_t cn,int64_t deadline,const char*b,int64_t bn,const char*pd,int64_t pdn,SplArray*w) {
    (void)p;(void)pn;(void)d;(void)dn;(void)a;(void)g;(void)r;(void)rn;(void)i;(void)in;
    (void)c;(void)cn;(void)deadline;(void)b;(void)bn;(void)pd;(void)pdn;(void)w;return group_stream_unavailable_v2(2);
}
SplArray* rt_linux_group_start_stream_profiled_v3(const char*p,int64_t pn,const char*d,int64_t dn,
        SplArray*a,SplArray*e,const char*c,int64_t cn,const char*r,int64_t rn,
        const char*i,int64_t in,int64_t memory,int64_t timeout,int64_t deadline,
        const char*b,int64_t bn,const char*pd,int64_t pdn,SplArray*w) {
    (void)p;(void)pn;(void)d;(void)dn;(void)a;(void)e;(void)c;(void)cn;(void)r;(void)rn;
    (void)i;(void)in;(void)memory;(void)timeout;(void)deadline;(void)b;(void)bn;(void)pd;(void)pdn;(void)w;
    return group_stream_unavailable_v2(2);
}
int64_t rt_linux_group_stream_admit_v2(const char*p,int64_t n){(void)p;(void)n;return ENOTSUP;}
SplArray* rt_linux_group_launch_stream_broker_v2(const char*p,int64_t pn,const char*d,int64_t dn,
        SplArray*a,int64_t g,const char*r,int64_t rn,const char*i,int64_t in,
        const char*c,int64_t cn,int64_t deadline) {
    (void)p;(void)pn;(void)d;(void)dn;(void)a;(void)g;(void)r;(void)rn;(void)i;(void)in;
    (void)c;(void)cn;(void)deadline;return group_stream_unavailable_v2(2);
}
SplArray* rt_linux_group_start_stream_v2(const char*p,int64_t pn,const char*d,int64_t dn,
        SplArray*a,SplArray*e,const char*c,int64_t cn,const char*r,int64_t rn,
        const char*i,int64_t in,int64_t memory,int64_t timeout,int64_t deadline) {
    (void)p;(void)pn;(void)d;(void)dn;(void)a;(void)e;(void)c;(void)cn;(void)r;(void)rn;
    (void)i;(void)in;(void)memory;(void)timeout;(void)deadline;return group_stream_unavailable_v2(2);
}
int64_t rt_linux_group_stream_recover_lease_v2(const char*r,int64_t n,const char*i,int64_t m){(void)r;(void)n;(void)i;(void)m;return -1;}
int64_t rt_linux_group_stream_no_child_scope_v2(const char*r,int64_t n,const char*i,int64_t m){(void)r;(void)n;(void)i;(void)m;return -1;}
int64_t rt_linux_group_stream_collect_no_child_v2(const char*r,int64_t n,const char*i,int64_t m){(void)r;(void)n;(void)i;(void)m;return ENOTSUP;}
SplArray* rt_linux_group_collected_stream_v2(int64_t token){(void)token;return group_stream_unavailable_v2(10);}
int64_t rt_linux_group_stream_release_inherited_v2(void){return ENOTSUP;}
#endif
