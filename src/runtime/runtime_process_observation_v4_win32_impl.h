/* Win32 process observation V4 provider. Included only by
 * runtime_process_owned.c inside its _WIN32 region (not CORE_ONLY).
 *
 * Wire contract is the POSIX/Darwin V4 ABI exactly (64-word receipt, tuple4,
 * POV4REQ request codec, POV4FRZ frozen digest, reservation states 1..5).
 * The POSIX helpers live inside the POSIX owner and are not compiled here, so
 * the wire codec below is a deliberate private copy; keep it in step with
 * pov4_parse_request_bytes / pov4_words_base / pov4_snapshot_digest.
 *
 * Win32 mechanisms behind each advertised capability:
 *   PROCESS_GROUP_RETIRE  Job Object, KILL_ON_JOB_CLOSE; tree empty means the
 *                         job's ActiveProcesses reached 0; TERM/KILL are
 *                         TerminateJobObject.
 *   WIN32_HANDLE_PIN_EXEC executable held open GENERIC_READ, share READ only:
 *                         no writer, rename or delete can exist while pinned;
 *                         the loader's own read/execute open still succeeds.
 *   WIN32_SUSPENDED_EXEC_PROOF  CREATE_SUSPENDED; before ResumeThread the
 *                         child's image (QueryFullProcessImageNameW) must be
 *                         the pinned file (volume serial + file index).
 *   PINNED_CWD            every path component held open without
 *                         FILE_SHARE_DELETE (no rename/delete), final path
 *                         verified with GetFinalPathNameByHandleW.
 *   EXACT_ENV             explicit CREATE_UNICODE_ENVIRONMENT block.
 *   ABSOLUTE_DEADLINE     QueryPerformanceCounter deadlines.
 *   WAIT4                 GetExitCodeProcess + GetProcessTimes + peak working set.
 *   TWO_PHASE_COLLECT     frozen digest + ack, as POSIX.
 * Not provided: RLIMIT_AS / memory enforcement, PTRACE_EXEC, V6 deferred
 * launch, inspection V1 atomic input (all fall back to ENOTSUP). */
#include <psapi.h>
#include <time.h>

#ifndef ESTALE
#define ESTALE RT_OWNED_PROCESS_WINDOWS_STALE_ERROR
#endif
#ifndef EPROTO
#define EPROTO 134
#endif
#ifndef CLOCK_REALTIME
#define CLOCK_REALTIME 0
#endif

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
#define POV4W_PINS 16
#define POV4W_MAX_DEPTH 64

enum Pov4wWord {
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
    POV4_STATUS_RUNNING = 1, POV4_STATUS_TERMINAL = 2,
    POV4_STATUS_REJECTED = 3, POV4_STATUS_CLEANUP_PENDING = 4,
    POV4_PHASE_RUNNING = 2, POV4_PHASE_TERM = 3, POV4_PHASE_KILL = 4,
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
    POV4_EXEC_CONFIRMED = 3, POV4_EXEC_FAILED = 4,
    POV4_STREAM_OPEN = 1, POV4_STREAM_EOF = 2,
    POV4_STREAM_ERROR = 3, POV4_STREAM_DEADLINE = 4,
    POV4_ENFORCEMENT_NONE = 1, POV4_ENFORCEMENT_RLIMIT_AS = 3,
    POV4_DESCENDANT_LEADER = 1, POV4_DESCENDANT_PROCESS_GROUP = 2,
    POV4_CLOCK_MONOTONIC = 1,
    POV4_VALID_REQUEST = 1, POV4_VALID_EXEC = 2, POV4_VALID_CLOCK = 4,
    POV4_VALID_DIRECT_RSS = 8, POV4_VALID_TREE_CONTROL = 64,
    POV4_VALID_FROZEN = 128
};

enum {
    POV4_CAP_PINNED_CWD = 1 << 1, POV4_CAP_EXACT_ENV = 1 << 3,
    POV4_CAP_ABSOLUTE_DEADLINE = 1 << 4, POV4_CAP_WAIT4 = 1 << 5,
    POV4_CAP_TWO_PHASE_COLLECT = 1 << 7, POV4_CAP_LEADER_ONLY = 1 << 8,
    POV4_CAP_PROCESS_GROUP_RETIRE = 1 << 11,
    POV4_CAP_WIN32_HANDLE_PIN_EXEC = 1 << 12,
    POV4_CAP_WIN32_SUSPENDED_EXEC_PROOF = 1 << 13
};
#define POV4_WIN32_CAPABILITIES (POV4_CAP_PINNED_CWD | POV4_CAP_EXACT_ENV | \
    POV4_CAP_ABSOLUTE_DEADLINE | POV4_CAP_WAIT4 | POV4_CAP_TWO_PHASE_COLLECT | \
    POV4_CAP_LEADER_ONLY | POV4_CAP_PROCESS_GROUP_RETIRE | \
    POV4_CAP_WIN32_HANDLE_PIN_EXEC | POV4_CAP_WIN32_SUSPENDED_EXEC_PROOF)

/* ---- clock, random, arrays ------------------------------------------- */
static int64_t pov4w_now_ns(void) {
    LARGE_INTEGER f, c;
    if (!QueryPerformanceFrequency(&f) || f.QuadPart <= 0 ||
        !QueryPerformanceCounter(&c) || c.QuadPart < 0) return -1;
    int64_t sec = c.QuadPart / f.QuadPart, rem = c.QuadPart % f.QuadPart;
    if (sec > INT64_MAX / 1000000000LL - 1) return -1;
    return sec * 1000000000LL + rem * 1000000000LL / f.QuadPart;
}
static int64_t pov4w_nominal_ns(void) {
    LARGE_INTEGER f;
    if (!QueryPerformanceFrequency(&f) || f.QuadPart <= 0) return 0;
    int64_t n = (1000000000LL + f.QuadPart - 1) / f.QuadPart;
    return n > 0 ? n : 1;
}
/* Submission admission uses wall time; only the clock call is substituted. */
static int pov4w_realtime(int clock_id, struct timespec* now) {
    (void)clock_id;
    FILETIME ft; GetSystemTimePreciseAsFileTime(&ft);
    uint64_t t = ((uint64_t)ft.dwHighDateTime << 32) | ft.dwLowDateTime;
    if (t < 116444736000000000ULL) return -1;
    t -= 116444736000000000ULL; /* 1601 -> 1970, 100 ns units */
    now->tv_sec = (time_t)(t / 10000000ULL);
    now->tv_nsec = (long)((t % 10000000ULL) * 100ULL);
    return 0;
}
#define POV5_ADMISSION_CLOCK_GETTIME pov4w_realtime
#include "runtime_process_submission_admission_v5.h"

static int pov4w_mint(uint64_t* value) {
    for (int attempt = 0; attempt < 32; attempt++) {
        RtOwnedProcessTokenV2 token;
        if (!owned_win_random_token(&token)) break;
        uint64_t candidate = 0;
        memcpy(&candidate, &token, sizeof(candidate) < sizeof(token) ? sizeof(candidate) : sizeof(token));
        candidate &= (uint64_t)INT64_MAX;
        if (candidate) { *value = candidate; return 1; }
    }
    errno = EAGAIN; return 0;
}

static void pov4w_store_u64_le(uint8_t* out, uint64_t v) {
    for (int i = 0; i < 8; i++) out[i] = (uint8_t)(v >> (8 * i));
}

static SplArray* pov4w_values(const int64_t* values, int64_t count) {
    SplArray* a = rt_array_new(count);
    if (!a) return NULL;
    for (int64_t i = 0; i < count; i++)
        if (!rt_array_push(a, rt_value_int(values[i]))) { rt_array_free(a); return NULL; }
    return a;
}
static SplArray* pov4w_bytes(const uint8_t* bytes, uint64_t count) {
    SplArray* a = rt_array_new((int64_t)count);
    if (!a) return NULL;
    for (uint64_t i = 0; i < count; i++)
        if (!rt_array_push(a, rt_value_int(bytes[i]))) { rt_array_free(a); return NULL; }
    return a;
}
static SplArray* pov4w_tuple4(const uint8_t* out, uint64_t out_count,
                              const uint8_t* err, uint64_t err_count,
                              const uint8_t* binding, uint64_t binding_count,
                              const int64_t words[POV4_WORDS]) {
    SplArray* o = pov4w_bytes(out, out_count);
    SplArray* e = pov4w_bytes(err, err_count);
    SplArray* b = pov4w_bytes(binding, binding_count);
    SplArray* w = pov4w_values(words, POV4_WORDS);
    SplArray* t = NULL;
    if (o && e && b && w && (t = rt_array_new(4)) &&
        rt_array_push(t, (int64_t)(uintptr_t)o) && rt_array_push(t, (int64_t)(uintptr_t)e) &&
        rt_array_push(t, (int64_t)(uintptr_t)b) && rt_array_push(t, (int64_t)(uintptr_t)w))
        return t;
    if (t) rt_array_free(t);
    if (o) rt_array_free(o);
    if (e) rt_array_free(e);
    if (b) rt_array_free(b);
    if (w) rt_array_free(w);
    return NULL;
}

static void pov4w_tuple4_free(SplArray* t) {
    if (!t) return;
    if (rt_array_len(t) == 4)
        for (int i = 0; i < 4; i++) {
            SplArray* item = (SplArray*)(uintptr_t)rt_array_get(t, i);
            if (item) rt_array_free(item);
        }
    rt_array_free(t);
}

/* ---- request codec (copy of the POSIX codec) --------------------------- */
typedef struct Pov4wRequest {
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
} Pov4wRequest;

typedef struct Pov4wCursor { const uint8_t* bytes; uint64_t length, offset; } Pov4wCursor;

/* Canonical absolute directory. POSIX form "/a/b" or Windows drive form
 * "c:/a/b" (host_path_native); forward slashes only, no empty/./.. segment,
 * no trailing slash, not a bare root. */
static int pov4w_canonical_directory(const char* value) {
    size_t length, start;
    if (!value || (length = strlen(value)) == 0) return 0;
    if (value[0] == '/') start = 0;
    else if (length >= 3 && ((value[0] >= 'a' && value[0] <= 'z') ||
             (value[0] >= 'A' && value[0] <= 'Z')) && value[1] == ':' && value[2] == '/')
        start = 2;
    else return 0;
    if (length <= start + 1 || value[length - 1] == '/' || strchr(value, '\\')) return 0;
    for (size_t i = start; i < length; i++) {
        if (value[i] == '/' && i + 1 < length && value[i + 1] == '/') return 0;
        if (value[i] == '/' && i + 2 < length && value[i + 1] == '.' &&
            (value[i + 2] == '/' || (value[i + 2] == '.' &&
             (i + 3 == length || value[i + 3] == '/')))) return 0;
        if (value[i] == '/' && i + 2 == length && value[i + 1] == '.') return 0;
    }
    return 1;
}

static int pov4w_read_u64(Pov4wCursor* c, uint64_t* value) {
    if (c->offset > c->length || c->length - c->offset < 8) return 0;
    const uint8_t* at = c->bytes + c->offset;
    if (at[7] & 0x80) return 0;
    uint64_t r = 0;
    for (unsigned i = 0; i < 8; i++) r |= (uint64_t)at[i] << (8 * i);
    c->offset += 8; *value = r; return 1;
}

static int pov4w_utf8_valid(const uint8_t* bytes, uint64_t length) {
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
        if (code < minimum || code > 0x10ffff || (code >= 0xd800 && code <= 0xdfff)) return 0;
    }
    return 1;
}

static int pov4w_read_text(Pov4wCursor* c, char** value, uint64_t* length_out) {
    uint64_t length = 0;
    if (!pov4w_read_u64(c, &length) || length > POV4_MAX_TEXT_BYTES ||
        c->offset > c->length || length > c->length - c->offset ||
        !pov4w_utf8_valid(c->bytes + c->offset, length)) return 0;
    char* copy = (char*)RT_OWNED_HOST_MALLOC((size_t)length + 1);
    if (!copy) { errno = ENOMEM; return 0; }
    memcpy(copy, c->bytes + c->offset, (size_t)length);
    copy[length] = '\0'; c->offset += length;
    *value = copy;
    if (length_out) *length_out = length;
    return 1;
}

static void pov4w_request_free(Pov4wRequest* r) {
    if (r->argv) {
        for (int64_t i = 0; i < r->argc; i++) RT_OWNED_HOST_FREE(r->argv[i]);
        RT_OWNED_HOST_FREE(r->argv);
    }
    if (r->environment) {
        for (int64_t i = 0; i < r->environment_count; i++) RT_OWNED_HOST_FREE(r->environment[i]);
        RT_OWNED_HOST_FREE(r->environment);
    }
    RT_OWNED_HOST_FREE(r->canonical_cwd);
    RT_OWNED_HOST_FREE(r->canonical_pinned_directory);
    memset(r, 0, sizeof(*r));
}

static int pov4w_parse_request_bytes(const uint8_t* bytes, uint64_t length, Pov4wRequest* r) {
    static const uint8_t magic[8] = {'P','O','V','4','R','E','Q',0};
    memset(r, 0, sizeof(*r));
    if (!bytes || length < sizeof(magic) || length > POV4_MAX_REQUEST_BYTES ||
        memcmp(bytes, magic, sizeof(magic)) != 0) { errno = EPROTO; return 0; }
    owned_sha256(bytes, (size_t)length, r->request_digest);
    Pov4wCursor c = {bytes, length, sizeof(magic)};
    char* prior_key = NULL;
    uint64_t version = 0, wall = 0, grace = 0, cleanup = 0;
    uint64_t stdout_limit = 0, stderr_limit = 0, memory_limit = 0;
    uint64_t enforcement = 0, descendant = 0, resolution = 0;
    if (!pov4w_read_u64(&c, &version) || version != POV4_REQUEST_CODEC_VERSION ||
        !pov4w_read_u64(&c, &r->capability_bits) ||
        !pov4w_read_u64(&c, &wall) || !pov4w_read_u64(&c, &grace) ||
        !pov4w_read_u64(&c, &cleanup) || !pov4w_read_u64(&c, &stdout_limit) ||
        !pov4w_read_u64(&c, &stderr_limit) || !pov4w_read_u64(&c, &memory_limit) ||
        !pov4w_read_u64(&c, &enforcement) || !pov4w_read_u64(&c, &descendant) ||
        !pov4w_read_u64(&c, &resolution) || !pov4w_read_u64(&c, &r->executable_pin_claim) ||
        c.offset > c.length || c.length - c.offset < 32) { errno = EPROTO; goto fail; }
    memcpy(r->executable_digest, c.bytes + c.offset, 32); c.offset += 32;
    if (!pov4w_read_text(&c, &r->canonical_cwd, NULL) ||
        !pov4w_read_text(&c, &r->canonical_pinned_directory, NULL) ||
        !pov4w_read_u64(&c, &r->cwd_pin_claim) ||
        c.offset > c.length || c.length - c.offset < 32) {
        if (errno != ENOMEM) errno = EPROTO;
        goto fail;
    }
    memcpy(r->cwd_digest, c.bytes + c.offset, 32); c.offset += 32;
    uint64_t argc = 0;
    if (!pov4w_read_u64(&c, &argc) || argc == 0 || argc > POV4_MAX_ARGS) { errno = EPROTO; goto fail; }
    r->argv = (char**)RT_OWNED_HOST_CALLOC((size_t)argc + 1, sizeof(char*));
    if (!r->argv) { errno = ENOMEM; goto fail; }
    r->argc = (int64_t)argc;
    for (uint64_t i = 0; i < argc; i++)
        if (!pov4w_read_text(&c, &r->argv[i], NULL)) { if (errno != ENOMEM) errno = EPROTO; goto fail; }
    uint64_t env_count = 0;
    if (!pov4w_read_u64(&c, &env_count) || env_count > POV4_MAX_ENV) { errno = EPROTO; goto fail; }
    r->environment = (char**)RT_OWNED_HOST_CALLOC((size_t)env_count + 1, sizeof(char*));
    if (!r->environment) { errno = ENOMEM; goto fail; }
    r->environment_count = (int64_t)env_count;
    for (uint64_t i = 0; i < env_count; i++) {
        char* key = NULL; char* value = NULL; uint64_t kl = 0, vl = 0;
        if (!pov4w_read_text(&c, &key, &kl) || !pov4w_read_text(&c, &value, &vl)) {
            RT_OWNED_HOST_FREE(key); RT_OWNED_HOST_FREE(value);
            if (errno != ENOMEM) errno = EPROTO;
            goto fail;
        }
        if (kl == 0 || strchr(key, '=') || (prior_key && strcmp(prior_key, key) >= 0)) {
            RT_OWNED_HOST_FREE(key); RT_OWNED_HOST_FREE(value); errno = EPROTO; goto fail;
        }
        char* joined = (char*)RT_OWNED_HOST_MALLOC((size_t)(kl + vl + 2));
        if (!joined) { RT_OWNED_HOST_FREE(key); RT_OWNED_HOST_FREE(value); errno = ENOMEM; goto fail; }
        memcpy(joined, key, (size_t)kl); joined[kl] = '=';
        memcpy(joined + kl + 1, value, (size_t)vl); joined[kl + vl + 1] = '\0';
        r->environment[i] = joined;
        RT_OWNED_HOST_FREE(prior_key); prior_key = key; RT_OWNED_HOST_FREE(value);
    }
    RT_OWNED_HOST_FREE(prior_key); prior_key = NULL;
    if (c.offset != c.length) { errno = EPROTO; goto fail; }
    if (r->capability_bits == 0 || wall > 3600000000000ULL || grace > 30000000000ULL ||
        cleanup > 30000000000ULL || stdout_limit > RT_OWNED_ABI_MAX_OUTPUT_BYTES ||
        stderr_limit > RT_OWNED_ABI_MAX_OUTPUT_BYTES ||
        stdout_limit > RT_OWNED_ABI_MAX_OUTPUT_BYTES - stderr_limit ||
        resolution == 0 || resolution > INT64_MAX ||
        r->executable_pin_claim == 0 || r->cwd_pin_claim == 0 ||
        !pov4w_canonical_directory(r->canonical_cwd) ||
        !pov4w_canonical_directory(r->canonical_pinned_directory) ||
        strcmp(r->canonical_cwd, r->canonical_pinned_directory) != 0 ||
        r->argv[0][0] == '\0' || descendant < 1 || descendant > 3 ||
        enforcement < POV4_ENFORCEMENT_NONE || enforcement > 5 ||
        (enforcement == POV4_ENFORCEMENT_NONE && memory_limit != 0) ||
        (enforcement == POV4_ENFORCEMENT_RLIMIT_AS && memory_limit == 0)) {
        errno = EINVAL; goto fail;
    }
    r->wall_budget_ns = (int64_t)wall; r->term_grace_ns = (int64_t)grace;
    r->cleanup_budget_ns = (int64_t)cleanup;
    r->stdout_limit = stdout_limit; r->stderr_limit = stderr_limit;
    r->memory_limit = memory_limit;
    r->enforcement_kind = (int)enforcement; r->descendant_policy = (int)descendant;
    r->max_clock_resolution_ns = (int64_t)resolution;
    return 1;
fail:
    RT_OWNED_HOST_FREE(prior_key);
    pov4w_request_free(r);
    return 0;
}

static int pov4w_request_from_value(SplArray* binding, Pov4wRequest* r) {
    int64_t length = binding ? rt_array_bytes_validate((int64_t)(uintptr_t)binding) : -1;
    if (length < 0 || (uint64_t)length > POV4_MAX_REQUEST_BYTES) { errno = EPROTO; return 0; }
    uint8_t* bytes = length > 0 ? (uint8_t*)RT_OWNED_HOST_MALLOC((size_t)length) : NULL;
    if (length > 0 && !bytes) { errno = ENOMEM; return 0; }
    if (length > 0 && rt_array_bytes_copy_checked((int64_t)(uintptr_t)binding, bytes, length) != length) {
        RT_OWNED_HOST_FREE(bytes); errno = EPROTO; return 0;
    }
    int ok = pov4w_parse_request_bytes(bytes, (uint64_t)length, r);
    RT_OWNED_HOST_FREE(bytes);
    return ok;
}

/* ---- receipts ----------------------------------------------------------- */
static void pov4w_words_base(int64_t w[POV4_WORDS], int kind, int status,
                             int64_t request_started_ns, int64_t prepared_ns) {
    memset(w, 0, sizeof(int64_t) * POV4_WORDS);
    w[POV4_VERSION] = POV4_VERSION_VALUE; w[POV4_PACKET_KIND] = kind;
    w[POV4_WORD_COUNT] = POV4_WORDS; w[POV4_STATUS] = status;
    w[POV4_PHASE] = status == POV4_STATUS_REJECTED ? POV4_PHASE_REJECTED : POV4_PHASE_RUNNING;
    w[POV4_EXEC_STATE] = status == POV4_STATUS_REJECTED ? POV4_EXEC_FAILED : POV4_EXEC_CONFIRMED;
    w[POV4_RAW_WAIT] = -1; w[POV4_EXIT_CODE] = -1;
    w[POV4_REQUEST_STARTED_NS] = request_started_ns; w[POV4_PREPARED_NS] = prepared_ns;
    for (int i = POV4_PROCESS_STARTED_NS; i <= POV4_CLEANUP_DEADLINE_NS; i++) w[i] = -1;
    w[POV4_STDOUT_STATE] = POV4_STREAM_EOF; w[POV4_STDERR_STATE] = POV4_STREAM_EOF;
    w[POV4_ENFORCEMENT_KIND] = POV4_ENFORCEMENT_NONE;
}

static void pov4w_set_clock(int64_t w[POV4_WORDS], int64_t nominal) {
    w[POV4_VALIDITY] |= POV4_VALID_CLOCK;
    w[POV4_CLOCK_ID] = POV4_CLOCK_MONOTONIC;
    w[POV4_CLOCK_NOMINAL_RES_NS] = nominal;
    w[POV4_CLOCK_EFFECTIVE_RES_NS] = nominal > POV4_EFFECTIVE_CLOCK_NS ? nominal : POV4_EFFECTIVE_CLOCK_NS;
    w[POV4_CLOCK_CPU_RES_NS] = 100; /* FILETIME units */
}

static SplArray* pov4w_rejected(int error, int phase, int reason, int64_t started,
                                int request_valid, const Pov4wRequest* request) {
    int64_t prepared = pov4w_now_ns();
    int64_t base = started < 0 ? 0 : started;
    if (prepared < base) prepared = base;
    int64_t w[POV4_WORDS];
    pov4w_words_base(w, POV4_KIND_POLL, POV4_STATUS_REJECTED, base, prepared);
    w[POV4_VALIDITY] = request_valid ? POV4_VALID_REQUEST : 0;
    w[POV4_FAILURE_PHASE] = phase; w[POV4_FAILURE_REASON] = reason;
    w[POV4_ERRNO] = error > 0 ? error : EIO;
    w[POV4_EXEC_ERRNO] = reason == POV4_REASON_EXEC ? w[POV4_ERRNO] : 0;
    if (request) {
        w[POV4_ENFORCEMENT_KIND] = request->enforcement_kind;
        w[POV4_MEMORY_LIMIT_BYTES] = (int64_t)request->memory_limit;
    }
    int64_t nominal = pov4w_nominal_ns();
    if (started >= 0 && nominal > 0) pov4w_set_clock(w, nominal);
    return pov4w_tuple4(NULL, 0, NULL, 0, NULL, 0, w);
}

/* ---- file identity, executable pin ------------------------------------ */
typedef struct Pov4wFileId { DWORD volume; uint64_t index; } Pov4wFileId;

static int pov4w_file_id(HANDLE h, Pov4wFileId* id) {
    BY_HANDLE_FILE_INFORMATION info;
    if (!GetFileInformationByHandle(h, &info)) return 0;
    id->volume = info.dwVolumeSerialNumber;
    id->index = ((uint64_t)info.nFileIndexHigh << 32) | info.nFileIndexLow;
    return 1;
}

static int pov4w_hash_handle(HANDLE h, uint8_t digest[32]) {
    LARGE_INTEGER size;
    if (!GetFileSizeEx(h, &size) || size.QuadPart < 0 || size.QuadPart > (int64_t)(1u << 31)) return 0;
    uint8_t* bytes = (uint8_t*)RT_OWNED_HOST_MALLOC(size.QuadPart ? (size_t)size.QuadPart : 1);
    if (!bytes) return 0;
    uint64_t done = 0;
    while (done < (uint64_t)size.QuadPart) {
        OVERLAPPED ov; memset(&ov, 0, sizeof(ov));
        ov.Offset = (DWORD)done; ov.OffsetHigh = (DWORD)(done >> 32);
        DWORD want = (DWORD)(((uint64_t)size.QuadPart - done) > (1u << 20) ? (1u << 20) : ((uint64_t)size.QuadPart - done));
        DWORD got = 0;
        if (!ReadFile(h, bytes + done, want, &got, &ov) || got == 0) { RT_OWNED_HOST_FREE(bytes); return 0; }
        done += got;
    }
    owned_sha256(bytes, (size_t)done, digest);
    RT_OWNED_HOST_FREE(bytes);
    return 1;
}

typedef struct Pov4wExePin {
    uint64_t id;
    HANDLE file;
    WCHAR* path;
    Pov4wFileId file_id;
    uint8_t digest[32];
    HANDLE dirs[POV4W_MAX_DEPTH]; /* every ancestor, held without FILE_SHARE_DELETE */
    int depth;
} Pov4wExePin;
static Pov4wExePin pov4w_exe_pins[POV4W_PINS];
static SRWLOCK pov4w_pin_lock = SRWLOCK_INIT;
static HANDLE pov4w_open_dir(const WCHAR* path);
static int pov4w_dir_digest(HANDLE dir, uint8_t digest[32]);
static int pov4w_final_path_matches(HANDLE dir, const WCHAR* wide);

static int pov4w_absolute_native(const char* p) {
    return p && ((p[0] >= 'a' && p[0] <= 'z') || (p[0] >= 'A' && p[0] <= 'Z')) &&
        p[1] == ':' && (p[2] == '/' || p[2] == '\\');
}

static void pov4w_exe_pin_release(Pov4wExePin* pin) {
    for (int i = 0; i < pin->depth; i++) CloseHandle(pin->dirs[i]);
    if (pin->file && pin->file != INVALID_HANDLE_VALUE) CloseHandle(pin->file);
    RT_OWNED_HOST_FREE(pin->path);
    memset(pin, 0, sizeof(*pin));
}

int64_t rt_process_pin_executable_owned(const char* canonical_path) {
    if (!pov4w_absolute_native(canonical_path)) { errno = EINVAL; return -1; }
    Pov4wExePin pin; memset(&pin, 0, sizeof(pin));
    WCHAR* wide = owned_win_widen(canonical_path);
    if (!wide) { errno = ENOMEM; return -1; }
    pin.path = wide;
    /* Hold every ancestor directory (no reparse points, no FILE_SHARE_DELETE)
     * so the path cannot be redirected while pinned: the suspended-image proof
     * re-resolves the image path and relies on this. */
    size_t wl = wcslen(wide);
    for (size_t i = 3; i < wl; i++) {
        if (wide[i] != L'/' && wide[i] != L'\\') continue;
        if (pin.depth >= POV4W_MAX_DEPTH) { pov4w_exe_pin_release(&pin); errno = ENAMETOOLONG; return -1; }
        WCHAR saved = wide[i]; wide[i] = L'\0';
        HANDLE h = pov4w_open_dir(wide);
        wide[i] = saved;
        uint8_t ignored[32];
        if (h == INVALID_HANDLE_VALUE || !pov4w_dir_digest(h, ignored)) {
            if (h != INVALID_HANDLE_VALUE) CloseHandle(h);
            pov4w_exe_pin_release(&pin); errno = ENOENT; return -1;
        }
        pin.dirs[pin.depth++] = h;
    }
    /* Share READ only: no writer/renamer/deleter may coexist with the pin. */
    HANDLE file = CreateFileW(wide, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING,
                              FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    if (file == INVALID_HANDLE_VALUE) { pov4w_exe_pin_release(&pin); errno = EACCES; return -1; }
    pin.file = file;
    if (!pov4w_final_path_matches(file, wide) || !pov4w_file_id(file, &pin.file_id) ||
        !pov4w_hash_handle(file, pin.digest)) {
        pov4w_exe_pin_release(&pin); errno = EACCES; return -1;
    }
    AcquireSRWLockExclusive(&pov4w_pin_lock);
    int slot = -1;
    for (int i = 0; i < POV4W_PINS; i++) if (!pov4w_exe_pins[i].id) { slot = i; break; }
    uint64_t id = 0;
    if (slot >= 0 && pov4w_mint(&id)) { pin.id = id; pov4w_exe_pins[slot] = pin; }
    ReleaseSRWLockExclusive(&pov4w_pin_lock);
    if (!pin.id || slot < 0) { pov4w_exe_pin_release(&pin); errno = EAGAIN; return -1; }
    return (int64_t)id;
}

int64_t rt_process_pin_executable_owned_value(const uint8_t* path, uint64_t path_len) {
    if (!path || path_len == 0 || path_len >= 32768 || memchr(path, '\0', (size_t)path_len)) return -1;
    char* copy = (char*)RT_OWNED_HOST_MALLOC((size_t)path_len + 1);
    if (!copy) return -1;
    memcpy(copy, path, (size_t)path_len); copy[path_len] = '\0';
    int64_t handle = rt_process_pin_executable_owned(copy);
    RT_OWNED_HOST_FREE(copy);
    return handle;
}

/* Copies the pin under the lock; the duplicated HANDLE is caller-owned. */
static int pov4w_exe_pin_copy(int64_t handle, Pov4wExePin* out, HANDLE* duplicate) {
    int found = 0;
    if (handle <= 0) return 0;
    AcquireSRWLockShared(&pov4w_pin_lock);
    for (int i = 0; i < POV4W_PINS; i++) if (pov4w_exe_pins[i].id == (uint64_t)handle) {
        *out = pov4w_exe_pins[i];
        /* The table's path may be freed by a concurrent close once the lock
         * drops: a spawning caller (duplicate != NULL) gets its own copy. */
        out->path = NULL;
        found = !duplicate || DuplicateHandle(GetCurrentProcess(), pov4w_exe_pins[i].file,
            GetCurrentProcess(), duplicate, 0, FALSE, DUPLICATE_SAME_ACCESS);
        if (found && duplicate && !(out->path = _wcsdup(pov4w_exe_pins[i].path))) {
            CloseHandle(*duplicate); *duplicate = NULL; found = 0;
        }
        break;
    }
    ReleaseSRWLockShared(&pov4w_pin_lock);
    return found;
}

int64_t rt_process_acquire_pinned_executable(int64_t handle) {
    Pov4wExePin pin; HANDLE dup = NULL;
    if (!pov4w_exe_pin_copy(handle, &pin, &dup)) return -1;
    free(pin.path);
    return (int64_t)(intptr_t)dup;
}

SplArray* rt_process_pinned_executable_sha256_value(int64_t handle) {
    Pov4wExePin pin;
    if (!pov4w_exe_pin_copy(handle, &pin, NULL)) return NULL;
    return pov4w_bytes(pin.digest, 32);
}

SplArray* rt_process_pinned_executable_producer_sha256_value(int64_t handle) {
    return rt_process_pinned_executable_sha256_value(handle);
}

bool rt_process_close_pinned_executable_owned(int64_t handle) {
    Pov4wExePin pin; memset(&pin, 0, sizeof(pin));
    if (handle <= 0) return false;
    AcquireSRWLockExclusive(&pov4w_pin_lock);
    for (int i = 0; i < POV4W_PINS; i++) if (pov4w_exe_pins[i].id == (uint64_t)handle) {
        pin = pov4w_exe_pins[i]; memset(&pov4w_exe_pins[i], 0, sizeof(pov4w_exe_pins[i])); break;
    }
    ReleaseSRWLockExclusive(&pov4w_pin_lock);
    if (!pin.id) return false;
    pov4w_exe_pin_release(&pin);
    return true;
}

int rt_process_close_pinned_executable_owned_value(int64_t handle) {
    return rt_process_close_pinned_executable_owned(handle) ? 1 : 0;
}

/* ---- cwd pin ------------------------------------------------------------ */
typedef struct Pov4wCwdPin {
    uint64_t id;
    HANDLE dirs[POV4W_MAX_DEPTH];
    int depth;
    char* canonical;
    WCHAR* wide;
    uint8_t digest[32];
} Pov4wCwdPin;
static Pov4wCwdPin pov4w_cwd_pins[POV4W_PINS];

static HANDLE pov4w_open_dir(const WCHAR* path) {
    /* Children may be created/renamed inside; the directory itself may not
     * be renamed or deleted while held (no FILE_SHARE_DELETE). */
    return CreateFileW(path, FILE_LIST_DIRECTORY | FILE_TRAVERSE | FILE_READ_ATTRIBUTES,
        FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, OPEN_EXISTING,
        FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT, NULL);
}

static int pov4w_dir_digest(HANDLE dir, uint8_t digest[32]) {
    Pov4wFileId id; BY_HANDLE_FILE_INFORMATION info;
    if (!pov4w_file_id(dir, &id) || !GetFileInformationByHandle(dir, &info) ||
        !(info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) ||
        (info.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT)) return 0;
    uint8_t bytes[8 + 24];
    static const uint8_t domain[8] = {'P','O','V','4','C','W','D',0};
    memcpy(bytes, domain, 8);
    pov4w_store_u64_le(bytes + 8, id.volume);
    pov4w_store_u64_le(bytes + 16, id.index);
    pov4w_store_u64_le(bytes + 24, FILE_ATTRIBUTE_DIRECTORY);
    owned_sha256(bytes, sizeof(bytes), digest);
    return 1;
}

/* GetFinalPathNameByHandleW form "\\?\C:\a\b" must equal the canonical
 * "c:/a/b" (drive and names compared case-insensitively). */
static int pov4w_final_path_matches(HANDLE dir, const WCHAR* wide) {
    WCHAR final_path[32768];
    DWORD n = GetFinalPathNameByHandleW(dir, final_path, 32768, FILE_NAME_NORMALIZED | VOLUME_NAME_DOS);
    if (n == 0 || n >= 32768) return 0;
    const WCHAR* f = final_path;
    if (wcsncmp(f, L"\\\\?\\", 4) == 0) f += 4;
    size_t len = wcslen(f), wl = wcslen(wide);
    if (len != wl) return 0;
    for (size_t i = 0; i < len; i++) {
        WCHAR a = f[i] == L'\\' ? L'/' : f[i], b = wide[i] == L'\\' ? L'/' : wide[i];
        if (towlower(a) != towlower(b)) return 0;
    }
    return 1;
}

static void pov4w_cwd_release(Pov4wCwdPin* pin) {
    for (int i = 0; i < pin->depth; i++) CloseHandle(pin->dirs[i]);
    RT_OWNED_HOST_FREE(pin->canonical); RT_OWNED_HOST_FREE(pin->wide);
    memset(pin, 0, sizeof(*pin));
}

int64_t rt_process_observation_v4_pin_cwd_value(const char* path_data, uint64_t path_len) {
    if (!path_data || path_len == 0 || path_len > POV4_MAX_TEXT_BYTES) { errno = EINVAL; return 0; }
    Pov4wCwdPin pin; memset(&pin, 0, sizeof(pin));
    pin.canonical = (char*)RT_OWNED_HOST_MALLOC((size_t)path_len + 1);
    if (!pin.canonical) { errno = ENOMEM; return 0; }
    memcpy(pin.canonical, path_data, (size_t)path_len); pin.canonical[path_len] = '\0';
    if (memchr(pin.canonical, '\0', (size_t)path_len) || pin.canonical[0] == '/' ||
        !pov4w_canonical_directory(pin.canonical) || !(pin.wide = owned_win_widen(pin.canonical))) {
        pov4w_cwd_release(&pin); errno = EINVAL; return 0;
    }
    /* Hold every component from the drive root down, so no ancestor can be
     * renamed or deleted (redirecting the path) while pinned. */
    size_t wl = wcslen(pin.wide);
    for (size_t i = 3; i <= wl; i++) {
        if (i < wl && pin.wide[i] != L'/') continue;
        if (pin.depth >= POV4W_MAX_DEPTH) { pov4w_cwd_release(&pin); errno = ENAMETOOLONG; return 0; }
        WCHAR saved = pin.wide[i]; pin.wide[i] = L'\0';
        HANDLE h = pov4w_open_dir(pin.wide);
        pin.wide[i] = saved;
        uint8_t ignored[32];
        if (h == INVALID_HANDLE_VALUE || !pov4w_dir_digest(h, ignored)) {
            if (h != INVALID_HANDLE_VALUE) CloseHandle(h);
            pov4w_cwd_release(&pin); errno = ENOENT; return 0;
        }
        pin.dirs[pin.depth++] = h;
    }
    HANDLE leaf = pin.dirs[pin.depth - 1];
    if (!pov4w_final_path_matches(leaf, pin.wide) || !pov4w_dir_digest(leaf, pin.digest)) {
        pov4w_cwd_release(&pin); errno = EINVAL; return 0;
    }
    AcquireSRWLockExclusive(&pov4w_pin_lock);
    int slot = -1;
    for (int i = 0; i < POV4W_PINS; i++) if (!pov4w_cwd_pins[i].id) { slot = i; break; }
    uint64_t id = 0;
    if (slot >= 0 && pov4w_mint(&id)) { pin.id = id; pov4w_cwd_pins[slot] = pin; }
    ReleaseSRWLockExclusive(&pov4w_pin_lock);
    if (!id || slot < 0) { pov4w_cwd_release(&pin); errno = EAGAIN; return 0; }
    return (int64_t)id;
}

/* Returns an owned copy of the wide cwd path when handle/path/digest match. */
static WCHAR* pov4w_acquire_cwd(uint64_t handle, const char* canonical, const uint8_t digest[32]) {
    WCHAR* copy = NULL;
    AcquireSRWLockShared(&pov4w_pin_lock);
    for (int i = 0; i < POV4W_PINS; i++) {
        Pov4wCwdPin* pin = &pov4w_cwd_pins[i];
        if (pin->id && pin->id == handle && strcmp(pin->canonical, canonical) == 0 &&
            memcmp(pin->digest, digest, 32) == 0) {
            uint8_t current[32];
            if (pov4w_dir_digest(pin->dirs[pin->depth - 1], current) &&
                memcmp(current, digest, 32) == 0) copy = _wcsdup(pin->wide);
            break;
        }
    }
    ReleaseSRWLockShared(&pov4w_pin_lock);
    if (!copy) errno = ESTALE;
    return copy;
}

SplArray* rt_process_observation_v4_cwd_digest_value(int64_t handle) {
    uint8_t digest[32]; int found = 0;
    AcquireSRWLockShared(&pov4w_pin_lock);
    for (int i = 0; i < POV4W_PINS; i++) if (handle > 0 && pov4w_cwd_pins[i].id == (uint64_t)handle) {
        memcpy(digest, pov4w_cwd_pins[i].digest, 32); found = 1; break;
    }
    ReleaseSRWLockShared(&pov4w_pin_lock);
    return SIMPLE_RT_NONNULL("rt_process_observation_v4_cwd_digest_value",
        pov4w_bytes(digest, found ? 32 : 0));
}

int rt_process_observation_v4_close_cwd_value(int64_t handle) {
    Pov4wCwdPin pin; memset(&pin, 0, sizeof(pin));
    if (handle <= 0) return 0;
    AcquireSRWLockExclusive(&pov4w_pin_lock);
    for (int i = 0; i < POV4W_PINS; i++) if (pov4w_cwd_pins[i].id == (uint64_t)handle) {
        pin = pov4w_cwd_pins[i]; memset(&pov4w_cwd_pins[i], 0, sizeof(pov4w_cwd_pins[i])); break;
    }
    ReleaseSRWLockExclusive(&pov4w_pin_lock);
    if (!pin.id) return 0;
    pov4w_cwd_release(&pin);
    return 1;
}

/* ---- slots -------------------------------------------------------------- */
typedef struct Pov4wSlot {
    int active, busy, frozen, cleanup_only, group;
    int64_t reservation_token;
    uint64_t request_high, request_low, ticket_high, ticket_low;
    int64_t words[POV4_WORDS];
    uint8_t request_digest[32], frozen_digest[32];
    uint8_t* stdout_bytes; uint8_t* stderr_bytes;
    uint64_t stdout_count, stderr_count, stdout_limit, stderr_limit, stdout_seen, stderr_seen;
    HANDLE process, job, out_pipe, err_pipe, exe_hold;
    HANDLE watched_pids[32];
    DWORD watched_raw_pids[32];
    int watched_count;
    int out_open, err_open, out_errno, err_errno, out_deadline, err_deadline;
    int reaped, tree_empty, term_attempted, term_sent, kill_attempted, kill_sent;
    int runtime_error;
    int64_t exec_deadline, kill_deadline, cleanup_deadline, term_grace, cleanup_budget;
    int64_t leader_waited_ns, tree_empty_ns;
    int64_t user_ns, system_ns, peak_rss;
    DWORD exit_code;
} Pov4wSlot;

static Pov4wSlot pov4w_slots[POV4_SLOTS];
static SRWLOCK pov4w_slots_lock = SRWLOCK_INIT;

static void pov4w_close_handle(HANDLE* h) {
    if (*h && *h != INVALID_HANDLE_VALUE) CloseHandle(*h);
    *h = NULL;
}

/* Frees a slot. Closing the job kills any survivor (KILL_ON_JOB_CLOSE). */
static void pov4w_slot_free(Pov4wSlot* s) {
    for (int i = 0; i < s->watched_count; i++) pov4w_close_handle(&s->watched_pids[i]);
    s->watched_count = 0;
    pov4w_close_handle(&s->out_pipe); pov4w_close_handle(&s->err_pipe);
    pov4w_close_handle(&s->process); pov4w_close_handle(&s->job);
    pov4w_close_handle(&s->exe_hold);
    RT_OWNED_HOST_FREE(s->stdout_bytes); RT_OWNED_HOST_FREE(s->stderr_bytes);
    AcquireSRWLockExclusive(&pov4w_slots_lock);
    memset(s, 0, sizeof(*s));
    ReleaseSRWLockExclusive(&pov4w_slots_lock);
}

static int64_t pov4w_filetime_ns(FILETIME t) {
    uint64_t v = ((uint64_t)t.dwHighDateTime << 32) | t.dwLowDateTime;
    return v > (uint64_t)INT64_MAX / 100 ? INT64_MAX : (int64_t)(v * 100);
}

/* Drains one pipe without blocking. Returns bytes newly retained. */
static uint64_t pov4w_drain(HANDLE* pipe, int* open, int* error, uint8_t* store,
                            uint64_t* count, uint64_t limit, uint64_t* seen, uint64_t budget) {
    uint64_t retained = 0;
    uint8_t chunk[16384];
    while (*open && retained < budget) {
        DWORD avail = 0;
        if (!PeekNamedPipe(*pipe, NULL, 0, NULL, &avail, NULL)) {
            DWORD e = GetLastError();
            if (e != ERROR_BROKEN_PIPE) *error = EIO;
            pov4w_close_handle(pipe); *open = 0; break;
        }
        if (avail == 0) break;
        DWORD got = 0;
        if (!ReadFile(*pipe, chunk, avail < sizeof(chunk) ? avail : (DWORD)sizeof(chunk), &got, NULL)) {
            DWORD e = GetLastError();
            if (e != ERROR_BROKEN_PIPE) *error = EIO;
            pov4w_close_handle(pipe); *open = 0; break;
        }
        *seen += got;
        uint64_t room = limit - *count, keep = got < room ? got : room;
        if (keep) { memcpy(store + *count, chunk, (size_t)keep); *count += keep; retained += keep; }
    }
    return retained;
}

static void pov4w_fail(Pov4wSlot* s, int phase, int reason, int error) {
    if (s->words[POV4_FAILURE_PHASE] != 0) return;
    s->words[POV4_FAILURE_PHASE] = phase; s->words[POV4_FAILURE_REASON] = reason;
    s->words[POV4_ERRNO] = error;
}

/* One non-blocking progression: deadlines, drain, reap, tree sample. */
static void pov4w_step(Pov4wSlot* s, int cancel, int64_t* now_out) {
    int64_t now = pov4w_now_ns();
    *now_out = now;
    if (now < 0) { s->runtime_error = EIO; return; }
    int tree_live = s->group ? !s->tree_empty : !s->reaped;
    if (cancel && s->exec_deadline == 0 && s->kill_deadline == 0) {
        s->kill_deadline = now + s->term_grace;
        s->cleanup_deadline = s->kill_deadline + s->cleanup_budget;
    }
    if (s->reaped && !cancel && !s->term_attempted && s->exec_deadline > 0 &&
        s->leader_waited_ns >= s->exec_deadline)
        pov4w_fail(s, POV4_FAIL_EXECUTION, POV4_REASON_EXEC_DEADLINE, ETIMEDOUT);
    int due_term = cancel || (s->exec_deadline > 0 && now >= s->exec_deadline);
    if (tree_live && due_term && !s->term_attempted) {
        /* Windows has no catchable TERM for a windowless child: TERM and KILL
         * both terminate the whole job. */
        s->term_attempted = 1;
        if (TerminateJobObject(s->job, 1)) s->term_sent = 1; else s->runtime_error = EIO;
        if (!cancel) pov4w_fail(s, POV4_FAIL_EXECUTION, POV4_REASON_EXEC_DEADLINE, ETIMEDOUT);
    }
    if (tree_live && s->kill_deadline > 0 && now >= s->kill_deadline && !s->kill_attempted) {
        s->kill_attempted = 1;
        if (TerminateJobObject(s->job, 1)) s->kill_sent = 1; else s->runtime_error = EIO;
    }
    if (!s->reaped && WaitForSingleObject(s->process, 0) == WAIT_OBJECT_0) {
        s->reaped = 1;
        s->leader_waited_ns = pov4w_now_ns();
        if (!GetExitCodeProcess(s->process, &s->exit_code)) s->runtime_error = EIO;
        FILETIME c, e, k, u;
        if (GetProcessTimes(s->process, &c, &e, &k, &u)) {
            s->user_ns = pov4w_filetime_ns(u); s->system_ns = pov4w_filetime_ns(k);
        }
        PROCESS_MEMORY_COUNTERS pmc; memset(&pmc, 0, sizeof(pmc));
        if (K32GetProcessMemoryInfo(s->process, &pmc, sizeof(pmc)))
            s->peak_rss = (int64_t)pmc.PeakWorkingSetSize;
        if (s->exec_deadline == 0 && s->kill_deadline == 0 && s->leader_waited_ns >= 0) {
            s->kill_deadline = s->leader_waited_ns;
            s->cleanup_deadline = s->kill_deadline + s->cleanup_budget;
        }
    }
    if (s->group && s->job && !s->tree_empty) {
        struct {
            DWORD NumberOfAssignedProcesses;
            DWORD NumberOfProcessIdsInList;
            ULONG_PTR ProcessIdList[32];
        } pids;
        int pids_ok = QueryInformationJobObject(s->job, JobObjectBasicProcessIdList,
                                                &pids, sizeof(pids), NULL);
        if (pids_ok) {
            DWORD n = pids.NumberOfProcessIdsInList;
            if (n > 32) n = 32;
            for (DWORD k = 0; k < n && s->watched_count < 32; k++) {
                DWORD pid = (DWORD)pids.ProcessIdList[k];
                int seen = 0;
                for (int j = 0; j < s->watched_count; j++) {
                    if (s->watched_raw_pids[j] == pid) { seen = 1; break; }
                }
                if (seen) continue;
                HANDLE ph = OpenProcess(SYNCHRONIZE | PROCESS_QUERY_LIMITED_INFORMATION, FALSE, pid);
                if (ph) {
                    BOOL in_job = FALSE;
                    if (!IsProcessInJob(ph, s->job, &in_job) || !in_job ||
                        WaitForSingleObject(ph, 0) == WAIT_OBJECT_0) {
                        CloseHandle(ph);
                    } else {
                        s->watched_raw_pids[s->watched_count] = pid;
                        s->watched_pids[s->watched_count++] = ph;
                    }
                }
            }
        }
        int kept = 0;
        for (int i = 0; i < s->watched_count; i++) {
            if (WaitForSingleObject(s->watched_pids[i], 0) == WAIT_OBJECT_0) {
                CloseHandle(s->watched_pids[i]);
            } else {
                s->watched_raw_pids[kept] = s->watched_raw_pids[i];
                s->watched_pids[kept++] = s->watched_pids[i];
            }
        }
        s->watched_count = kept;

        if (s->reaped) {
            JOBOBJECT_BASIC_ACCOUNTING_INFORMATION acct;
            if (QueryInformationJobObject(s->job, JobObjectBasicAccountingInformation,
                                          &acct, sizeof(acct), NULL) && acct.ActiveProcesses == 0 &&
                pids_ok && pids.NumberOfAssignedProcesses == 0 && s->watched_count == 0) {
                s->tree_empty = 1; s->tree_empty_ns = pov4w_now_ns();
            }
        }
    }
    now = pov4w_now_ns();
    if (now >= 0 && s->cleanup_deadline > 0 && now >= s->cleanup_deadline) {
        if (s->out_open) { pov4w_close_handle(&s->out_pipe); s->out_open = 0; s->out_deadline = 1; }
        if (s->err_open) { pov4w_close_handle(&s->err_pipe); s->err_open = 0; s->err_deadline = 1; }
    }
    *now_out = now;
}

static int pov4w_terminal(const Pov4wSlot* s) {
    return s->reaped && (!s->group || s->tree_empty) && !s->out_open && !s->err_open;
}

static void pov4w_snapshot(Pov4wSlot* s, int terminal) {
    int64_t* w = s->words;
    w[POV4_KILL_DEADLINE_NS] = s->kill_deadline ? s->kill_deadline : w[POV4_KILL_DEADLINE_NS];
    w[POV4_CLEANUP_DEADLINE_NS] = s->cleanup_deadline ? s->cleanup_deadline : w[POV4_CLEANUP_DEADLINE_NS];
    w[POV4_TERM_ATTEMPTED] = s->term_attempted; w[POV4_TERM_SENT] = s->term_sent;
    w[POV4_KILL_ATTEMPTED] = s->kill_attempted; w[POV4_KILL_SENT] = s->kill_sent;
    w[POV4_LEADER_REAPED] = s->reaped;
    w[POV4_LEADER_WAITED_NS] = s->reaped ? s->leader_waited_ns : -1;
    w[POV4_TREE_EMPTY] = 0; w[POV4_TREE_EMPTY_NS] = -1;
    if (s->group && !s->cleanup_only) {
        w[POV4_TREE_CONTROL_AVAILABLE] = 1;
        w[POV4_VALIDITY] |= POV4_VALID_TREE_CONTROL;
        if (s->tree_empty && s->tree_empty_ns >= 0) {
            w[POV4_TREE_EMPTY] = 1; w[POV4_TREE_EMPTY_NS] = s->tree_empty_ns;
        }
    }
    w[POV4_STDOUT_SEEN] = (int64_t)s->stdout_seen;
    w[POV4_STDOUT_RETAINED] = (int64_t)s->stdout_count;
    w[POV4_STDOUT_DELIVERED] = (int64_t)s->stdout_count;
    w[POV4_STDERR_SEEN] = (int64_t)s->stderr_seen;
    w[POV4_STDERR_RETAINED] = (int64_t)s->stderr_count;
    w[POV4_STDERR_DELIVERED] = (int64_t)s->stderr_count;
    w[POV4_STDOUT_ERRNO] = s->out_errno; w[POV4_STDERR_ERRNO] = s->err_errno;
    w[POV4_STDOUT_STATE] = s->out_errno ? POV4_STREAM_ERROR :
        (s->out_open ? POV4_STREAM_OPEN : (s->out_deadline ? POV4_STREAM_DEADLINE : POV4_STREAM_EOF));
    w[POV4_STDERR_STATE] = s->err_errno ? POV4_STREAM_ERROR :
        (s->err_open ? POV4_STREAM_OPEN : (s->err_deadline ? POV4_STREAM_DEADLINE : POV4_STREAM_EOF));
    if (s->reaped) {
        w[POV4_RAW_WAIT] = (int64_t)s->exit_code; w[POV4_EXIT_CODE] = (int64_t)s->exit_code;
        w[POV4_SIGNAL] = 0;
        w[POV4_USER_CPU_NS] = s->user_ns; w[POV4_SYSTEM_CPU_NS] = s->system_ns;
        w[POV4_TOTAL_CPU_NS] = s->user_ns <= INT64_MAX - s->system_ns ? s->user_ns + s->system_ns : INT64_MAX;
        w[POV4_CHILD_DIRECT_RSS_BYTES] = s->peak_rss;
        w[POV4_VALIDITY] |= POV4_VALID_DIRECT_RSS;
    }
    if (s->out_errno || s->err_errno)
        pov4w_fail(s, POV4_FAIL_STREAM, POV4_REASON_STREAM, s->out_errno ? s->out_errno : s->err_errno);
    else if (s->runtime_error)
        pov4w_fail(s, POV4_FAIL_WAIT, POV4_REASON_WAIT, s->runtime_error);
    int64_t now = pov4w_now_ns();
    if (terminal) {
        w[POV4_STATUS] = POV4_STATUS_TERMINAL; w[POV4_PHASE] = POV4_PHASE_TERMINAL;
    } else if (s->cleanup_deadline > 0 && now >= s->cleanup_deadline) {
        w[POV4_STATUS] = POV4_STATUS_CLEANUP_PENDING; w[POV4_PHASE] = POV4_PHASE_CLEANUP;
        pov4w_fail(s, POV4_FAIL_CLEANUP, POV4_REASON_CLEANUP_DEADLINE, ETIMEDOUT);
    } else if (s->kill_attempted) w[POV4_PHASE] = POV4_PHASE_KILL;
    else if (s->term_attempted) w[POV4_PHASE] = POV4_PHASE_TERM;
}

/* Bounded wait; returns the progress tuple (bytes newly retained). */
static SplArray* pov4w_drive(Pov4wSlot* s, int64_t wait_ns, int cancel, int* terminal_out) {
    if (wait_ns < 0) wait_ns = 0;
    if (wait_ns > POV4_MAX_WAIT_NS) wait_ns = POV4_MAX_WAIT_NS;
    uint64_t out_start = s->stdout_count, err_start = s->stderr_count;
    int64_t begin = pov4w_now_ns(), now = begin;
    int terminal = 0;
    for (;;) {
        pov4w_step(s, cancel, &now);
        uint64_t got = 0;
        got += pov4w_drain(&s->out_pipe, &s->out_open, &s->out_errno, s->stdout_bytes,
            &s->stdout_count, s->stdout_limit, &s->stdout_seen, POV4_MAX_POLL_BYTES);
        got += pov4w_drain(&s->err_pipe, &s->err_open, &s->err_errno, s->stderr_bytes,
            &s->stderr_count, s->stderr_limit, &s->stderr_seen, POV4_MAX_POLL_BYTES);
        pov4w_step(s, cancel, &now);
        terminal = pov4w_terminal(s);
        if (terminal || got || now < 0 || begin < 0 || now - begin >= wait_ns ||
            s->stdout_count - out_start >= POV4_MAX_POLL_BYTES ||
            s->stderr_count - err_start >= POV4_MAX_POLL_BYTES) break;
        int64_t left_ms = (wait_ns - (now - begin) + 999999) / 1000000;
        { DWORD ms = (DWORD)(left_ms < 1 ? 1 : (left_ms > 2 ? 2 : left_ms)); if (s->reaped) Sleep(ms); else (void)WaitForSingleObject(s->process, ms); }
    }
    pov4w_snapshot(s, terminal);
    s->words[POV4_STDOUT_PAYLOAD_LENGTH] = (int64_t)(s->stdout_count - out_start);
    s->words[POV4_STDERR_PAYLOAD_LENGTH] = (int64_t)(s->stderr_count - err_start);
    s->words[POV4_BINDING_LENGTH] = 0;
    if (terminal_out) *terminal_out = terminal;
    return pov4w_tuple4(s->stdout_bytes + out_start, s->stdout_count - out_start,
        s->stderr_bytes + err_start, s->stderr_count - err_start, NULL, 0, s->words);
}

static int pov4w_snapshot_digest(Pov4wSlot* s) {
    static const uint8_t domain[8] = {'P','O','V','4','F','R','Z',0};
    size_t fixed = sizeof(domain) + 32 + POV4_WORDS * 8;
    size_t length = fixed + (size_t)s->stdout_count + (size_t)s->stderr_count;
    uint8_t* bytes = (uint8_t*)RT_OWNED_HOST_MALLOC(length);
    if (!bytes) { errno = ENOMEM; return 0; }
    size_t off = 0;
    memcpy(bytes, domain, 8); off += 8;
    memcpy(bytes + off, s->request_digest, 32); off += 32;
    for (int i = 0; i < POV4_WORDS; i++) { pov4w_store_u64_le(bytes + off, (uint64_t)s->words[i]); off += 8; }
    if (s->stdout_count) { memcpy(bytes + off, s->stdout_bytes, (size_t)s->stdout_count); off += (size_t)s->stdout_count; }
    if (s->stderr_count) memcpy(bytes + off, s->stderr_bytes, (size_t)s->stderr_count);
    owned_sha256(bytes, length, s->frozen_digest);
    RT_OWNED_HOST_FREE(bytes);
    return 1;
}

static SplArray* pov4w_frozen_tuple(Pov4wSlot* s) {
    s->words[POV4_STDOUT_PAYLOAD_LENGTH] = (int64_t)s->stdout_count;
    s->words[POV4_STDERR_PAYLOAD_LENGTH] = (int64_t)s->stderr_count;
    return pov4w_tuple4(s->stdout_bytes, s->stdout_count, s->stderr_bytes, s->stderr_count,
        s->frozen_digest, 32, s->words);
}

static SplArray* pov4w_freeze_terminal(Pov4wSlot* s) {
    if (!pov4w_terminal(s) || s->words[POV4_STATUS] != POV4_STATUS_TERMINAL) { errno = EAGAIN; return NULL; }
    int64_t prior[POV4_WORDS]; memcpy(prior, s->words, sizeof(prior));
    s->words[POV4_PACKET_KIND] = POV4_KIND_FROZEN;
    s->words[POV4_PHASE] = POV4_PHASE_FROZEN;
    s->words[POV4_VALIDITY] |= POV4_VALID_FROZEN;
    s->words[POV4_STDOUT_PAYLOAD_LENGTH] = (int64_t)s->stdout_count;
    s->words[POV4_STDERR_PAYLOAD_LENGTH] = (int64_t)s->stderr_count;
    s->words[POV4_BINDING_LENGTH] = 32;
    if (!pov4w_snapshot_digest(s)) { memcpy(s->words, prior, sizeof(prior)); return NULL; }
    SplArray* t = pov4w_frozen_tuple(s);
    if (!t) { memcpy(s->words, prior, sizeof(prior)); return NULL; }
    s->frozen = 1;
    return t;
}

static SplArray* pov4w_ack_tuple(Pov4wSlot* s) {
    int64_t ack[POV4_WORDS]; memcpy(ack, s->words, sizeof(ack));
    ack[POV4_PACKET_KIND] = POV4_KIND_ACK; ack[POV4_PHASE] = POV4_PHASE_ACK;
    ack[POV4_STDOUT_PAYLOAD_LENGTH] = 0; ack[POV4_STDERR_PAYLOAD_LENGTH] = 0;
    ack[POV4_BINDING_LENGTH] = 32;
    return pov4w_tuple4(NULL, 0, NULL, 0, s->frozen_digest, 32, ack);
}

static int pov4w_digest_matches(Pov4wSlot* s, SplArray* digest_value) {
    uint8_t digest[32];
    return s->frozen && digest_value &&
        rt_array_bytes_copy_checked((int64_t)(uintptr_t)digest_value, digest, 32) == 32 &&
        memcmp(digest, s->frozen_digest, 32) == 0;
}

/* Kill the job, wait bounded for the leader, free the slot. */
static void pov4w_abandon(Pov4wSlot* s) {
    if (s->job) TerminateJobObject(s->job, 1);
    if (s->process) (void)WaitForSingleObject(s->process, 5000);
    pov4w_slot_free(s);
}

/* ---- start -------------------------------------------------------------- */
static WCHAR* pov4w_env_block(const Pov4wRequest* r) {
    size_t total = 2;
    WCHAR** parts = (WCHAR**)RT_OWNED_HOST_CALLOC((size_t)r->environment_count + 1, sizeof(WCHAR*));
    if (!parts) return NULL;
    for (int64_t i = 0; i < r->environment_count; i++) {
        parts[i] = owned_win_widen(r->environment[i]);
        if (!parts[i]) { total = 0; break; }
        total += wcslen(parts[i]) + 1;
    }
    WCHAR* block = total ? (WCHAR*)RT_OWNED_HOST_CALLOC(total, sizeof(WCHAR)) : NULL;
    if (block) {
        size_t at = 0;
        for (int64_t i = 0; i < r->environment_count; i++) {
            size_t n = wcslen(parts[i]);
            memcpy(block + at, parts[i], n * sizeof(WCHAR)); at += n + 1;
        }
    }
    for (int64_t i = 0; i < r->environment_count; i++) RT_OWNED_HOST_FREE(parts[i]);
    RT_OWNED_HOST_FREE(parts);
    return block;
}

/* Spawns suspended in a kill-on-close job and proves the image is the pinned
 * file before the first instruction. Returns 1 with a running child, 0 with
 * no child left behind. */
static int pov4w_spawn(Pov4wSlot* s, const Pov4wRequest* r, const Pov4wExePin* pin,
                       const WCHAR* cwd, int64_t* process_started, int64_t* exec_confirmed) {
    SECURITY_ATTRIBUTES sa = {sizeof(sa), NULL, TRUE};
    HANDLE out_r = NULL, out_w = NULL, err_r = NULL, err_w = NULL, in = INVALID_HANDLE_VALUE;
    HANDLE job = NULL; PROCESS_INFORMATION pi; memset(&pi, 0, sizeof(pi));
    WCHAR* cmdline = NULL; WCHAR* env = NULL; char* line = NULL;
    LPPROC_THREAD_ATTRIBUTE_LIST attrs = NULL;
    int ok = 0, error = EIO;
    if (!CreatePipe(&out_r, &out_w, &sa, 0) || !CreatePipe(&err_r, &err_w, &sa, 0) ||
        !SetHandleInformation(out_r, HANDLE_FLAG_INHERIT, 0) ||
        !SetHandleInformation(err_r, HANDLE_FLAG_INHERIT, 0)) goto done;
    in = CreateFileW(L"NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, &sa, OPEN_EXISTING, 0, NULL);
    if (in == INVALID_HANDLE_VALUE) goto done;
    job = CreateJobObjectW(NULL, NULL);
    JOBOBJECT_EXTENDED_LIMIT_INFORMATION limits; memset(&limits, 0, sizeof(limits));
    limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
    if (!job || !SetInformationJobObject(job, JobObjectExtendedLimitInformation, &limits, sizeof(limits))) goto done;
    line = owned_win_build_cmdline((const char* const*)r->argv);
    cmdline = line ? owned_win_widen(line) : NULL;
    env = pov4w_env_block(r);
    if (!cmdline || !env) { error = ENOMEM; goto done; }
    SIZE_T attr_size = 0;
    InitializeProcThreadAttributeList(NULL, 1, 0, &attr_size);
    attrs = (LPPROC_THREAD_ATTRIBUTE_LIST)RT_OWNED_HOST_MALLOC(attr_size);
    HANDLE inherit[3] = {in, out_w, err_w};
    if (!attrs || !InitializeProcThreadAttributeList(attrs, 1, 0, &attr_size)) goto done;
    if (!UpdateProcThreadAttribute(attrs, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST, inherit, sizeof(inherit), NULL, NULL)) {
        DeleteProcThreadAttributeList(attrs); goto done;
    }
    STARTUPINFOEXW si; memset(&si, 0, sizeof(si));
    si.StartupInfo.cb = sizeof(si);
    si.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    si.StartupInfo.hStdInput = in; si.StartupInfo.hStdOutput = out_w; si.StartupInfo.hStdError = err_w;
    si.lpAttributeList = attrs;
    rt_win_suppress_crash_modal();
    BOOL created = CreateProcessW(pin->path, cmdline, NULL, NULL, TRUE,
        CREATE_SUSPENDED | CREATE_NO_WINDOW | CREATE_UNICODE_ENVIRONMENT | EXTENDED_STARTUPINFO_PRESENT,
        env, cwd, &si.StartupInfo, &pi);
    DeleteProcThreadAttributeList(attrs);
    if (!created) { error = GetLastError() == ERROR_FILE_NOT_FOUND ? ENOENT : EACCES; goto done; }
    *process_started = pov4w_now_ns();
    if (!AssignProcessToJobObject(job, pi.hProcess)) { TerminateProcess(pi.hProcess, 1); goto reap; }
    /* Exec proof: the suspended image must be the pinned file. */
    WCHAR image[32768]; DWORD image_len = 32768;
    HANDLE image_file = INVALID_HANDLE_VALUE; Pov4wFileId image_id;
    int proven = QueryFullProcessImageNameW(pi.hProcess, 0, image, &image_len) &&
        (image_file = CreateFileW(image, FILE_READ_ATTRIBUTES,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, 0, NULL))
            != INVALID_HANDLE_VALUE &&
        pov4w_file_id(image_file, &image_id) &&
        image_id.volume == pin->file_id.volume && image_id.index == pin->file_id.index;
    if (image_file != INVALID_HANDLE_VALUE) CloseHandle(image_file);
    if (!proven) { TerminateJobObject(job, 1); error = ESTALE; goto reap; }
    *exec_confirmed = pov4w_now_ns();
    if (ResumeThread(pi.hThread) == (DWORD)-1) { TerminateJobObject(job, 1); goto reap; }
    s->process = pi.hProcess; pi.hProcess = NULL;
    s->job = job; job = NULL;
    s->out_pipe = out_r; out_r = NULL; s->err_pipe = err_r; err_r = NULL;
    s->out_open = s->err_open = 1;
    ok = 1;
    goto done;
reap:
    (void)WaitForSingleObject(pi.hProcess, 5000);
done:
    if (pi.hThread) CloseHandle(pi.hThread);
    if (pi.hProcess) CloseHandle(pi.hProcess);
    if (job) CloseHandle(job);
    if (out_r) CloseHandle(out_r);
    if (err_r) CloseHandle(err_r);
    if (out_w) CloseHandle(out_w);
    if (err_w) CloseHandle(err_w);
    if (in != INVALID_HANDLE_VALUE) CloseHandle(in);
    RT_OWNED_HOST_FREE(attrs); RT_OWNED_HOST_FREE(line); RT_OWNED_HOST_FREE(cmdline);
    RT_OWNED_HOST_FREE(env);
    if (!ok) errno = error;
    return ok;
}

typedef struct Pov4wReservation {
    int64_t token;
    int busy, state; /* 1 reserved, 2 attempting, 3 no child, 4 owned, 5 acked */
    uint32_t owner_index;
    int submission_admission_error;
    uint8_t request_digest[32];
} Pov4wReservation;
static Pov4wReservation pov4w_reservations[POV4_SLOTS];
static uint64_t pov4w_reservation_sequence;
static SRWLOCK pov4w_reservations_lock = SRWLOCK_INIT;

static SplArray* pov4w_start_pinned_impl(int64_t executable_handle, int64_t cwd_handle,
                                         SplArray* binding, Pov4wReservation* reservation) {
    int64_t started = pov4w_now_ns(); Pov4wRequest request;
    if (started < 0) return pov4w_rejected(EIO, POV4_FAIL_ADMISSION, POV4_REASON_CLOCK, -1, 0, NULL);
    if (!pov4w_request_from_value(binding, &request))
        return pov4w_rejected(errno ? errno : EPROTO, POV4_FAIL_ADMISSION,
            POV4_REASON_INVALID_SCHEMA, started, 0, NULL);
#define POV4W_REJECT(err, phase, reason) do { \
        SplArray* rejected_ = pov4w_rejected((err), (phase), (reason), started, 1, &request); \
        pov4w_request_free(&request); return rejected_; } while (0)
    if (reservation && memcmp(reservation->request_digest, request.request_digest, 32) != 0) {
        pov4w_request_free(&request);
        return pov4w_rejected(ESTALE, POV4_FAIL_ADMISSION, POV4_REASON_BINDING, started, 0, NULL);
    }
    /* No memory cap on this provider: monitor policy only. */
    if ((request.descendant_policy != POV4_DESCENDANT_LEADER &&
         request.descendant_policy != POV4_DESCENDANT_PROCESS_GROUP) ||
        request.enforcement_kind != POV4_ENFORCEMENT_NONE || request.memory_limit != 0)
        POV4W_REJECT(ENOTSUP, POV4_FAIL_ADMISSION,
            (request.enforcement_kind != POV4_ENFORCEMENT_NONE || request.memory_limit != 0)
                ? POV4_REASON_MEMORY : POV4_REASON_PROVIDER);
    Pov4wExePin pin;
    if (executable_handle <= 0 || cwd_handle <= 0 ||
        request.executable_pin_claim != (uint64_t)executable_handle ||
        request.cwd_pin_claim != (uint64_t)cwd_handle ||
        !pov4w_exe_pin_copy(executable_handle, &pin, NULL) ||
        memcmp(pin.digest, request.executable_digest, 32) != 0)
        POV4W_REJECT(ESTALE, POV4_FAIL_ADMISSION, POV4_REASON_BINDING);
    HANDLE exe_hold = NULL;
    if (!pov4w_exe_pin_copy(executable_handle, &pin, &exe_hold))
        POV4W_REJECT(ESTALE, POV4_FAIL_ADMISSION, POV4_REASON_BINDING);
    WCHAR* cwd = pov4w_acquire_cwd((uint64_t)cwd_handle, request.canonical_pinned_directory, request.cwd_digest);
    if (!cwd) { CloseHandle(exe_hold); free(pin.path); POV4W_REJECT(ESTALE, POV4_FAIL_ADMISSION, POV4_REASON_BINDING); }
    int64_t nominal = pov4w_nominal_ns();
    int64_t effective = nominal > POV4_EFFECTIVE_CLOCK_NS ? nominal : POV4_EFFECTIVE_CLOCK_NS;
    if (nominal <= 0 || effective > request.max_clock_resolution_ns ||
        started > INT64_MAX - 70000000000LL - request.wall_budget_ns) {
        int saved = nominal <= 0 ? EIO : (effective > request.max_clock_resolution_ns ? ERANGE : EOVERFLOW);
        CloseHandle(exe_hold); free(cwd); free(pin.path);
        POV4W_REJECT(saved, POV4_FAIL_ADMISSION, nominal <= 0 ? POV4_REASON_CLOCK : POV4_REASON_INVALID_REQUEST);
    }
    int64_t execution_deadline = request.wall_budget_ns == 0 ? 0 : started + request.wall_budget_ns;
    int64_t kill_deadline = execution_deadline == 0 ? 0 : execution_deadline + request.term_grace_ns;
    int64_t cleanup_deadline = execution_deadline == 0 ? 0 : kill_deadline + request.cleanup_budget_ns;
    int64_t prepared = pov4w_now_ns();
    if (prepared < started || prepared >= (execution_deadline > 0 ? execution_deadline : started + 30000000000LL)) {
        CloseHandle(exe_hold); free(cwd); free(pin.path);
        POV4W_REJECT(ETIMEDOUT, POV4_FAIL_EXECUTION, POV4_REASON_EXEC_DEADLINE);
    }
    AcquireSRWLockExclusive(&pov4w_slots_lock);
    int index = -1;
    for (int i = 0; i < POV4_SLOTS; i++) if (!pov4w_slots[i].active) { index = i; break; }
    if (index >= 0) {
        memset(&pov4w_slots[index], 0, sizeof(pov4w_slots[index]));
        pov4w_slots[index].active = 1; pov4w_slots[index].busy = 1;
        if (reservation) pov4w_slots[index].reservation_token = reservation->token;
    }
    ReleaseSRWLockExclusive(&pov4w_slots_lock);
    if (index < 0) { CloseHandle(exe_hold); free(cwd); free(pin.path); POV4W_REJECT(EAGAIN, POV4_FAIL_ADMISSION, POV4_REASON_PROVIDER); }
    Pov4wSlot* s = &pov4w_slots[index];
    if (reservation) reservation->owner_index = (uint32_t)index;
    s->exe_hold = exe_hold;
    s->group = request.descendant_policy == POV4_DESCENDANT_PROCESS_GROUP;
    s->stdout_limit = request.stdout_limit; s->stderr_limit = request.stderr_limit;
    s->stdout_bytes = (uint8_t*)RT_OWNED_HOST_MALLOC(request.stdout_limit ? (size_t)request.stdout_limit : 1);
    s->stderr_bytes = (uint8_t*)RT_OWNED_HOST_MALLOC(request.stderr_limit ? (size_t)request.stderr_limit : 1);
    s->exec_deadline = execution_deadline; s->kill_deadline = kill_deadline;
    s->cleanup_deadline = cleanup_deadline; s->term_grace = request.term_grace_ns;
    s->cleanup_budget = request.cleanup_budget_ns;
    uint64_t rh = 0, rl = 0, th = 0, tl = 0;
    int64_t process_started = -1, exec_confirmed = -1;
    int error = ENOMEM;
    if (!s->stdout_bytes || !s->stderr_bytes ||
        !(error = EAGAIN, pov4w_mint(&rh) && pov4w_mint(&rl) && pov4w_mint(&th) && pov4w_mint(&tl)) ||
        (error = 0, !pov4w_spawn(s, &request, &pin, cwd, &process_started, &exec_confirmed))) {
        if (!error) error = errno ? errno : EIO;
        free(cwd); free(pin.path);
        if (reservation) reservation->owner_index = UINT32_MAX;
        pov4w_slot_free(s);
        POV4W_REJECT(error, POV4_FAIL_ADMISSION, POV4_REASON_PROVIDER);
    }
    free(cwd); free(pin.path);
    if (reservation) reservation->state = 4;
    memcpy(s->request_digest, request.request_digest, 32);
    int64_t* w = s->words;
    pov4w_words_base(w, POV4_KIND_POLL, POV4_STATUS_RUNNING, started, prepared);
    w[POV4_REQUEST_ID_HIGH] = (int64_t)rh; w[POV4_REQUEST_ID_LOW] = (int64_t)rl;
    w[POV4_TICKET_HIGH] = (int64_t)th; w[POV4_TICKET_LOW] = (int64_t)tl;
    w[POV4_VALIDITY] = POV4_VALID_REQUEST | POV4_VALID_EXEC;
    w[POV4_EXEC_STATE] = POV4_EXEC_CONFIRMED;
    w[POV4_PID] = (int64_t)GetProcessId(s->process);
    w[POV4_PROCESS_STARTED_NS] = process_started; w[POV4_EXEC_CONFIRMED_NS] = exec_confirmed;
    w[POV4_EXECUTION_DEADLINE_NS] = execution_deadline; w[POV4_KILL_DEADLINE_NS] = kill_deadline;
    w[POV4_CLEANUP_DEADLINE_NS] = cleanup_deadline;
    pov4w_set_clock(w, nominal);
    w[POV4_ENFORCEMENT_KIND] = request.enforcement_kind;
    w[POV4_MEMORY_LIMIT_BYTES] = (int64_t)request.memory_limit;
    w[POV4_STDOUT_STATE] = POV4_STREAM_OPEN; w[POV4_STDERR_STATE] = POV4_STREAM_OPEN;
    if (s->group) { w[POV4_TREE_CONTROL_AVAILABLE] = 1; w[POV4_VALIDITY] |= POV4_VALID_TREE_CONTROL; }
    SplArray* result = pov4w_tuple4(NULL, 0, NULL, 0, NULL, 0, w);
    AcquireSRWLockExclusive(&pov4w_slots_lock);
    s->request_high = rh; s->request_low = rl; s->ticket_high = th; s->ticket_low = tl;
    s->busy = 0;
    ReleaseSRWLockExclusive(&pov4w_slots_lock);
    pov4w_request_free(&request);
    if (!result && !reservation) pov4w_abandon(s);
#undef POV4W_REJECT
    return result;
}

/* ---- ticket API --------------------------------------------------------- */
static Pov4wSlot* pov4w_acquire_ticket(SplArray* ticket) {
    if (!ticket || rt_array_len(ticket) != POV4_TICKET_WORDS ||
        rt_value_as_int(rt_array_get(ticket, 0)) != POV4_VERSION_VALUE) { errno = EPROTO; return NULL; }
    int64_t rh = rt_value_as_int(rt_array_get(ticket, 1)), rl = rt_value_as_int(rt_array_get(ticket, 2));
    int64_t th = rt_value_as_int(rt_array_get(ticket, 3)), tl = rt_value_as_int(rt_array_get(ticket, 4));
    if (rh <= 0 || rl <= 0 || th <= 0 || tl <= 0) { errno = EPROTO; return NULL; }
    Pov4wSlot* found = NULL; errno = ESTALE;
    AcquireSRWLockExclusive(&pov4w_slots_lock);
    for (int i = 0; i < POV4_SLOTS; i++) {
        Pov4wSlot* s = &pov4w_slots[i];
        if (s->active && !s->reservation_token && s->request_high == (uint64_t)rh &&
            s->request_low == (uint64_t)rl && s->ticket_high == (uint64_t)th && s->ticket_low == (uint64_t)tl) {
            if (!s->busy) { s->busy = 1; found = s; } else errno = EBUSY;
            break;
        }
    }
    ReleaseSRWLockExclusive(&pov4w_slots_lock);
    return found;
}
static void pov4w_release_busy(Pov4wSlot* s) {
    AcquireSRWLockExclusive(&pov4w_slots_lock);
    if (s->active) s->busy = 0;
    ReleaseSRWLockExclusive(&pov4w_slots_lock);
}

SplArray* rt_process_observation_v4_capabilities_value(void) {
    const int64_t values[8] = {POV4_VERSION_VALUE, 8, 1, POV4_WIN32_CAPABILITIES,
        POV4_SLOTS, RT_OWNED_ABI_MAX_OUTPUT_BYTES, POV4_MAX_WAIT_NS, 0};
    return SIMPLE_RT_NONNULL("rt_process_observation_v4_capabilities_value", pov4w_values(values, 8));
}

SplArray* rt_process_observation_v4_start_value(SplArray* binding) {
    int64_t started = pov4w_now_ns(); Pov4wRequest request;
    int valid = pov4w_request_from_value(binding, &request);
    SplArray* result = pov4w_rejected(ENOTSUP, POV4_FAIL_ADMISSION, POV4_REASON_PROVIDER,
        started, valid, valid ? &request : NULL);
    if (valid) pov4w_request_free(&request);
    return SIMPLE_RT_NONNULL("rt_process_observation_v4_start_value", result);
}

SplArray* rt_process_observation_v4_start_pinned_value(int64_t executable_handle,
        int64_t cwd_handle, SplArray* binding) {
    return pov4w_start_pinned_impl(executable_handle, cwd_handle, binding, NULL);
}

static SplArray* pov4w_ticket_progress(SplArray* ticket, int64_t wait_ns, int cancel, int fail_phase) {
    Pov4wSlot* s = pov4w_acquire_ticket(ticket);
    if (!s) return pov4w_rejected(errno ? errno : ESTALE, fail_phase, POV4_REASON_BINDING, 0, 0, NULL);
    int terminal = 0;
    SplArray* result = s->frozen ? pov4w_frozen_tuple(s) : pov4w_drive(s, wait_ns, cancel, &terminal);
    pov4w_release_busy(s);
    return result;
}

SplArray* rt_process_observation_v4_poll_value(SplArray* ticket, int64_t wait_ns) {
    return pov4w_ticket_progress(ticket, wait_ns, 0, POV4_FAIL_WAIT);
}
SplArray* rt_process_observation_v4_cancel_value(SplArray* ticket, int64_t wait_ns) {
    return pov4w_ticket_progress(ticket, wait_ns, 1, POV4_FAIL_WAIT);
}

SplArray* rt_process_observation_v4_collect_value(SplArray* ticket, int64_t wait_ns) {
    Pov4wSlot* s = pov4w_acquire_ticket(ticket);
    if (!s) return pov4w_rejected(errno ? errno : ESTALE, POV4_FAIL_COLLECTION, POV4_REASON_BINDING, 0, 0, NULL);
    SplArray* result = NULL;
    if (s->frozen) result = pov4w_frozen_tuple(s);
    else {
        int terminal = 0;
        SplArray* progress = pov4w_drive(s, wait_ns, 0, &terminal);
        pov4w_tuple4_free(progress); /* retained bytes ride in the frozen packet */
        if (!terminal) {
            s->words[POV4_STDOUT_PAYLOAD_LENGTH] = 0; s->words[POV4_STDERR_PAYLOAD_LENGTH] = 0;
            result = pov4w_tuple4(NULL, 0, NULL, 0, NULL, 0, s->words);
        } else result = pov4w_freeze_terminal(s);
    }
    pov4w_release_busy(s);
    return result;
}

SplArray* rt_process_observation_v4_ack_collect_value(SplArray* ticket, SplArray* digest_value) {
    Pov4wSlot* s = pov4w_acquire_ticket(ticket);
    if (!s) return SIMPLE_RT_NONNULL("rt_process_observation_v4_ack_collect_value",
        pov4w_rejected(errno ? errno : ESTALE, POV4_FAIL_ACK, POV4_REASON_BINDING, 0, 0, NULL));
    if (!pov4w_digest_matches(s, digest_value)) {
        pov4w_release_busy(s);
        return SIMPLE_RT_NONNULL("rt_process_observation_v4_ack_collect_value",
            pov4w_rejected(ESTALE, POV4_FAIL_ACK, POV4_REASON_BINDING, 0, 0, NULL));
    }
    SplArray* result = pov4w_ack_tuple(s);
    pov4w_slot_free(s);
    return SIMPLE_RT_NONNULL("rt_process_observation_v4_ack_collect_value", result);
}

/* ---- reservation API ---------------------------------------------------- */
static Pov4wReservation* pov4w_reservation_acquire(int64_t token) {
    if (token <= 0) { errno = ESTALE; return NULL; }
    Pov4wReservation* found = NULL; errno = ESTALE;
    AcquireSRWLockExclusive(&pov4w_reservations_lock);
    for (int i = 0; i < POV4_SLOTS; i++) {
        Pov4wReservation* r = &pov4w_reservations[i];
        if (r->token != token) continue;
        if (r->busy) errno = EBUSY; else { r->busy = 1; found = r; }
        break;
    }
    ReleaseSRWLockExclusive(&pov4w_reservations_lock);
    return found;
}
static void pov4w_reservation_release(Pov4wReservation* r) {
    AcquireSRWLockExclusive(&pov4w_reservations_lock);
    r->busy = 0;
    ReleaseSRWLockExclusive(&pov4w_reservations_lock);
}
static void pov4w_reservation_clear(Pov4wReservation* r) {
    AcquireSRWLockExclusive(&pov4w_reservations_lock);
    memset(r, 0, sizeof(*r));
    ReleaseSRWLockExclusive(&pov4w_reservations_lock);
}
static Pov4wSlot* pov4w_reservation_owner(Pov4wReservation* r) {
    if (r->owner_index >= POV4_SLOTS) return NULL;
    Pov4wSlot* s = &pov4w_slots[r->owner_index];
    return s->active && s->reservation_token == r->token ? s : NULL;
}

int64_t rt_process_observation_v4_reserve_value(void) {
    int64_t result = -EAGAIN;
    AcquireSRWLockExclusive(&pov4w_reservations_lock);
    for (int i = 0; i < POV4_SLOTS; i++) {
        Pov4wReservation* r = &pov4w_reservations[i];
        if (r->token) continue;
        if (pov4w_reservation_sequence >= INT64_MAX) { result = -EOVERFLOW; break; }
        memset(r, 0, sizeof(*r));
        r->token = (int64_t)++pov4w_reservation_sequence;
        r->state = 1; r->owner_index = UINT32_MAX;
        result = r->token;
        break;
    }
    ReleaseSRWLockExclusive(&pov4w_reservations_lock);
    return result;
}

int64_t rt_process_observation_v4_reserved_state_value(int64_t token) {
    Pov4wReservation* r = pov4w_reservation_acquire(token);
    if (!r) return -errno;
    int64_t state = r->state;
    pov4w_reservation_release(r);
    return state;
}

static int64_t pov4w_reserved_start(int64_t token, int64_t executable, int64_t cwd,
                                    SplArray* binding, int deadline_required, int64_t expires_at_unix_ms) {
    Pov4wReservation* r = pov4w_reservation_acquire(token);
    if (!r) return -errno;
    if (r->state != 1) { pov4w_reservation_release(r); return -EALREADY; }
    r->state = 2; /* irrevocable attempt */
    int admission = deadline_required && expires_at_unix_ms <= 0 ? EINVAL :
        pov5_submission_admission_check(deadline_required ? expires_at_unix_ms : 0);
    if (admission) {
        r->submission_admission_error = admission; r->state = 3;
        pov4w_reservation_release(r); return -admission;
    }
    Pov4wRequest request;
    if (!pov4w_request_from_value(binding, &request)) {
        r->state = 3; pov4w_reservation_release(r); return 0;
    }
    memcpy(r->request_digest, request.request_digest, 32);
    pov4w_request_free(&request);
    SplArray* initial = pov4w_start_pinned_impl(executable, cwd, binding, r);
    pov4w_tuple4_free(initial); /* not authority; observe by reservation */
    int64_t result = r->state == 4 ? 1 : 0;
    if (r->state != 4) { r->state = 3; r->owner_index = UINT32_MAX; }
    pov4w_reservation_release(r);
    return result;
}

int64_t rt_process_observation_v4_reserved_start_pinned_value(
    int64_t token, int64_t executable, int64_t cwd, SplArray* binding) {
    return pov4w_reserved_start(token, executable, cwd, binding, 0, 0);
}

int64_t rt_process_observation_v5_reserved_start_admitted_value(
    int64_t token, int64_t executable, int64_t cwd, SplArray* binding, int64_t expires_at_unix_ms) {
    return pov4w_reserved_start(token, executable, cwd, binding, 1, expires_at_unix_ms);
}

SplArray* rt_process_observation_v4_reserved_observe_value(int64_t token, int64_t wait_ns, int64_t retire) {
    Pov4wReservation* r = pov4w_reservation_acquire(token);
    if (!r) return NULL;
    Pov4wSlot* s = pov4w_reservation_owner(r);
    SplArray* result = NULL;
    if ((r->state == 4 || r->state == 5) && s) {
        if (s->frozen) result = pov4w_frozen_tuple(s);
        else {
            int terminal = 0;
            SplArray* progress = pov4w_drive(s, wait_ns, retire != 0, &terminal);
            if (terminal) {
                pov4w_tuple4_free(progress);
                result = pov4w_freeze_terminal(s);
            } else result = progress;
        }
    }
    pov4w_reservation_release(r);
    return result;
}

SplArray* rt_process_observation_v4_reserved_ack_value(int64_t token, SplArray* digest_value) {
    Pov4wReservation* r = pov4w_reservation_acquire(token);
    if (!r) return NULL;
    Pov4wSlot* s = pov4w_reservation_owner(r);
    SplArray* result = NULL;
    if ((r->state == 4 || r->state == 5) && s && pov4w_digest_matches(s, digest_value)) {
        result = pov4w_ack_tuple(s);
        r->state = 5; /* idempotent even if allocation or decoding fails */
    }
    pov4w_reservation_release(r);
    return result;
}

int64_t rt_process_observation_v4_reserved_confirm_release_value(int64_t token) {
    Pov4wReservation* r = pov4w_reservation_acquire(token);
    if (!r) return -errno;
    if (r->state != 1 && r->state != 3 && r->state != 5) { pov4w_reservation_release(r); return -EBUSY; }
    if (r->state == 5) {
        Pov4wSlot* s = pov4w_reservation_owner(r);
        if (!s || !s->frozen) { pov4w_reservation_release(r); return -EPROTO; }
        pov4w_slot_free(s);
    }
    pov4w_reservation_clear(r);
    return 1;
}

int64_t rt_process_observation_v4_reserved_matches_value(int64_t token,
    int64_t rh, int64_t rl, int64_t th, int64_t tl) {
    Pov4wReservation* r = pov4w_reservation_acquire(token);
    if (!r) return -errno;
    Pov4wSlot* s = pov4w_reservation_owner(r);
    int64_t matches = s && rh > 0 && rl > 0 && th > 0 && tl > 0 &&
        s->request_high == (uint64_t)rh && s->request_low == (uint64_t)rl &&
        s->ticket_high == (uint64_t)th && s->ticket_low == (uint64_t)tl;
    pov4w_reservation_release(r);
    return matches;
}

int64_t rt_process_observation_v4_reserved_abandon_value(int64_t token) {
    Pov4wReservation* r = pov4w_reservation_acquire(token);
    if (!r) return -errno;
    if (r->state == 4 || r->state == 5) {
        Pov4wSlot* s = pov4w_reservation_owner(r);
        if (s) pov4w_abandon(s);
    }
    pov4w_reservation_clear(r);
    return 1;
}
