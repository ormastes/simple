/* SIMPLE_MEM_HARDEN=1 and SIMPLE_MEM_GUARD_RATE with threads: eight threads
 * allocate, hand their blocks to each other and free what they get, while one
 * more scans the quarantine. No block may be reported, lost or changed.
 *
 * Also the frees that the modes must accept: the header of a text, which does
 * not come from rt_alloc, freed and resized, and a counted raw block.
 *
 * Each case runs in a child process, because the modes are read once.
 */
#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: rt_mem_harden_threads_selfcheck needs pthreads"); return 77; }
#else
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

extern uint8_t* rt_alloc(int64_t size);
extern void* rt_realloc(void* ptr, int64_t size);
extern void rt_free(uint8_t* ptr);
extern int64_t rt_mem_harden_check_native(void);
extern int64_t rt_mem_guard_stats(void);
extern int64_t rt_string_new(const uint8_t* bytes, uint64_t length);
extern int8_t rt_transient_array_scope_begin(void);
extern int8_t rt_transient_array_scope_end(void);
extern uint8_t* rt_alloc_ptrmap(int64_t size, int64_t ptrmap);
extern int64_t rt_array_new(int64_t capacity);
extern int8_t rt_array_push(int64_t array, int64_t value);
extern int8_t rt_rc_share(int64_t value);
extern int8_t rt_rc_release(int64_t value);

#define THREADS 8
#define MAILBOXES 256
#define FAILED 1

static uint8_t* mailbox[MAILBOXES];
static int rounds;
static int bad;
static int stop;

/* The first word is the size, the rest a pattern made from it. */
static uint8_t* make(uint32_t n) {
    const uint64_t size = 16 + n % 25 * 8;
    uint8_t* block = rt_alloc((int64_t)size);
    memset(block, (int)(size & 0x7f), size);
    memcpy(block, &size, sizeof size);
    return block;
}

static void take(uint8_t* block) {
    uint64_t size = 0;
    memcpy(&size, block, sizeof size);
    int ok = size >= 16 && size <= 208;
    for (uint64_t i = sizeof size; ok && i < size; i++) ok = block[i] == (size & 0x7f);
    if (!ok) __atomic_fetch_add(&bad, 1, __ATOMIC_RELAXED);
    rt_free(block);
}

static void* worker(void* arg) {
    uint32_t n = (uint32_t)(uintptr_t)arg * 2654435761u + 1;
    for (int i = 0; i < rounds; i++) {
        n = n * 1664525u + 1013904223u;
        uint8_t* block = make(n >> 8);
        if ((n >> 5 & 7) == 0) block = (uint8_t*)rt_realloc(block, 208);
        uint8_t* other = __atomic_exchange_n(&mailbox[n >> 24], block, __ATOMIC_ACQ_REL);
        if (other) take(other);
    }
    return NULL;
}

static void* scanner(void* arg) {
    (void)arg;
    while (!__atomic_load_n(&stop, __ATOMIC_ACQUIRE)) {
        if (rt_mem_harden_check_native() != 0) __atomic_fetch_add(&bad, 1, __ATOMIC_RELAXED);
        usleep(50);
    }
    return NULL;
}

static int child_threads(int guarded) {
    pthread_t threads[THREADS], scan;
    rounds = guarded ? 4000 : 40000;
    if (pthread_create(&scan, NULL, scanner, NULL) != 0) return FAILED;
    for (uintptr_t t = 0; t < THREADS; t++) {
        if (pthread_create(&threads[t], NULL, worker, (void*)(t + 1)) != 0) return FAILED;
    }
    for (int t = 0; t < THREADS; t++) pthread_join(threads[t], NULL);
    __atomic_store_n(&stop, 1, __ATOMIC_RELEASE);
    pthread_join(scan, NULL);
    for (int i = 0; i < MAILBOXES; i++) if (mailbox[i]) take(mailbox[i]);
    if (rt_mem_harden_check_native() != 0) bad++;
    if (guarded && rt_mem_guard_stats() == 0) bad++;
    return bad ? FAILED : 0;
}

/* A write to a freed block must still be found, once, and stay found. */
static int child_tamper(void) {
    uint8_t* block = rt_alloc(48);
    rt_free(block);
    if (rt_mem_harden_check_native() != 0) return FAILED;
    ((volatile uint8_t*)block)[20] = 1;
    return rt_mem_harden_check_native() == 1 && rt_mem_harden_check_native() == 1 ? 0 : FAILED;
}

static uint8_t* text_header(void) {
    char letters[600];
    memset(letters, 'x', sizeof letters);
    const int64_t text = rt_string_new((const uint8_t*)letters, sizeof letters);
    return (uint8_t*)((uintptr_t)text & ~(uintptr_t)7);
}

static int child_text(void) {
    if (rt_transient_array_scope_begin() != 1) return FAILED;
    rt_free(text_header());
    uint8_t* moved = (uint8_t*)rt_realloc(text_header(), 4096);
    if (rt_transient_array_scope_end() != 1) return FAILED;
    if (!moved || moved[16] != 'x' || moved[615] != 'x') return FAILED;
    moved = (uint8_t*)rt_realloc(moved, 8192);
    if (!moved || moved[615] != 'x') return FAILED;
    rt_free(moved);
    return 0;
}

/* Releasing the array frees the raw block that it holds. */
static int child_counted(void) {
    setenv("SIMPLE_RC_RAW_GRAPH", "1", 1);
    int64_t* raw = (int64_t*)rt_alloc_ptrmap(16, 1);
    raw[0] = rt_array_new(1);
    const int64_t holder = rt_array_new(1);
    rt_array_push(holder, (int64_t)(uintptr_t)raw);
    return rt_rc_share(holder) == 1 && rt_rc_release(holder) == 1 ? 0 : FAILED;
}

static int child_double_free(int text) {
    uint8_t* block = text ? text_header() : rt_alloc(48);
    rt_free(block);
    rt_free(block); /* must not return */
    return 0;
}

static int failures = 0;

static void run(const char* self, const char* what, const char* harden, const char* rate, int expect) {
    fflush(stdout);
    const pid_t pid = fork();
    if (pid == 0) {
        setenv("SIMPLE_MEM_HARDEN", harden, 1);
        setenv("SIMPLE_MEM_GUARD_RATE", rate, 1);
        execl(self, self, what, (char*)NULL);
        _exit(127);
    }
    int status = -1;
    if (pid < 0 || waitpid(pid, &status, 0) != pid) status = -1;
    const int ok = WIFEXITED(status) && WEXITSTATUS(status) == expect;
    printf("  %s %s harden=%s rate=%s (status %d)\n", ok ? "ok  " : "FAIL", what, harden, rate, status);
    if (!ok) failures++;
}

int main(int argc, char** argv) {
    if (argc > 1) {
        if (strcmp(argv[1], "threads") == 0) return child_threads(0);
        if (strcmp(argv[1], "guarded") == 0) return child_threads(1);
        if (strcmp(argv[1], "tamper") == 0) return child_tamper();
        if (strcmp(argv[1], "text") == 0) return child_text();
        if (strcmp(argv[1], "counted") == 0) return child_counted();
        return child_double_free(strcmp(argv[1], "text-twice") == 0);
    }
    printf("rt_mem_harden_threads_selfcheck\n");
    run(argv[0], "threads", "0", "0", 0);
    run(argv[0], "threads", "1", "0", 0);
    run(argv[0], "guarded", "0", "20", 0);
    run(argv[0], "guarded", "1", "20", 0);
    run(argv[0], "tamper", "1", "0", 0);
    run(argv[0], "text", "0", "0", 0);
    run(argv[0], "text", "1", "0", 0);
    run(argv[0], "counted", "0", "0", 0);
    run(argv[0], "counted", "1", "0", 0);
    run(argv[0], "twice", "1", "0", 86);
    run(argv[0], "text-twice", "1", "0", 86);
    printf("%s\n", failures ? "FAIL" : "PASS");
    return failures ? 1 : 0;
}
#endif
