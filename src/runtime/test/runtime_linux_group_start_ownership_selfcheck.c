/* Non-Windows test: the POSIX/Linux/macOS APIs it uses have no Windows build here. */
#if defined(_WIN32)
#include <stdio.h>
int main(void) { puts("SKIP: runtime_linux_group_start_ownership_selfcheck is POSIX-only; no Windows build"); return 77; }
#else
/* Inject kernel boundaries to exercise the real start/collect owner code.
 * This is lifecycle fault evidence, not cgroup containment qualification. */
#define _GNU_SOURCE
#include <assert.h>
#include <stdarg.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static int fail_clock, clone_calls, clock_calls, reap_ready, fail_remove;
static int wait_calls, blocking_wait_calls;
static int newline_readbacks;
static const char *readback_name, *readback_value;
static const pid_t child_pid = 424242;
static const char *group_files[] = {"memory.max", "memory.swap.max",
    "memory.oom.group", "memory.peak", "memory.current", "cgroup.events",
    "cgroup.kill"};

static void write_leaf(int dir, const char *name, const char *value) {
    int fd = openat(dir, name, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    assert(fd >= 0);
    assert(write(fd, value, strlen(value)) == (ssize_t)strlen(value));
    assert(close(fd) == 0);
}

static int test_mkdirat(int dir, const char *name, mode_t mode) {
    int result = mkdirat(dir, name, mode);
    if (result || strncmp(name, "simple-native-", 14)) return result;
    int group = openat(dir, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    assert(group >= 0);
    for (size_t i = 0; i < sizeof(group_files) / sizeof(group_files[0]); i++)
        write_leaf(group, group_files[i], !strcmp(group_files[i], "cgroup.events")
            ? "populated 1\n" : "0");
    /* Prefix writes leave these controlled readback suffixes in the regular
     * file fixture. Kernel cgroup reads normally return one final newline. */
    if (newline_readbacks) {
        write_leaf(group, "memory.swap.max", "0\n");
        write_leaf(group, "memory.oom.group", "0\n");
    }
    if (readback_name) write_leaf(group, readback_name, readback_value);
    close(group);
    return 0;
}

static int test_unlinkat(int dir, const char *name, int flags) {
    if (flags == AT_REMOVEDIR && !strncmp(name, "simple-native-", 14)) {
        if (fail_remove) { errno = EBUSY; return -1; }
        int group = openat(dir, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        assert(group >= 0);
        for (size_t i = 0; i < sizeof(group_files) / sizeof(group_files[0]); i++)
            if (unlinkat(group, group_files[i], 0)) assert(errno == ENOENT);
        close(group);
    }
    return unlinkat(dir, name, flags);
}

static int test_clock_gettime(clockid_t clock_id, struct timespec *value) {
    (void)clock_id;
    clock_calls++;
    if (fail_clock) { errno = EIO; return -1; }
    *value = (struct timespec){.tv_sec = 10};
    return 0;
}

static long test_syscall(long number, ...) {
    va_list args;
    va_start(args, number);
    long result = -1;
    if (number == SYS_memfd_create) {
        const char *name = va_arg(args, const char *);
        int flags = va_arg(args, int);
        result = syscall(number, name, flags);
    } else if (number == SYS_clone3) {
        struct clone_args *clone = va_arg(args, struct clone_args *);
        assert(va_arg(args, size_t) == sizeof(*clone));
        assert(clone->flags == (CLONE_PIDFD | CLONE_INTO_CGROUP));
        assert(clone->exit_signal == SIGCHLD);
        assert(fcntl((int)clone->cgroup, F_GETFD) >= 0);
        *(int *)(uintptr_t)clone->pidfd = open("/dev/null", O_RDONLY | O_CLOEXEC);
        assert(*(int *)(uintptr_t)clone->pidfd >= 0);
        clone_calls++;
        result = child_pid;
    } else {
        assert(!"unexpected syscall in start ownership fixture");
    }
    va_end(args);
    return result;
}

static pid_t test_waitpid(pid_t pid, int *status, int options) {
    assert(pid == child_pid);
    wait_calls++;
    if (!(options & WNOHANG)) blocking_wait_calls++;
    if (status) *status = 0;
    return reap_ready || !(options & WNOHANG) ? child_pid : 0;
}

#include "../runtime.h"

static void owned_sha256(const uint8_t *data, size_t len, uint8_t out[32]) {
    (void)data; (void)len; memset(out, 0, 32);
}
static char **owned_adapter_copy_argv(const char *command, uint64_t length,
        SplArray *args, int64_t *argc, int *error) {
    (void)args;
    char **value = calloc(2, sizeof(char *));
    if (!value) return NULL;
    value[0] = calloc((size_t)length + 1, 1);
    if (!value[0]) { free(value); return NULL; }
    memcpy(value[0], command, (size_t)length);
    *argc = 0; *error = 0; return value;
}
static void owned_adapter_free_argv(char **value, int64_t argc) {
    (void)argc;
    if (value) { free(value[0]); free(value); }
}
static SplArray *owned_adapter_values(const int64_t *values, int64_t count) {
    SplArray *result = calloc(1, sizeof(*result));
    assert(result);
    result->items = calloc((size_t)count, sizeof(*result->items));
    assert(result->items);
    result->cap = result->len = count;
    for (int64_t i = 0; i < count; i++) result->items[i].as_int = values[i];
    return result;
}
static int owned_adapter_fill_reserved_values(SplArray *array, const int64_t *values, int64_t count) {
    if (!array || !values || count < 0 || array->cap < count) return 0;
    for (int64_t i = 0; i < count; i++) array->items[i].as_int = values[i];
    array->len = count;
    return 1;
}
SplArray *rt_array_new(int64_t capacity) {
    SplArray *result = calloc(1, sizeof(*result));
    if (!result) return NULL;
    if (capacity > 0) {
        result->items = calloc((size_t)capacity, sizeof(*result->items));
        if (!result->items) { free(result); return NULL; }
        result->cap = capacity;
    }
    return result;
}
void rt_array_free(SplArray *array) { if (array) { free(array->items); free(array); } }
int64_t rt_array_len(SplArray *array) { return array ? array->len : -1; }
int64_t rt_array_get(SplArray *array, int64_t index) {
    return array && index >= 0 && index < array->len ? array->items[index].as_int : 0;
}
int8_t rt_value_is_int(int64_t value) { (void)value; return 1; }
int64_t rt_value_as_int(int64_t value) { return value; }
int64_t rt_string_len(int64_t value) { (void)value; return -1; }
const uint8_t *rt_string_data(int64_t value) { (void)value; return NULL; }
int rt_process_stream_claim_launch_v2(int64_t a, const char *b, int64_t c, const char *d, int64_t e, int *f, int *g, int *h) {
    (void)a; (void)b; (void)c; (void)d; (void)e; (void)f; (void)g; (void)h; return ENOTSUP;
}
int rt_process_stream_launch_not_started_v2(int64_t a, const char *b, int64_t c, const char *d, int64_t e) {
    (void)a; (void)b; (void)c; (void)d; (void)e; return ENOTSUP;
}
int rt_process_stream_publish_broker_v2(int64_t a, const char *b, int64_t c, const char *d, int64_t e, int64_t f) {
    (void)a; (void)b; (void)c; (void)d; (void)e; (void)f; return ENOTSUP;
}

#define clock_gettime test_clock_gettime
#define syscall test_syscall
#define mkdirat test_mkdirat
#define unlinkat test_unlinkat
#define waitpid test_waitpid
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wmisleading-indentation"
#endif
#include "../runtime_linux_group_owner_impl.h"
#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC diagnostic pop
#endif
#undef waitpid
#undef unlinkat
#undef mkdirat
#undef syscall
#undef clock_gettime

static void free_receipt(SplArray *receipt) {
    free(receipt->items); free(receipt);
}

static SplArray *start(const char *root, const char *identity) {
    char out[4096], err[4096], resolved_bin[4096];
    snprintf(out, sizeof(out), "%s/stdout", root);
    snprintf(err, sizeof(err), "%s/stderr", root);
    const char *bin_path = realpath("/bin/true", resolved_bin) ? resolved_bin : "/bin/true";
    SplArray empty = {0};
    return rt_linux_group_start_v1(bin_path, strlen(bin_path), identity, 64,
        &empty, &empty, root, strlen(root), root, strlen(root), identity, 64,
        1048576, 1000, out, strlen(out), err, strlen(err));
}

static void assert_owned(int parent, int group, int pidfd) {
    assert(rt_linux_group.active && !rt_linux_group.collected);
    assert(rt_linux_group.pid == child_pid);
    assert(rt_linux_group.parent_fd == parent && rt_linux_group.group_fd == group);
    assert(rt_linux_group.pidfd == pidfd);
    assert(fcntl(parent, F_GETFD) >= 0);
    assert(fcntl(group, F_GETFD) >= 0);
    assert(fcntl(pidfd, F_GETFD) >= 0);
}

static void check_cleanup_retry(int cancel) {
    char root[] = "/tmp/simple-group-retry-XXXXXX";
    assert(mkdtemp(root));
    int parent = open(root, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    assert(parent >= 0 && test_mkdirat(parent, "simple-native-retry", 0700) == 0);
    int group = openat(parent, "simple-native-retry", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    int pidfd = open("/dev/null", O_RDONLY | O_CLOEXEC);
    assert(group >= 0 && pidfd >= 0);
    rt_linux_group = (RtLinuxGroup){.active=1, .parent_fd=parent, .group_fd=group,
        .pidfd=pidfd, .pid=child_pid, .started_ms=9000,
        .timeout_ms=cancel ? 0 : 1000};
    strcpy(rt_linux_group.name, "simple-native-retry");
    reap_ready = 0;
    assert(unlinkat(group, "cgroup.kill", 0) == 0);
    if (cancel) assert(rt_linux_group_cancel_v1(1) == ENOENT);
    /* A persistent failure remains an error on every poll/collect. Neither
     * the timeout flag nor cancellation intent means kill was delivered. */
    for (int attempt = 0; attempt < 3; attempt++) {
        SplArray *receipt = attempt == 1 ? rt_linux_group_collect_v1(1)
            : rt_linux_group_poll_v1(1);
        assert(receipt->items[0].as_int == ENOENT);
        assert(receipt->items[1].as_int == 0 && receipt->items[2].as_int == 0);
        assert(receipt->items[3].as_int == 0 && receipt->items[4].as_int == 1);
        assert(receipt->items[6].as_int == !cancel);
        assert(receipt->items[7].as_int == cancel);
        free_receipt(receipt);
        assert_owned(parent, group, pidfd);
    }
    /* Recovery retries without a second cancel request or resetting timeout. */
    write_leaf(group, "cgroup.kill", "0");
    SplArray *receipt = rt_linux_group_poll_v1(1);
    assert(receipt->items[0].as_int == 0 && receipt->items[1].as_int == 0);
    free_receipt(receipt);
    char killed[8];
    assert(rt_lg_read_at(group, "cgroup.kill", killed, sizeof(killed)));
    assert(!strcmp(killed, "1"));
    receipt = rt_linux_group_collect_v1(1);
    assert(receipt->items[0].as_int == EBUSY && receipt->items[1].as_int == 0);
    free_receipt(receipt);
    reap_ready = 1;
    receipt = rt_linux_group_collect_v1(1);
    assert(receipt->items[0].as_int == EBUSY && receipt->items[1].as_int == 0);
    free_receipt(receipt);
    assert_owned(parent, group, pidfd);
    write_leaf(group, "cgroup.events", "populated 0\n");
    receipt = rt_linux_group_collect_v1(1);
    assert(receipt->items[0].as_int == 0 && receipt->items[1].as_int == 1);
    assert(receipt->items[6].as_int == !cancel && receipt->items[7].as_int == cancel);
    free_receipt(receipt);
    assert(rt_linux_group.collected && blocking_wait_calls == 0);
    assert(fcntl(parent, F_GETFD) == -1 && errno == EBADF);
    assert(fcntl(group, F_GETFD) == -1 && errno == EBADF);
    assert(fcntl(pidfd, F_GETFD) == -1 && errno == EBADF);
    assert(rmdir(root) == 0);
    rt_linux_group = (RtLinuxGroup){0};
    reap_ready = 0;
    wait_calls = 0;
}

/* Descendant retirement cannot wait for unrelated resource telemetry. */
static void check_cleanup_telemetry_failure(const char *metric, int missing) {
    char root[] = "/tmp/simple-group-telemetry-XXXXXX";
    assert(mkdtemp(root));
    int parent = open(root, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    assert(parent >= 0 && test_mkdirat(parent, "simple-native-telemetry", 0700) == 0);
    int group = openat(parent, "simple-native-telemetry", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    int pidfd = open("/dev/null", O_RDONLY | O_CLOEXEC);
    assert(group >= 0 && pidfd >= 0);
    rt_linux_group = (RtLinuxGroup){.active=1, .parent_fd=parent, .group_fd=group,
        .pidfd=pidfd, .pid=child_pid, .started_ms=10000, .timeout_ms=1000};
    strcpy(rt_linux_group.name, "simple-native-telemetry");
    reap_ready = 1;
    if (missing) assert(unlinkat(group, metric, 0) == 0);
    else write_leaf(group, metric, "invalid");
    SplArray *receipt = rt_linux_group_poll_v1(1);
    assert(receipt->items[0].as_int == EIO);
    assert(receipt->items[1].as_int == 0 && receipt->items[2].as_int == 1);
    assert(receipt->items[3].as_int == 0 && receipt->items[6].as_int == 0);
    free_receipt(receipt);
    char killed[8];
    assert(rt_lg_read_at(group, "cgroup.kill", killed, sizeof(killed)));
    assert(!strcmp(killed, "1"));
    assert_owned(parent, group, pidfd);
    /* Telemetry failure still blocks collection, even after population drops. */
    write_leaf(group, "cgroup.events", "populated 0\n");
    receipt = rt_linux_group_collect_v1(1);
    assert(receipt->items[0].as_int == EIO && receipt->items[1].as_int == 0);
    free_receipt(receipt);
    assert_owned(parent, group, pidfd);
    write_leaf(group, metric, "0");
    receipt = rt_linux_group_collect_v1(1);
    assert(receipt->items[0].as_int == 0 && receipt->items[1].as_int == 1);
    free_receipt(receipt);
    assert(rt_linux_group.collected && blocking_wait_calls == 0);
    assert(fcntl(parent, F_GETFD) == -1 && errno == EBADF);
    assert(fcntl(group, F_GETFD) == -1 && errno == EBADF);
    assert(fcntl(pidfd, F_GETFD) == -1 && errno == EBADF);
    assert(rmdir(root) == 0);
    rt_linux_group = (RtLinuxGroup){0};
    reap_ready = 0;
    wait_calls = 0;
}

int main(void) {
    check_cleanup_telemetry_failure("memory.current", 0);
    check_cleanup_telemetry_failure("memory.current", 1);
    check_cleanup_telemetry_failure("memory.peak", 0);
    check_cleanup_telemetry_failure("memory.peak", 1);
    check_cleanup_retry(0);
    check_cleanup_retry(1);
    char root[] = "/tmp/simple-group-start-XXXXXX";
    assert(mkdtemp(root));
    int root_fd = open(root, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    assert(root_fd >= 0 && mkdirat(root_fd, "parent", 0700) == 0);
    int parent = openat(root_fd, "parent", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    assert(parent >= 0);
    write_leaf(parent, "cgroup.subtree_control", "memory\n");
    struct stat info;
    assert(fstat(parent, &info) == 0);
    char identity[65]; memset(identity, '0', 64); identity[64] = 0;
    rt_lg_delegation.active = 1;
    rt_lg_delegation.root_fd = root_fd; rt_lg_delegation.parent_fd = parent;
    rt_lg_delegation.device = info.st_dev; rt_lg_delegation.inode = info.st_ino;
    strcpy(rt_lg_delegation.name, "parent");
    strcpy(rt_lg_delegation.attempt, root); strcpy(rt_lg_delegation.identity, identity);

    const char *bad_swap[] = {"01\n", "0junk", "0 \n", "0\t\n",
        "0\n1\n", "09223372036854775808\n"};
    const char *bad_oom[] = {"10\n", "1junk", "1 \n", "1\t\n",
        "1\n0\n", "18446744073709551616\n"};
    int admission_clock_calls = clock_calls;
    for (int metric = 0; metric < 2; metric++) {
        readback_name = metric ? "memory.oom.group" : "memory.swap.max";
        for (size_t i = 0; i < sizeof(bad_swap) / sizeof(bad_swap[0]); i++) {
            readback_value = metric ? bad_oom[i] : bad_swap[i];
            SplArray *rejected = start(root, identity);
            assert(rejected->items[0].as_int == 0 && rejected->items[1].as_int != 0);
            assert(clone_calls == 0 && clock_calls == admission_clock_calls && wait_calls == 0);
            assert(!rt_linux_group.active);
            char group_name[80];
            snprintf(group_name, sizeof(group_name), "simple-native-%s", identity);
            assert(faccessat(parent, group_name, F_OK, 0) == -1 && errno == ENOENT);
            assert(faccessat(root_fd, "stdout", F_OK, 0) == -1 && errno == ENOENT);
            assert(faccessat(root_fd, "stderr", F_OK, 0) == -1 && errno == ENOENT);
            assert(fcntl(parent, F_GETFD) >= 0 && fcntl(root_fd, F_GETFD) >= 0);
            free_receipt(rejected);
        }
    }
    readback_name = readback_value = NULL;

    /* Exact readbacks without newlines pass control admission and reach the
     * clock. A failed clock still rejects before execution or blocking reap. */
    fail_clock = 1;
    SplArray *receipt = start(root, identity);
    assert(receipt->items[0].as_int == 0 && receipt->items[1].as_int == EIO);
    assert(clock_calls == admission_clock_calls + 1);
    assert(clone_calls == 0 && blocking_wait_calls == 0);
    assert(!rt_linux_group.active);
    free_receipt(receipt);
    /* The preflight may have created exclusive output files. */
    unlinkat(root_fd, "stdout", 0); unlinkat(root_fd, "stderr", 0);

    fail_clock = 0;
    newline_readbacks = 1;
    int before_clock = clock_calls;
    receipt = start(root, identity);
    assert(receipt->items[0].as_int == 1 && receipt->items[1].as_int == 0);
    assert(clone_calls == 1 && clock_calls == before_clock + 1);
    assert(wait_calls == 0);
    free_receipt(receipt);
    int owned_parent = rt_linux_group.parent_fd, group = rt_linux_group.group_fd;
    int pidfd = rt_linux_group.pidfd;
    assert_owned(owned_parent, group, pidfd);

    /* Failed kill and failed collection retain every ownership handle. */
    assert(unlinkat(group, "cgroup.kill", 0) == 0);
    assert(rt_linux_group_cancel_v1(1) == ENOENT);
    receipt = rt_linux_group_collect_v1(1);
    assert(receipt->items[0].as_int == ENOENT);
    free_receipt(receipt);
    assert_owned(owned_parent, group, pidfd);
    assert(rt_linux_group_parent_release_v1(rt_lg_delegation.token) == EBUSY);

    write_leaf(group, "cgroup.kill", "0");
    assert(rt_linux_group_cancel_v1(1) == 0);
    reap_ready = 1;
    receipt = rt_linux_group_collect_v1(1);
    assert(receipt->items[0].as_int == EBUSY); /* leader alone is not proof */
    free_receipt(receipt);
    assert_owned(owned_parent, group, pidfd);
    write_leaf(group, "cgroup.events", "populated 0\n");
    fail_remove = 1;
    receipt = rt_linux_group_collect_v1(1);
    assert(receipt->items[0].as_int == EBUSY);
    free_receipt(receipt);
    assert_owned(owned_parent, group, pidfd);
    fail_remove = 0;
    receipt = rt_linux_group_collect_v1(1);
    assert(receipt->items[0].as_int == 0 && receipt->items[1].as_int == 1);
    free_receipt(receipt);
    assert(rt_linux_group.collected && blocking_wait_calls == 0);
    assert(fcntl(owned_parent, F_GETFD) == -1 && errno == EBADF);
    assert(fcntl(group, F_GETFD) == -1 && errno == EBADF);
    assert(fcntl(pidfd, F_GETFD) == -1 && errno == EBADF);
    assert(unlinkat(parent, "cgroup.subtree_control", 0) == 0);
    assert(rt_linux_group_parent_release_v1(rt_lg_delegation.token) == 0);
    char out[4096], err[4096];
    snprintf(out, sizeof(out), "%s/stdout", root); unlink(out);
    snprintf(err, sizeof(err), "%s/stderr", root); unlink(err);
    assert(rmdir(root) == 0);
    puts("runtime_linux_group_start_ownership: PASS (injected lifecycle only)");
    return 0;
}

#endif /* !_WIN32 */
