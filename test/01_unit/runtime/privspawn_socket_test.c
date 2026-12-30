/* A worker child: one end of a socket pair, nothing inherited, and a jail.
 * As root (podman unshare) the child
 * gets another user. Linux. */
#include "../../../src/runtime/runtime_privdrop_v1.c"
#include <dirent.h>
#include <stdio.h>
#include <sys/mman.h>
#include <time.h>

static int failures;
static void check(int ok, const char* what) {
    printf("%s %s\n", ok ? "PASS" : "FAIL", what);
    failures += !ok;
}

static int worker(void) {
    char mode[64];
    /* "spin" has no end of its own: whatever becomes of the test, this ends it. */
    struct rlimit cpu = { 20, 20 };
    if (setrlimit(RLIMIT_CPU, &cpu) != 0) return 7;
    if (rt_privdrop_jail_v1() != 0) return 3;
    for (ssize_t n; (n = read(3, mode, sizeof mode - 1)) > 0;) {
        mode[n] = 0;
        char* block = malloc(64u << 20);
        if (block == NULL) return 4;
        memset(block, 1, 64u << 20);
        free(block);
        if (strcmp(mode, "open") == 0) open("/etc/passwd", O_RDONLY);
        if (strcmp(mode, "unlink") == 0) unlink("/tmp/no-such-file");
        if (strcmp(mode, "socket") == 0) socket(AF_INET, SOCK_STREAM, 0);
        if (strcmp(mode, "fork") == 0) fork();
        if (strcmp(mode, "kill") == 0) kill(getpid(), 0);
        if (strcmp(mode, "spin") == 0) for (;;) {}
        if (strcmp(mode, "big") == 0) return mmap(NULL, 400u << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0) == MAP_FAILED ? 0 : 6;
        if (write(3, "ok", 2) != 2) return 5;
    }
    return 0;
}

static int64_t start(int64_t* fd) {
    int64_t s = rt_privspawn_worker_v1(256 << 20);
    *fd = rt_privspawn_socket_v1(s);
    check(*fd > 3 && rt_privspawn_socket_v1(s) < 0, "the socket is taken once");
    if (getuid() == 0) {
        check(rt_privspawn_run_v1(s) == RT_PRIVDROP_ERR(RT_PRIVDROP_STEP_INVALID, EPERM), "root needs a credential");
        int64_t cred = rt_privcred_new_v1(1000, 1000);
        rt_privspawn_cred_v1(s, cred);
        rt_privcred_free_v1(cred);
    }
    int64_t pid = rt_privspawn_run_v1(s);
    check(rt_privspawn_run_v1(s) < 0, "runs once");
    rt_privspawn_free_v1(s);
    return pid;
}

static int answer(int64_t fd) {
    char buf[8];
    for (int i = 0; i < 5000; i++) {
        ssize_t n = read((int)fd, buf, sizeof buf);
        if (n == 2) return 1;
        if (n == 0 || (n < 0 && errno != EAGAIN)) return 0;
        nanosleep(&(struct timespec){0, 1000000}, NULL);
    }
    return 0;
}

static long now_us(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000 + t.tv_nsec / 1000;
}

/* The status of a child that is being ended; -1 after a second. */
static int64_t ended(int64_t pid) {
    for (int i = 0; i < 1000; i++) {
        int64_t status = rt_privspawn_stop_v1(pid);
        if (status != RT_PRIVSPAWN_STILL_ENDING) return status;
        nanosleep(&(struct timespec){0, 1000000}, NULL);
    }
    return -1;
}

static int64_t spinning(int64_t* fd) {
    int64_t pid = start(fd);
    (void)!write((int)*fd, "spin", 4);
    nanosleep(&(struct timespec){0, 300000000}, NULL);
    return pid;
}

static void ends_and_limits(void) {
    int64_t fd;
    check(prctl(PR_GET_DUMPABLE) == 0, "the caller cannot be dumped");
    int64_t pid = spinning(&fd);
    check(getsid((pid_t)pid) == (pid_t)pid, "a worker has its own session");
    long t = now_us();
    int64_t status = rt_privspawn_stop_v1(pid);
    t = now_us() - t;
    if (status == RT_PRIVSPAWN_STILL_ENDING) status = ended(pid);
    check(t < 50000 && status == SIGKILL, "stop does not wait, and the worker is gone soon");
    close((int)fd);

    pid = start(&fd);
    (void)!write((int)fd, "big", 3);
    check(rt_privspawn_wait_v1(pid) == 0, "no more address space than it was given");
    close((int)fd);

    /* The caller dies, the worker with it. */
    int out[2];
    if (pipe(out) != 0) return;
    pid_t caller = fork();
    if (caller == 0) {
        pid = spinning(&fd);
        (void)!write(out[1], &pid, sizeof pid);
        kill(getpid(), SIGKILL);
    }
    waitpid(caller, NULL, 0);
    char path[64], state = 'R';
    if (read(out[0], &pid, sizeof pid) != sizeof pid) return;
    snprintf(path, sizeof path, "/proc/%lld/stat", (long long)pid);
    for (int i = 0; i < 1000 && state != 0 && state != 'Z'; i++) {
        FILE* f = fopen(path, "r");
        state = 0;
        if (f != NULL) { if (fscanf(f, "%*d %*s %c", &state) != 1) state = 0; fclose(f); }
        nanosleep(&(struct timespec){0, 1000000}, NULL);
    }
    check(state == 0 || state == 'Z', "a worker ends with its caller");

    if (getuid() != 0) return;
    /* A caller of another identity has no right to end the worker, and its death
     * does not end it either: the kernel asks for the same right. So a pool does
     * not start with such an identity, and here the test ends the worker. */
    caller = fork();
    if (caller == 0) {
        pid = spinning(&fd);
        (void)!write(out[1], &pid, sizeof pid);
        int64_t cred = rt_privcred_new_v1(1001, 1001);
        if (rt_privcred_drop_self_v1(cred) != 0) _exit(1);
        if (prctl(PR_GET_DUMPABLE) != 0) _exit(2);
        t = now_us();
        status = rt_privspawn_stop_v1(pid);
        t = now_us() - t;
        printf("stop without the right: %lld after %ld us\n", (long long)status, t);
        fflush(stdout);
        _exit(status == RT_PRIVDROP_ERR(RT_PRIVDROP_STEP_WAIT, EPERM) && t < 50000 ? 0 : 1);
    }
    int raw = 0;
    waitpid(caller, &raw, 0);
    check(read(out[0], &pid, sizeof pid) == sizeof pid && kill((pid_t)pid, SIGKILL) == 0, "it outlives such a caller, and the test ends it");
    check(raw >> 8 != 2, "the caller cannot be dumped after it gave up root rights");
    check(raw == 0, "stop without the right to it says so at once");
}

int main(int argc, char** argv) {
    if (argc > 1) return strcmp(argv[1], "--simple-worker") == 0 ? worker() : 2;
    setvbuf(stdout, NULL, _IOLBF, 0);
    close(0); /* the pair must not land there */
    int leaked = dup2(1, 77); /* no close-on-exec */
    int64_t fd;
    int64_t pid = start(&fd);
    printf("pid %lld\n", (long long)pid);
    check(pid > 0 && leaked == 77, "the child runs");
    check(write((int)fd, "x", 1) == 1 && answer(fd), "a jailed worker computes and answers");
    char path[128], line[256] = "";
    snprintf(path, sizeof path, "/proc/%lld/environ", (long long)pid);
    FILE* f = fopen(path, "r");
    if (f != NULL) { check(fgetc(f) == EOF, "empty environment"); fclose(f); }
    snprintf(path, sizeof path, "ls /proc/%lld/fd 2>&1 | tr '\\n' ' '", (long long)pid);
    f = popen(path, "r");
    if (fgets(line, sizeof line, f) == NULL) line[0] = 0;
    pclose(f);
    printf("descriptors of the child: %s\n", line);
    snprintf(path, sizeof path, "grep -E '^(Uid|Groups|Seccomp|NoNewPrivs):' /proc/%lld/status", (long long)pid);
    f = popen(path, "r");
    while (fgets(line, sizeof line, f) != NULL) fputs(line, stdout);
    pclose(f);
    close((int)fd);
    check(rt_privspawn_wait_v1(pid) == 0, "ends when the parent closes its end");
    const char* modes[] = { "open", "unlink", "socket", "fork", "kill" };
    for (int i = 0; i < 5; i++) {
        pid = start(&fd);
        if (write((int)fd, modes[i], strlen(modes[i])) < 1 || answer(fd)) check(0, modes[i]);
        int status = (int)rt_privspawn_wait_v1(pid);
        check(WIFSIGNALED(status) && WTERMSIG(status) == SIGSYS && !WCOREDUMP(status), modes[i]);
        close((int)fd);
    }
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    pid = start(&fd);
    (void)!write((int)fd, "x", 1);
    answer(fd);
    clock_gettime(CLOCK_MONOTONIC, &b);
    printf("start to first answer: %ld us\n", (long)((b.tv_sec - a.tv_sec) * 1000000 + (b.tv_nsec - a.tv_nsec) / 1000));
    close((int)fd);
    rt_privspawn_wait_v1(pid);
    ends_and_limits();
    printf("privspawn_socket: %d failures\n", failures);
    return failures != 0;
}
