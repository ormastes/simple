#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

struct child { pid_t pid; int input; int output; };

static struct child spawn_child(const char *path, const char *mode, int duplex) {
    int input[2], output[2];
    if (duplex) {
        if (socketpair(AF_UNIX, SOCK_STREAM, 0, input)) exit(10);
    } else if (pipe(input) || pipe(output)) exit(10);
    pid_t pid = fork();
    if (pid < 0) exit(11);
    if (pid == 0) {
        if (dup2(input[0], STDIN_FILENO) < 0) _exit(126);
        close(input[0]); close(input[1]);
        if (duplex) {
            close(STDOUT_FILENO);
            execl(path, path, mode, "--duplex", (char *)NULL);
        } else {
            if (dup2(output[1], STDOUT_FILENO) < 0) _exit(126);
            close(output[0]); close(output[1]);
            execl(path, path, mode, (char *)NULL);
        }
        _exit(127);
    }
    close(input[0]);
    if (duplex) return (struct child){pid, input[1], input[1]};
    close(output[1]);
    return (struct child){pid, input[1], output[0]};
}

static void send_line(struct child child, int kind) {
    char line[256];
    int size = snprintf(line, sizeof line, "KPFW1|1|%d|7|3|-1|0|5|0|x\n", kind);
    if (write(child.input, line, (size_t)size) != size) exit(12);
}

static int read_line(struct child child, char *buffer, size_t cap, int timeout_ms) {
    struct pollfd descriptor = {child.output, POLLIN, 0};
    struct timespec start, now;
    if (clock_gettime(CLOCK_MONOTONIC, &start) != 0) return 0;
    for (size_t i = 0; i + 1 < cap; i++) {
        if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) return 0;
        long elapsed_ms = (now.tv_sec - start.tv_sec) * 1000 +
            (now.tv_nsec - start.tv_nsec) / 1000000;
        if (elapsed_ms >= timeout_ms ||
            poll(&descriptor, 1, timeout_ms - (int)elapsed_ms) <= 0 ||
            read(child.output, buffer + i, 1) != 1) return 0;
        if (buffer[i] == '\n') {
            buffer[i + 1] = '\0';
            return 1;
        }
    }
    return 0;
}

static int finish(struct child child, int signal_number) {
    if (signal_number) kill(child.pid, signal_number);
    close(child.input);
    if (child.output != child.input) close(child.output);
    int status = 0;
    if (waitpid(child.pid, &status, 0) != child.pid) exit(13);
    return status;
}

static void clean_case(const char *path, int duplex) {
    char output[1024] = {0};
    struct child child = spawn_child(path, "normal", duplex);
    send_line(child, 0);
    if (!read_line(child, output, sizeof output, 1000) || strcmp(output, "KPFW1|1|1|7|3|-1|0|5|0|x\n")) exit(20);
    static const char request[] = "KPFW1|1|2|7|3|19|41|5|4|x007c0aff\n";
    if (write(child.input, request, sizeof request - 1) != sizeof request - 1 ||
        !read_line(child, output, sizeof output, 1000) ||
        strcmp(output, "KPFW1|1|3|7|3|19|41|5|4|x007c0aff\n")) exit(24);
    send_line(child, 5);
    if (!read_line(child, output, sizeof output, 1000) || strcmp(output, "KPFW1|1|6|7|3|-1|0|5|0|x\n")) exit(21);
    send_line(child, 7);
    if (!read_line(child, output, sizeof output, 1000) || strcmp(output, "KPFW1|1|8|7|3|-1|0|5|0|x\n")) exit(22);
    int status = finish(child, 0);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) exit(23);
}

static void malformed_case(const char *path) {
    char output[128] = {0};
    struct child child = spawn_child(path, "malformed", 0);
    send_line(child, 0);
    if (!read_line(child, output, sizeof output, 1000) || strcmp(output, "not-a-kpf-frame\n")) exit(30);
    int status = finish(child, 0);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 25) exit(31);
}

static void crash_case(const char *path) {
    struct child child = spawn_child(path, "crash", 0);
    send_line(child, 0);
    int status = finish(child, 0);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 23) exit(40);
}

static void timeout_case(const char *path) {
    char output[32];
    struct child child = spawn_child(path, "timeout", 0);
    send_line(child, 0);
    if (read_line(child, output, sizeof output, 50)) exit(50);
    int status = finish(child, SIGKILL);
    if (!WIFSIGNALED(status) || WTERMSIG(status) != SIGKILL) exit(51);
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    clean_case(argv[1], 0);
    clean_case(argv[1], 1);
    malformed_case(argv[1]);
    crash_case(argv[1]);
    timeout_case(argv[1]);
    puts("real worker native acceptance: PASS");
    return 0;
}
