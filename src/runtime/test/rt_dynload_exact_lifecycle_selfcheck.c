#include <dirent.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "runtime.h"

typedef int (*provider_call)(int (*)(void *), void *);

typedef struct {
    pthread_barrier_t call_started;
    pthread_barrier_t call_resume;
    provider_call call;
    int result;
} InFlight;

static void require(int condition, const char *label) {
    if (!condition) {
        fprintf(stderr, "FAIL %s\n", label);
        exit(1);
    }
}

static int snapshot_count(void) {
    static const char expected[] = "/memfd:simple-exact-admit-v1 (deleted)";
    DIR *descriptors = opendir("/proc/self/fd");
    require(descriptors != NULL, "open own descriptor directory");
    int count = 0;
    for (;;) {
        errno = 0;
        struct dirent *entry = readdir(descriptors);
        if (entry == NULL) {
            require(errno == 0, "enumerate descriptors");
            break;
        }
        if (entry->d_name[0] == '.') {
            continue;
        }
        char target[sizeof(expected)];
        ssize_t length = readlinkat(dirfd(descriptors), entry->d_name, target, sizeof(target));
        require(length >= 0, "read own descriptor target");
        if (length == (ssize_t)(sizeof(expected) - 1) &&
            memcmp(target, expected, sizeof(expected) - 1) == 0) {
            ++count;
        }
    }
    require(closedir(descriptors) == 0, "close descriptor directory");
    return count;
}

static void wait_at(pthread_barrier_t *barrier) {
    int result = pthread_barrier_wait(barrier);
    require(result == 0 || result == PTHREAD_BARRIER_SERIAL_THREAD, "wait at barrier");
}

static int pause_inside_provider(void *argument) {
    InFlight *flight = argument;
    wait_at(&flight->call_started);
    wait_at(&flight->call_resume);
    return 0;
}

static void *call_provider_a(void *argument) {
    InFlight *flight = argument;
    flight->result = flight->call(pause_inside_provider, flight);
    return NULL;
}

static int64_t admit(const char *path, const char *digest) {
    int64_t handle = 0;
    require(spl_dynlib_admit_exact_v1(path, digest, &handle) == 0 && handle != 0,
            "admit known-good fixture");
    return handle;
}

static provider_call lookup(int64_t handle) {
    int64_t symbol = spl_dlsym(handle, (int64_t)(intptr_t)"lifecycle_value");
    require(symbol != 0, "load fixture function");
    return (provider_call)(uintptr_t)symbol;
}

int main(int argc, char **argv) {
    require(argc == 7, "arguments A A_SHA256 B B_SHA256 SOURCE SOURCE_SHA256");
    int initial = snapshot_count();
    require(initial == 0, "fresh process has no exact snapshots");

    int64_t handle_a = admit(argv[1], argv[2]);
    int after_a = snapshot_count();
    require(after_a == 1, "A holds one exact snapshot");
    InFlight flight = {.call = lookup(handle_a)};
    require(pthread_barrier_init(&flight.call_started, NULL, 2) == 0, "initialize start barrier");
    require(pthread_barrier_init(&flight.call_resume, NULL, 2) == 0, "initialize resume barrier");
    pthread_t worker;
    require(pthread_create(&worker, NULL, call_provider_a, &flight) == 0, "start A call");
    wait_at(&flight.call_started);

    /* The provider's source has the right digest but is not a shared object.
     * Reject it after snapshot creation while A is still inside its callback. */
    int64_t rejected_handle = -1;
    int64_t rejected = spl_dynlib_admit_exact_v1(argv[5], argv[6], &rejected_handle);
    require(rejected == 5, "loader rejects the digest-matched source file");
    require(rejected_handle == 0, "failed admission clears the output handle");
    int after_rejection = snapshot_count();
    require(after_rejection == after_a, "failed admission releases only its own snapshot");

    int64_t handle_b = admit(argv[3], argv[4]);
    require(handle_a != handle_b, "fixture handles differ");
    int after_b = snapshot_count();
    require(after_b == 2, "A and B hold two exact snapshots");
    int value_b = lookup(handle_b)(NULL, NULL);
    require(value_b == 17, "B returns 17 before A is released");
    wait_at(&flight.call_resume);
    require(pthread_join(worker, NULL) == 0, "join A call");
    require(flight.result == 42, "A retains its 42 result");
    require(pthread_barrier_destroy(&flight.call_started) == 0, "destroy start barrier");
    require(pthread_barrier_destroy(&flight.call_resume) == 0, "destroy resume barrier");

    require(spl_dlclose(handle_b) == 0, "close B");
    int after_close_b = snapshot_count();
    require(after_close_b == 2, "both exact descriptors retained after B close");
    require(spl_dlclose(handle_a) == 0, "close A");
    int after_close_a = snapshot_count();
    require(after_close_a == 2, "both exact descriptors retained after both closes");
    printf("PASS generic_exact_snapshot_lifecycle a=%d b=%d rejected=%lld handle=%lld fds=%d,%d,%d,%d,%d,%d\n",
           flight.result, value_b, (long long)rejected, (long long)rejected_handle,
           initial, after_a, after_rejection, after_b, after_close_b, after_close_a);
    return 0;
}
