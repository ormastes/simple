/* A panic ends the process while another thread is blocked reading stdin.
 * Usage: <program> hang | handler */
#include "runtime.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static void* panic_later(void* unused) {
    (void)unused;
    usleep(200000);
    spl_panic("worker");
    return NULL;
}
static void on_exit_handler(void) { printf("handler ran\n"); }

int main(int argc, char** argv) {
    atexit(on_exit_handler);
    printf("buffered\n");
    if (argc > 1 && strcmp(argv[1], "handler") == 0) spl_panic("main");
    pthread_t worker;
    if (pthread_create(&worker, NULL, panic_later, NULL) != 0) return 3;
    char line[8];
    if (fgets(line, sizeof line, stdin) == NULL) return 4;
    return 5;
}
