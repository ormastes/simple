#include <stdio.h>

__attribute__((constructor))
static void lifecycle_note_init(void) {
    puts("init");
}

void lifecycle_note_main(void) {
    puts("main");
}

__attribute__((destructor))
static void lifecycle_note_fini(void) {
    puts("fini");
}
