#include <stddef.h>

#ifndef FIXTURE_VALUE
#define FIXTURE_VALUE 0 /* the replay sets a value per build */
#endif

int lifecycle_value(int (*pause_in_call)(void *), void *context) {
    if (pause_in_call != NULL && pause_in_call(context) != 0) {
        return -1;
    }
    return FIXTURE_VALUE;
}
