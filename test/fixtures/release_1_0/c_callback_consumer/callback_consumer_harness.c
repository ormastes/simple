#include "callback_lib.h"
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct ConsumerState {
    int64_t sum;
    int invocations;
    int drop_count;
} ConsumerState;

static int64_t on_record(const SimpleConsumerRecordV1 *rec, void *user_ctx) {
    ConsumerState *state = (ConsumerState *)user_ctx;
    state->invocations += 1;
    state->sum += rec->value;
    return rec->value * 2 + (int64_t)rec->tag;
}

static void on_drop(void *user_ctx) {
    ConsumerState *state = (ConsumerState *)user_ctx;
    state->drop_count += 1;
}

static int fail(const char *reason) {
    fprintf(stderr, "FAIL: %s\n", reason);
    return 1;
}

int main(void) {
    if (sizeof(SimpleConsumerRecordV1) != 24) {
        return fail("unexpected sizeof(SimpleConsumerRecordV1)");
    }
    if (offsetof(SimpleConsumerRecordV1, tag) != 0 ||
        offsetof(SimpleConsumerRecordV1, flags) != 4 ||
        offsetof(SimpleConsumerRecordV1, value) != 8 ||
        offsetof(SimpleConsumerRecordV1, checksum) != 16 ||
        _Alignof(SimpleConsumerRecordV1) != 8) {
        return fail("unexpected SimpleConsumerRecordV1 field layout or alignment");
    }

    ConsumerState state = {0, 0, 0};
    SimpleConsumerHandleV1 *bad_handle = NULL;
    if (simple_consumer_open_v1(6u, on_record, on_drop, &state, &bad_handle) != SIMPLE_CONSUMER_ERR_ABI_MISMATCH ||
        bad_handle != NULL) {
        return fail("ABI version 6 was not rejected fail-closed");
    }
    if (simple_consumer_open_v1(99u, on_record, on_drop, &state, &bad_handle) != SIMPLE_CONSUMER_ERR_ABI_MISMATCH ||
        bad_handle != NULL) {
        return fail("ABI version 99 was not rejected fail-closed");
    }
    if (state.drop_count != 0) {
        return fail("drop_fn invoked on rejected ABI open");
    }

    SimpleConsumerHandleV1 *handle = NULL;
    if (simple_consumer_open_v1(SIMPLE_CONSUMER_ABI_V1, on_record, on_drop, &state, &handle) != SIMPLE_CONSUMER_OK ||
        handle == NULL) {
        return fail("failed to open valid ABI v7 consumer handle");
    }

    SimpleConsumerRecordV1 recs[3] = {
        {1u, 0u, 10, 1001ull},
        {2u, 1u, 0, 1002ull},
        {3u, 2u, -5, 1003ull}
    };
    int64_t expected_results[3] = {21, 2, -7};
    for (int i = 0; i < 3; i++) {
        int64_t res = 0;
        if (simple_consumer_invoke_v1(handle, &recs[i], &res) != SIMPLE_CONSUMER_OK) {
            simple_consumer_free_slot_v1(handle);
            return fail("callback invoke failed");
        }
        if (res != expected_results[i]) {
            simple_consumer_free_slot_v1(handle);
            return fail("unexpected callback return value");
        }
    }
    if (state.invocations != 3 || state.sum != 5) {
        simple_consumer_free_slot_v1(handle);
        return fail("unexpected accumulated state");
    }

    if (simple_consumer_dispose_v1(handle) != SIMPLE_CONSUMER_OK || state.drop_count != 1) {
        simple_consumer_free_slot_v1(handle);
        return fail("first dispose did not invoke drop_fn exactly once");
    }

    int64_t post_res = 0;
    if (simple_consumer_invoke_v1(handle, &recs[0], &post_res) != SIMPLE_CONSUMER_ERR_ALREADY_DISPOSED) {
        simple_consumer_free_slot_v1(handle);
        return fail("post-dispose invoke was not rejected");
    }
    if (simple_consumer_dispose_v1(handle) != SIMPLE_CONSUMER_ERR_ALREADY_DISPOSED || state.drop_count != 1) {
        simple_consumer_free_slot_v1(handle);
        return fail("double dispose was not rejected or called drop_fn twice");
    }

    simple_consumer_free_slot_v1(handle);

    printf("# C-callback consumer corpus ABI check (SDN)\n");
    printf("c_callback_consumer_check:\n");
    printf("  schema: simple-c-callback-consumer-check/1\n");
    printf("  abi_version: %u\n", SIMPLE_CONSUMER_ABI_V1);
    printf("  record_size: %zu\n", sizeof(SimpleConsumerRecordV1));
    printf("  callback_invocations: %d\n", state.invocations);
    printf("  disposals: %d\n", state.drop_count);
    printf("  double_dispose_rejected: true\n");
    printf("  post_dispose_invoke_rejected: true\n");
    printf("  abi_mismatch_rejected: true\n");
    printf("  status: \"passed\"\n");
    return 0;
}
