#ifndef SIMPLE_CONSUMER_CALLBACK_LIB_H
#define SIMPLE_CONSUMER_CALLBACK_LIB_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Matches release/version.sdn compatibility.compiler_abi */
#define SIMPLE_CONSUMER_ABI_V1 7u

#define SIMPLE_CONSUMER_OK 0
#define SIMPLE_CONSUMER_ERR_ABI_MISMATCH -2
#define SIMPLE_CONSUMER_ERR_ALREADY_DISPOSED -3
#define SIMPLE_CONSUMER_ERR_INVALID_ARG -4

typedef struct SimpleConsumerRecordV1 {
    uint32_t tag;
    uint32_t flags;
    int64_t value;
    uint64_t checksum;
} SimpleConsumerRecordV1;

typedef int64_t (*simple_consumer_cb_t)(const SimpleConsumerRecordV1 *rec, void *user_ctx);
typedef void (*simple_consumer_drop_t)(void *user_ctx);

typedef struct SimpleConsumerHandleV1 SimpleConsumerHandleV1;

int simple_consumer_open_v1(
    uint32_t abi_version,
    simple_consumer_cb_t cb,
    simple_consumer_drop_t drop_fn,
    void *user_ctx,
    SimpleConsumerHandleV1 **out_handle
);

int simple_consumer_invoke_v1(
    SimpleConsumerHandleV1 *handle,
    const SimpleConsumerRecordV1 *rec,
    int64_t *out_result
);

int simple_consumer_dispose_v1(SimpleConsumerHandleV1 *handle);

void simple_consumer_free_slot_v1(SimpleConsumerHandleV1 *handle);

#ifdef __cplusplus
}
#endif

#endif
