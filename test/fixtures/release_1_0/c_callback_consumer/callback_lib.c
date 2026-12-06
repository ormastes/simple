#include "callback_lib.h"
#include <stdlib.h>

struct SimpleConsumerHandleV1 {
    uint32_t abi_version;
    int disposed;
    simple_consumer_cb_t cb;
    simple_consumer_drop_t drop_fn;
    void *user_ctx;
};

int simple_consumer_open_v1(
    uint32_t abi_version,
    simple_consumer_cb_t cb,
    simple_consumer_drop_t drop_fn,
    void *user_ctx,
    SimpleConsumerHandleV1 **out_handle
) {
    if (out_handle == NULL) {
        return SIMPLE_CONSUMER_ERR_INVALID_ARG;
    }
    *out_handle = NULL;
    if (cb == NULL) {
        return SIMPLE_CONSUMER_ERR_INVALID_ARG;
    }
    if (abi_version != SIMPLE_CONSUMER_ABI_V1) {
        return SIMPLE_CONSUMER_ERR_ABI_MISMATCH;
    }
    SimpleConsumerHandleV1 *handle =
        (SimpleConsumerHandleV1 *)malloc(sizeof(SimpleConsumerHandleV1));
    if (handle == NULL) {
        return SIMPLE_CONSUMER_ERR_INVALID_ARG;
    }
    handle->abi_version = abi_version;
    handle->disposed = 0;
    handle->cb = cb;
    handle->drop_fn = drop_fn;
    handle->user_ctx = user_ctx;
    *out_handle = handle;
    return SIMPLE_CONSUMER_OK;
}

int simple_consumer_invoke_v1(
    SimpleConsumerHandleV1 *handle,
    const SimpleConsumerRecordV1 *rec,
    int64_t *out_result
) {
    if (handle == NULL || rec == NULL || out_result == NULL) {
        return SIMPLE_CONSUMER_ERR_INVALID_ARG;
    }
    if (handle->disposed != 0) {
        return SIMPLE_CONSUMER_ERR_ALREADY_DISPOSED;
    }
    *out_result = handle->cb(rec, handle->user_ctx);
    return SIMPLE_CONSUMER_OK;
}

int simple_consumer_dispose_v1(SimpleConsumerHandleV1 *handle) {
    if (handle == NULL) {
        return SIMPLE_CONSUMER_ERR_INVALID_ARG;
    }
    if (handle->disposed != 0) {
        return SIMPLE_CONSUMER_ERR_ALREADY_DISPOSED;
    }
    handle->disposed = 1;
    if (handle->drop_fn != NULL) {
        handle->drop_fn(handle->user_ctx);
    }
    return SIMPLE_CONSUMER_OK;
}

void simple_consumer_free_slot_v1(SimpleConsumerHandleV1 *handle) {
    free(handle);
}
