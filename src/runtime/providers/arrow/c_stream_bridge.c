#include "c_stream_bridge.h"

#include <errno.h>
#include <string.h>

/* Frozen Apache Arrow C Data and Stream ABI. The bridge needs no SDK. */
struct ArrowSchema {
    const char *format;
    const char *name;
    const char *metadata;
    int64_t flags;
    int64_t n_children;
    struct ArrowSchema **children;
    struct ArrowSchema *dictionary;
    void (*release)(struct ArrowSchema *);
    void *private_data;
};

struct ArrowArray {
    int64_t length;
    int64_t null_count;
    int64_t offset;
    int64_t n_buffers;
    int64_t n_children;
    const void **buffers;
    struct ArrowArray **children;
    struct ArrowArray *dictionary;
    void (*release)(struct ArrowArray *);
    void *private_data;
};

struct ArrowArrayStream {
    int (*get_schema)(struct ArrowArrayStream *, struct ArrowSchema *);
    int (*get_next)(struct ArrowArrayStream *, struct ArrowArray *);
    const char *(*get_last_error)(struct ArrowArrayStream *);
    void (*release)(struct ArrowArrayStream *);
    void *private_data;
};

void simple_arrow_schema_release(struct ArrowSchema *schema) {
    if (schema && schema->release) {
        schema->release(schema);
        memset(schema, 0, sizeof(*schema));
    }
}

void simple_arrow_batch_release(struct ArrowArray *batch) {
    if (batch && batch->release) {
        batch->release(batch);
        memset(batch, 0, sizeof(*batch));
    }
}

void simple_arrow_stream_release(struct ArrowArrayStream *stream) {
    if (stream && stream->release) {
        stream->release(stream);
        memset(stream, 0, sizeof(*stream));
    }
}

int32_t simple_arrow_schema_acquire(struct ArrowArrayStream *stream,
                                    struct ArrowSchema *out) {
    if (!stream || !stream->release || !stream->get_schema || !out || out->release) {
        return EINVAL;
    }
    struct ArrowSchema acquired = {0};
    const int status = stream->get_schema(stream, &acquired);
    if (status != 0) {
        simple_arrow_schema_release(&acquired);
        return status;
    }
    if (!acquired.release) {
        return EINVAL;
    }
    *out = acquired;
    return 0;
}

int32_t simple_arrow_batch_acquire(struct ArrowArrayStream *stream,
                                   struct ArrowArray *out) {
    if (!stream || !stream->release || !stream->get_next || !out || out->release) {
        return EINVAL;
    }
    struct ArrowArray acquired = {0};
    const int status = stream->get_next(stream, &acquired);
    if (status != 0) {
        simple_arrow_batch_release(&acquired);
        return status;
    }
    if (acquired.release) {
        *out = acquired;
    } else {
        memset(out, 0, sizeof(*out));
    }
    return 0;
}

int32_t simple_arrow_fixed_span(const struct ArrowArray *leaf, size_t width,
                               size_t data_capacity, size_t validity_capacity,
                               struct SimpleArrowFixedSpan *out) {
    if (!out) {
        return EINVAL;
    }
    memset(out, 0, sizeof(*out));
    if (!leaf || !leaf->release || (width != 2 && width != 4) ||
        leaf->offset < 0 || leaf->length < 0 || leaf->null_count < -1 ||
        leaf->null_count > leaf->length || leaf->n_children != 0 ||
        leaf->dictionary || leaf->n_buffers != 2 || !leaf->buffers) {
        return EINVAL;
    }
    if (leaf->length == 0) {
        out->null_count = leaf->null_count;
        return 0;
    }
    const uint64_t offset = (uint64_t)leaf->offset;
    const uint64_t length = (uint64_t)leaf->length;
    const size_t capacity = data_capacity / width;
    if (!leaf->buffers[1] || offset > capacity || length > capacity - offset) {
        return ERANGE;
    }

    struct SimpleArrowFixedSpan span = {
        .data = (const uint8_t *)leaf->buffers[1] + (size_t)offset * width,
        .data_size = (size_t)length * width,
        .length = leaf->length,
        .null_count = leaf->null_count,
    };
    if (leaf->buffers[0]) {
        const uint64_t first = offset / 8;
        const uint64_t last = (offset + length - 1) / 8;
        if (last >= validity_capacity) {
            return ERANGE;
        }
        span.validity = (const uint8_t *)leaf->buffers[0] + (size_t)first;
        span.validity_size = (size_t)(last - first + 1);
        span.validity_offset = (unsigned)(offset % 8);
    } else if (leaf->null_count != 0) {
        return EINVAL;
    }
    *out = span;
    return 0;
}
