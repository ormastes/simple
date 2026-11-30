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

#define SNAPSHOT_CAP ((size_t)16777216)
#define SNAPSHOT_FIELD_CAP ((size_t)4096)
#define SNAPSHOT_NAME_CAP ((size_t)1024)

struct SnapshotWriter {
    uint8_t *bytes;
    size_t length;
    size_t limit;
};

static int snapshot_bytes(struct SnapshotWriter *writer, const void *bytes, size_t length) {
    if (length > writer->limit - writer->length) {
        return EOVERFLOW;
    }
    if (writer->bytes && length) {
        memcpy(writer->bytes + writer->length, bytes, length);
    }
    writer->length += length;
    return 0;
}

static int snapshot_u32(struct SnapshotWriter *writer, uint32_t value) {
    const uint8_t bytes[] = { (uint8_t)value, (uint8_t)(value >> 8),
                             (uint8_t)(value >> 16), (uint8_t)(value >> 24) };
    return snapshot_bytes(writer, bytes, sizeof(bytes));
}

static int snapshot_supported_schema(const struct ArrowSchema *schema) {
    return schema && schema->format && !schema->dictionary && !schema->metadata &&
           (schema->flags == 0 || schema->flags == 2);
}

static int snapshot_validity(struct SnapshotWriter *writer, const struct SimpleArrowFixedSpan *span) {
    if (span->length < 0 || (uint64_t)span->length > SNAPSHOT_CAP ||
        span->null_count < -1 || span->null_count > span->length || span->validity_offset > 7) {
        return EINVAL;
    }
    if (!span->length && span->validity_offset) {
        return EINVAL;
    }
    const size_t needed = span->length ? ((size_t)span->length + span->validity_offset + 7) / 8 : 0;
    if (span->validity ? span->validity_size != needed
                       : span->validity_size || span->validity_offset || (span->length && span->null_count)) {
        return EINVAL;
    }
    if (snapshot_u32(writer, (uint32_t)span->null_count) ||
        snapshot_u32(writer, span->validity_offset) ||
        snapshot_u32(writer, (uint32_t)span->validity_size)) {
        return EOVERFLOW;
    }
    return snapshot_bytes(writer, span->validity, span->validity_size);
}

static int snapshot_record(struct SnapshotWriter *writer, const struct ArrowSchema *schema,
                           const struct SimpleArrowFixedSpan *root,
                           const struct SimpleArrowFixedSpan *fields, size_t n_fields) {
    if (!snapshot_supported_schema(schema) || schema->format[0] != '+' ||
        schema->format[1] != 's' || schema->format[2] != '\0' || !root ||
        n_fields > SNAPSHOT_FIELD_CAP || schema->n_children != (int64_t)n_fields ||
        (n_fields && (!schema->children || !fields)) || root->data || root->data_size) {
        return EINVAL;
    }
    if (snapshot_bytes(writer, "ASC1", 4) ||
        snapshot_u32(writer, (uint32_t)schema->flags) ||
        snapshot_u32(writer, (uint32_t)root->length) ||
        snapshot_u32(writer, (uint32_t)n_fields)) {
        return EOVERFLOW;
    }
    const int root_status = snapshot_validity(writer, root);
    if (root_status) {
        return root_status;
    }
    for (size_t i = 0; i < n_fields; ++i) {
        const struct ArrowSchema *field = schema->children[i];
        const struct SimpleArrowFixedSpan *span = &fields[i];
        if (!snapshot_supported_schema(field) || field->n_children || !field->name ||
            span->length != root->length) {
            return EINVAL;
        }
        const char tag = field->format[0];
        const unsigned width = (tag == 'I' || tag == 'e') && field->format[1] == '\0'
            ? (tag == 'I' ? 4 : 2) : 0;
        if (!width || (uint64_t)span->length > SNAPSHOT_CAP / width ||
            span->data_size != (size_t)span->length * width || (span->data_size && !span->data)) {
            return EINVAL;
        }
        size_t name_size = 0;
        while (name_size <= SNAPSHOT_NAME_CAP && field->name[name_size]) {
            ++name_size;
        }
        if (!name_size || name_size > SNAPSHOT_NAME_CAP) {
            return EINVAL;
        }
        if (snapshot_u32(writer, (uint32_t)name_size) || snapshot_bytes(writer, field->name, name_size) ||
            snapshot_u32(writer, width) || snapshot_u32(writer, (uint32_t)field->flags) ||
            snapshot_u32(writer, (uint32_t)span->data_size) || snapshot_bytes(writer, span->data, span->data_size)) {
            return EOVERFLOW;
        }
        const int status = snapshot_validity(writer, span);
        if (status) {
            return status;
        }
    }
    return 0;
}

int64_t simple_arrow_record_snapshot(const struct ArrowSchema *schema,
                                     const struct SimpleArrowFixedSpan *root,
                                     const struct SimpleArrowFixedSpan *fields,
                                     size_t n_fields, uint8_t *output, size_t capacity) {
    const uint16_t host_order = 1;
    if (*(const uint8_t *)&host_order != 1) {
        return -ENOTSUP;
    }
    struct SnapshotWriter writer = {.limit = SNAPSHOT_CAP};
    const int status = snapshot_record(&writer, schema, root, fields, n_fields);
    if (status) {
        return -status;
    }
    const size_t required = writer.length;
    if (!output || capacity < required) {
        return (int64_t)required;
    }
    writer.bytes = output;
    writer.length = 0;
    writer.limit = required;
    const int copied = snapshot_record(&writer, schema, root, fields, n_fields);
    if (copied) {
        return -copied;
    }
    return writer.length == required ? (int64_t)required : -EINVAL;
}
