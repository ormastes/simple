#include "../../../src/runtime/providers/arrow/c_stream_bridge.h"

#include <assert.h>
#include <errno.h>
#include <stdio.h>
#include <string.h>

/* Independent producer declarations for the stable Arrow C ABI. */
struct ArrowSchema {
    const char *format, *name, *metadata;
    int64_t flags, n_children;
    struct ArrowSchema **children, *dictionary;
    void (*release)(struct ArrowSchema *);
    void *private_data;
};
struct ArrowArray {
    int64_t length, null_count, offset, n_buffers, n_children;
    const void **buffers;
    struct ArrowArray **children, *dictionary;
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

struct Probe {
    unsigned schema_calls, batch_calls, schema_releases, batch_releases, stream_releases;
    unsigned capacity_calls;
    int schema_error, batch_error;
    const struct ArrowSchema *record_schema;
    const struct ArrowArray *record_batch;
    const struct SimpleArrowBufferCapacity *record_capacities;
};
static uint32_t words[10] = { 0, 1, 2, 3, 4, 7, 200, 300, UINT32_MAX, 7 };
static uint8_t validity[2] = { 0xa0, 0x03 };
static const void *buffers[] = { validity, words };

static void schema_release(struct ArrowSchema *schema) {
    struct Probe *probe = schema->private_data;
    if (probe) ++probe->schema_releases;
    for (int64_t i = 0; i < schema->n_children; ++i) {
        struct ArrowSchema *child = schema->children[i];
        if (child->release) child->release(child);
    }
    schema->release = NULL;
}
static void batch_release(struct ArrowArray *batch) {
    struct Probe *probe = batch->private_data;
    if (probe) ++probe->batch_releases;
    for (int64_t i = 0; i < batch->n_children; ++i) {
        struct ArrowArray *child = batch->children[i];
        if (child->release) child->release(child);
    }
    batch->release = NULL;
}
static void stream_release(struct ArrowArrayStream *stream) {
    struct Probe *probe = stream->private_data;
    ++probe->stream_releases;
    stream->release = NULL;
}
static int schema_next(struct ArrowArrayStream *stream, struct ArrowSchema *out) {
    struct Probe *probe = stream->private_data;
    ++probe->schema_calls;
    *out = (struct ArrowSchema){.format = "I", .release = schema_release, .private_data = probe};
    if (probe->record_schema) {
        *out = *probe->record_schema;
        out->release = schema_release;
        out->private_data = probe;
    }
    return probe->schema_error;
}
static int batch_next(struct ArrowArrayStream *stream, struct ArrowArray *out) {
    struct Probe *probe = stream->private_data;
    ++probe->batch_calls;
    if (probe->batch_calls != 1 && !probe->batch_error) {
        return 0; /* EOF leaves release NULL. */
    }
    *out = (struct ArrowArray){
        .length = 5, .null_count = -1, .offset = 5, .n_buffers = 2,
        .buffers = buffers, .release = batch_release, .private_data = probe,
    };
    if (probe->record_batch) {
        *out = *probe->record_batch;
        out->release = batch_release;
        out->private_data = probe;
    }
    return probe->batch_error;
}

static int32_t record_capacities(void *context, const struct ArrowArray *batch,
                               size_t *root_validity_size,
                               struct SimpleArrowBufferCapacity *children, size_t n_children) {
    struct Probe *probe = context;
    ++probe->capacity_calls;
    assert(batch->release == batch_release && batch->private_data == probe);
    assert(batch->children == probe->record_batch->children && probe->batch_releases == 0);
    assert(n_children == 2);
    *root_validity_size = 0;
    children[0] = probe->record_capacities[0];
    children[1] = probe->record_capacities[1];
    return 0;
}

static void check_stream_snapshot_next(struct ArrowSchema schema, struct ArrowArray record,
                                       const struct SimpleArrowBufferCapacity sizes[2],
                                       const uint8_t *expected, int64_t outcome) {
    struct ArrowSchema schema_key = *schema.children[0], schema_weight = *schema.children[1];
    struct ArrowSchema *schema_children[] = {&schema_key, &schema_weight};
    schema.children = schema_children;
    struct ArrowArray record_key = *record.children[0], record_weight = *record.children[1];
    struct ArrowArray *record_children[] = {&record_key, &record_weight};
    record.children = record_children;
    struct Probe probe = {.record_schema = &schema, .record_batch = &record, .record_capacities = sizes};
    struct ArrowArrayStream stream = {.get_schema = schema_next, .get_next = batch_next,
        .release = stream_release, .private_data = &probe};
    struct ArrowSchema acquired_schema = {0};
    uint8_t *output = NULL;

    assert(simple_arrow_schema_acquire(&stream, &acquired_schema) == 0);
    assert(simple_arrow_stream_snapshot_next(&stream, &acquired_schema, record_capacities, &probe, &output) == outcome);
    assert(probe.batch_calls == 1 && probe.capacity_calls == 1 && probe.batch_releases == 1);
    assert(record_key.release == NULL && record_weight.release == NULL);
    if (outcome > 0) {
        assert(output != NULL && memcmp(output, expected, (size_t)outcome) == 0);
        simple_arrow_stream_snapshot_free(output);
        output = NULL;
        assert(simple_arrow_stream_snapshot_next(&stream, &acquired_schema, record_capacities, &probe, &output) == 0);
        assert(probe.batch_calls == 2 && probe.capacity_calls == 1 && probe.batch_releases == 1);
    }
    assert(output == NULL);
    assert(probe.schema_releases == 0 && probe.stream_releases == 0);
    assert(acquired_schema.release == schema_release && stream.release == stream_release);
    simple_arrow_schema_release(&acquired_schema);
    simple_arrow_stream_release(&stream);
    assert(probe.schema_releases == 1 && probe.stream_releases == 1);
}

static void write_packet(const char *path, const uint8_t *bytes, size_t length) {
    if (path) {
        FILE *file = fopen(path, "wb");
        assert(file && fwrite(bytes, 1, length, file) == length);
        assert(fclose(file) == 0);
    }
}

static void check_record_snapshot(const char *packet_path, const char *masked_path) {
    const uint32_t keys[] = {999, 1, 4, 1};
    const uint16_t weights[] = {0, 0, 0x4000, 0x4400, 0x4200};
    const void *key_buffers[] = {NULL, keys};
    const void *weight_buffers[] = {NULL, weights};
    const struct ArrowArray key_array = {.length = 3, .offset = 1, .n_buffers = 2,
        .buffers = key_buffers, .release = batch_release};
    const struct ArrowArray weight_array = {.length = 3, .offset = 2, .n_buffers = 2,
        .buffers = weight_buffers, .release = batch_release};
    struct SimpleArrowFixedSpan fields[2];
    assert(simple_arrow_fixed_span(&key_array, 4, sizeof(keys), 0, &fields[0]) == 0);
    assert(simple_arrow_fixed_span(&weight_array, 2, sizeof(weights), 0, &fields[1]) == 0);
    const struct SimpleArrowFixedSpan root = {.length = 3};
    struct ArrowSchema key = {.format = "I", .name = "key", .release = schema_release};
    struct ArrowSchema weight = {.format = "e", .name = "weight", .release = schema_release};
    struct ArrowSchema *children[] = {&key, &weight};
    const struct ArrowSchema schema = {.format = "+s", .n_children = 2, .children = children};
    const int64_t size = simple_arrow_record_snapshot(&schema, &root, fields, 2, NULL, 0);
    uint8_t packet[256];
    memset(packet, 0xa5, sizeof(packet));
    assert(size == 111);
    assert(simple_arrow_record_snapshot(&schema, &root, fields, 2, packet, (size_t)size - 1) == size);
    for (size_t i = 0; i < sizeof(packet); ++i) {
        assert(packet[i] == 0xa5);
    }
    assert(simple_arrow_record_snapshot(&schema, &root, fields, 2, packet, sizeof(packet)) == size);
    assert(memcmp(packet, "ASC1", 4) == 0 && packet[8] == 3 && packet[12] == 2);
    assert(packet[35] == 4 && packet[47] == 1 && packet[51] == 4 && packet[55] == 1);
    assert(packet[size] == 0xa5);

    struct ArrowArray record_key = key_array;
    record_key.offset = 0;
    record_key.length = 4;
    struct ArrowArray record_weight = weight_array;
    record_weight.offset = 1;
    record_weight.length = 4;
    struct ArrowArray *record_children[] = {&record_key, &record_weight};
    const void *root_buffers[] = {NULL};
    const struct ArrowArray record = {.length = 3, .offset = 1, .n_buffers = 1,
        .n_children = 2, .buffers = root_buffers, .children = record_children};
    struct Probe record_probe = {.record_schema = &schema, .record_batch = &record};
    struct ArrowArrayStream stream = {.get_schema = schema_next, .get_next = batch_next,
        .release = stream_release, .private_data = &record_probe};
    struct ArrowSchema acquired_schema = {0};
    struct ArrowArray acquired_batch = {0};
    assert(simple_arrow_schema_acquire(&stream, &acquired_schema) == 0);
    assert(simple_arrow_batch_acquire(&stream, &acquired_batch) == 0);
    struct SimpleArrowBufferCapacity sizes[] = {{sizeof(keys), 0}, {sizeof(weights), 0}};
    const struct SimpleArrowBufferCapacity short_sizes[] = {{sizeof(keys) - 1, 0}, {sizeof(weights), 0}};
    check_stream_snapshot_next(schema, record, sizes, packet, size);
    check_stream_snapshot_next(schema, record, short_sizes, NULL, -ERANGE);
    uint8_t actual[256];
    memset(actual, 0x5a, sizeof(actual));
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 0, sizes, 2, NULL, 0) == size);
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 0, sizes, 2, actual, (size_t)size - 1) == size);
    assert(actual[0] == 0x5a && actual[size - 1] == 0x5a);
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 0, sizes, 2, actual, sizeof(actual)) == size);
    assert(memcmp(packet, actual, (size_t)size) == 0 && actual[size] == 0x5a);
    memcpy(packet, actual, (size_t)size);
    sizes[0].data_size = sizeof(keys) - 1;
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 0, sizes, 2, actual, sizeof(actual)) == -ERANGE);
    sizes[0].data_size = sizeof(keys);
    acquired_batch.n_children = 1;
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 0, sizes, 2, actual, sizeof(actual)) == -EINVAL);
    acquired_batch.n_children = 2;
    key.release = NULL;
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 0, sizes, 2, actual, sizeof(actual)) == -EINVAL);
    key.release = schema_release;
    record_key.length = 3;
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 0, sizes, 2, actual, sizeof(actual)) == -EINVAL);
    record_key.length = 4;
    record_key.offset = INT64_MAX;
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 0, sizes, 2, actual, sizeof(actual)) == -EINVAL);
    record_key.offset = INT64_MAX - 1;
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 0, sizes, 2, actual, sizeof(actual)) == -ERANGE);
    record_key.offset = 0;
    const uint8_t parent_bits = 0x0a;
    root_buffers[0] = &parent_bits;
    acquired_schema.flags = 2;
    acquired_batch.null_count = 1;
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 0, sizes, 2, actual, sizeof(actual)) == -ERANGE);
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 1, sizes, 2, actual, sizeof(actual)) == size + 1);
    assert(actual[16] == 1 && actual[20] == 1 && actual[24] == 1 && actual[28] == parent_bits);
    const uint8_t leaf_bits = 0x0e;
    key_buffers[0] = &leaf_bits;
    record_key.null_count = 1;
    sizes[0].validity_size = 1;
    assert(simple_arrow_array_snapshot(&acquired_schema, &acquired_batch, 1, sizes, 2, actual, sizeof(actual)) == size + 2);
    assert(actual[60] == 0xff && actual[63] == 0xff && actual[64] == 1 && actual[72] == leaf_bits);
    write_packet(masked_path, actual, (size_t)size + 2);
    simple_arrow_schema_release(&acquired_schema);
    simple_arrow_batch_release(&acquired_batch);
    assert(simple_arrow_batch_acquire(&stream, &acquired_batch) == 0 && !acquired_batch.release);
    simple_arrow_stream_release(&stream);
    assert(record_probe.schema_releases == 1 && record_probe.batch_releases == 1 && record_probe.stream_releases == 1);
    assert(!key.release && !weight.release && !record_key.release && !record_weight.release);
    assert(actual[28] == parent_bits);
    const struct ArrowSchema zero_fields_schema = {.format = "+s", .release = schema_release};
    const void *zero_fields_buffers[] = {NULL};
    const struct ArrowArray zero_fields_batch = {.length = 3, .n_buffers = 1,
        .buffers = zero_fields_buffers, .release = batch_release};
    assert(simple_arrow_array_snapshot(&zero_fields_schema, &zero_fields_batch, 0, NULL, 0, actual, sizeof(actual)) == 28);
    assert(actual[8] == 3 && actual[12] == 0);
    struct ArrowArray released_batch = zero_fields_batch;
    released_batch.release = NULL;
    assert(simple_arrow_array_snapshot(&zero_fields_schema, &released_batch, 0, NULL, 0, actual, sizeof(actual)) == -EINVAL);
    write_packet(packet_path, packet, (size_t)size);
    weight.format = "S";
    memset(packet, 0xa5, sizeof(packet));
    assert(simple_arrow_record_snapshot(&schema, &root, fields, 2, packet, sizeof(packet)) == -EINVAL);
    for (size_t i = 0; i < sizeof(packet); ++i) {
        assert(packet[i] == 0xa5);
    }
    const uint8_t bitmap = 0xa0;
    const struct ArrowSchema empty_schema = {.format = "+s"};
    const struct SimpleArrowFixedSpan empty_bad = {.validity = &bitmap, .validity_offset = 5};
    assert(simple_arrow_record_snapshot(&empty_schema, &empty_bad, NULL, 0, packet, sizeof(packet)) == -EINVAL);
    weight.format = "e";
    struct ArrowSchema nullable_schema = schema;
    nullable_schema.flags = 2;
    const struct SimpleArrowFixedSpan masked_root = {.length = 3, .null_count = 1,
        .validity = &bitmap, .validity_size = 1, .validity_offset = 5};
    assert(simple_arrow_record_snapshot(&nullable_schema, &masked_root, fields, 2, packet, sizeof(packet)) == size + 1);
    assert(packet[16] == 1 && packet[20] == 5 && packet[24] == 1 && packet[28] == bitmap);
}

int main(int argc, char **argv) {
    struct Probe probe = {0};
    struct ArrowArrayStream stream = {
        .get_schema = schema_next, .get_next = batch_next, .release = stream_release, .private_data = &probe,
    };
    struct ArrowSchema schema = {0};
    assert(simple_arrow_schema_acquire(&stream, &schema) == 0 && schema.format[0] == 'I');
    assert(simple_arrow_schema_acquire(&stream, &schema) == EINVAL && probe.schema_calls == 1);
    simple_arrow_schema_release(&schema);
    simple_arrow_schema_release(&schema);
    assert(probe.schema_releases == 1);
    probe.schema_error = EIO;
    assert(simple_arrow_schema_acquire(&stream, &schema) == EIO && !schema.release);
    assert(probe.schema_releases == 2);

    struct ArrowArray batch = {0};
    struct SimpleArrowFixedSpan span;
    assert(simple_arrow_batch_acquire(&stream, &batch) == 0 && batch.release);
    assert(simple_arrow_batch_acquire(&stream, &batch) == EINVAL && probe.batch_calls == 1);
    assert(simple_arrow_fixed_span(&batch, 4, sizeof(words), sizeof(validity), &span) == 0);
    assert(span.data == (const uint8_t *)&words[5] && span.data_size == 20);
    assert(span.validity == validity && span.validity_size == 2 && span.validity_offset == 5);
    assert(span.length == 5 && span.null_count == -1);
    assert(simple_arrow_fixed_span(&batch, 4, sizeof(words) - 1, sizeof(validity), &span) == ERANGE);
    assert(simple_arrow_fixed_span(&batch, 4, sizeof(words), 1, &span) == ERANGE);
    assert(simple_arrow_fixed_span(&batch, 3, sizeof(words), sizeof(validity), &span) == EINVAL);
    simple_arrow_batch_release(&batch);
    simple_arrow_batch_release(&batch);
    assert(probe.batch_releases == 1);
    assert(simple_arrow_batch_acquire(&stream, &batch) == 0 && !batch.release);
    probe.batch_error = EIO;
    assert(simple_arrow_batch_acquire(&stream, &batch) == EIO && !batch.release);
    assert(probe.batch_releases == 2);
    simple_arrow_stream_release(&stream);
    simple_arrow_stream_release(&stream);
    assert(probe.stream_releases == 1);
    assert(simple_arrow_batch_acquire(&stream, &batch) == EINVAL);
    assert(argc <= 3);
    check_record_snapshot(argc >= 2 ? argv[1] : NULL, argc == 3 ? argv[2] : NULL);
    puts("PASS Arrow C callbacks, leased Struct snapshot and partial rollback");
}
