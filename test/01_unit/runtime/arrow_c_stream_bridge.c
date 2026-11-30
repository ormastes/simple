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
    int schema_error, batch_error;
};
static uint32_t words[10] = { 0, 1, 2, 3, 4, 7, 200, 300, UINT32_MAX, 7 };
static uint8_t validity[2] = { 0xa0, 0x03 };
static const void *buffers[] = { validity, words };

static void schema_release(struct ArrowSchema *schema) {
    struct Probe *probe = schema->private_data;
    ++probe->schema_releases;
    schema->release = NULL;
}
static void batch_release(struct ArrowArray *batch) {
    struct Probe *probe = batch->private_data;
    ++probe->batch_releases;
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
    return probe->batch_error;
}

static void check_record_snapshot(const char *packet_path) {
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
    struct ArrowSchema key = {.format = "I", .name = "key"};
    struct ArrowSchema weight = {.format = "e", .name = "weight"};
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
    if (packet_path) {
        FILE *file = fopen(packet_path, "wb");
        assert(file && fwrite(packet, 1, (size_t)size, file) == (size_t)size);
        assert(fclose(file) == 0);
    }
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
    assert(simple_arrow_fixed_span(&batch, 8, sizeof(words), sizeof(validity), &span) == EINVAL);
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
    assert(argc <= 2);
    check_record_snapshot(argc == 2 ? argv[1] : NULL);
    puts("PASS Arrow C callbacks, bounded record snapshot and partial rollback");
}
