#include "../../../src/runtime/providers/arrow/c_stream_bridge.h"

#include <errno.h>
#include <stdint.h>
#include <stdlib.h>

/* Independent producer declarations for the Arrow C interfaces. */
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

struct Source {
    struct SimpleArrowCProducerLease lease;
    struct ArrowArrayStream stream;
    struct ArrowSchema fields[2], *field_ptrs[2];
    struct ArrowArray leaves[2], *leaf_ptrs[2];
    const void *root_buffers[1], *key_buffers[2], *value_buffers[2];
    int64_t mode;
    int reads, released_batches, released_schemas, released_streams;
};

static const uint64_t doubles[2][3] = {
    {UINT64_C(0x8000000000000000), UINT64_C(0x7ff0000000000001), UINT64_C(0x7ff8000000001234)},
    {0, UINT64_C(0xdeadbeefbadc0ffe), UINT64_C(0xfff8000000004321)}
};
static const uint8_t key_validity = 5; /* rows 0 and 2 */
static const uint32_t keys[3] = {1, 4, 1};
static const uint16_t values[3] = {0x4000, 0x4400, 0x4200};
static int64_t last_releases;

static void release_schema(struct ArrowSchema *schema) {
    for (int64_t i = 0; i < schema->n_children; ++i) {
        struct ArrowSchema *child = schema->children[i];
        child->release(child);
    }
    if (schema->private_data) ++((struct Source *)schema->private_data)->released_schemas;
    schema->release = NULL;
}

static void release_batch(struct ArrowArray *batch) {
    for (int64_t i = 0; i < batch->n_children; ++i) {
        struct ArrowArray *child = batch->children[i];
        child->release(child);
    }
    if (batch->private_data) ++((struct Source *)batch->private_data)->released_batches;
    batch->release = NULL;
}

static void release_stream(struct ArrowArrayStream *stream) {
    ++((struct Source *)stream->private_data)->released_streams;
    stream->release = NULL;
}

static int get_schema(struct ArrowArrayStream *stream, struct ArrowSchema *out) {
    struct Source *source = stream->private_data;
    if (source->mode == 5) return EIO;
    source->fields[0] = (struct ArrowSchema){.format = source->mode >= 7 ? "g" : "I", .name = "key", .flags = source->mode >= 6 ? 2 : 0, .release = release_schema};
    source->fields[1] = (struct ArrowSchema){.format = "e", .name = "weight", .release = release_schema};
    for (size_t i = 0; i < 2; ++i) source->field_ptrs[i] = &source->fields[i];
    *out = (struct ArrowSchema){.format = "+s", .n_children = 2, .children = source->field_ptrs,
        .release = release_schema, .private_data = source};
    return source->mode == 4 ? EIO : 0;
}

static int get_next(struct ArrowArrayStream *stream, struct ArrowArray *out) {
    struct Source *source = stream->private_data;
    if (source->reads == 2) return 0;
    if (source->mode == 2 && source->reads == 1) source->fields[0].name = "changed";
    if (source->mode >= 7) source->key_buffers[1] = doubles[source->reads];
    ++source->reads;
    source->leaves[0] = (struct ArrowArray){.length = 3, .n_buffers = 2,
        .null_count = source->mode >= 6 ? 1 : 0, .buffers = source->key_buffers, .release = release_batch};
    source->leaves[1] = (struct ArrowArray){.length = 3, .n_buffers = 2,
        .buffers = source->value_buffers, .release = release_batch};
    for (size_t i = 0; i < 2; ++i) source->leaf_ptrs[i] = &source->leaves[i];
    *out = (struct ArrowArray){.length = 3, .n_buffers = 1, .n_children = 2,
        .buffers = source->root_buffers, .children = source->leaf_ptrs,
        .release = release_batch, .private_data = source};
    return source->mode == 3 ? EIO : 0;
}

static int32_t capacities(void *context, const struct ArrowArray *batch, size_t *root,
                          struct SimpleArrowBufferCapacity *children, size_t count) {
    struct Source *source = context;
    if (count != 2 || batch->children != source->leaf_ptrs) return EINVAL;
    *root = 0;
    children[0] = (struct SimpleArrowBufferCapacity){.data_size = source->mode == 8 ? 23 : source->mode == 7 ? sizeof(doubles[0]) : source->mode == 1 ? 4 : sizeof(keys),
        .validity_size = source->mode >= 6 ? sizeof(key_validity) : 0};
    children[1] = (struct SimpleArrowBufferCapacity){.data_size = sizeof(values)};
    return 0;
}

static void release_storage(void *context) {
    struct Source *source = context;
    last_releases = 100 * source->released_streams + 10 * source->released_schemas + source->released_batches;
    free(source);
}

int64_t rt_fixture_arrow_c_packet_lease(int64_t mode) {
    struct Source *source = calloc(1, sizeof(*source));
    if (!source) return 0;
    source->mode = mode;
    source->key_buffers[0] = mode >= 6 ? &key_validity : NULL;
    source->key_buffers[1] = keys;
    source->value_buffers[1] = values;
    source->stream = (struct ArrowArrayStream){.get_schema = get_schema, .get_next = get_next,
        .release = release_stream, .private_data = source};
    source->lease = (struct SimpleArrowCProducerLease){.stream = &source->stream,
        .capacities = capacities, .context = source, .release_storage = release_storage};
    last_releases = 0;
    return (int64_t)(uintptr_t)&source->lease;
}

int64_t rt_fixture_arrow_c_packet_acquisition_releases(int64_t address) {
    const struct SimpleArrowCProducerLease *lease = (const void *)(uintptr_t)address;
    const struct Source *source = lease->context;
    return 100 * source->released_streams + 10 * source->released_schemas + source->released_batches;
}

void rt_fixture_arrow_c_packet_discard(int64_t address) {
    const struct SimpleArrowCProducerLease *lease = (const void *)(uintptr_t)address;
    simple_arrow_stream_release(lease->stream);
    lease->release_storage(lease->context);
}

int64_t rt_fixture_arrow_c_packet_releases(void) { return last_releases; }
