#ifndef SIMPLE_ARROW_C_STREAM_BRIDGE_H
#define SIMPLE_ARROW_C_STREAM_BRIDGE_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct ArrowSchema;
struct ArrowArray;
struct ArrowArrayStream;

struct SimpleArrowFixedSpan {
    const uint8_t *data;
    size_t data_size;
    const uint8_t *validity;
    size_t validity_size;
    unsigned validity_offset;
    int64_t length;
    int64_t null_count;
};

struct SimpleArrowBufferCapacity {
    size_t data_size;
    size_t validity_size;
};

/*
 * The caller serializes access to a live, trusted producer. Output Arrow
 * objects must be initialized with release=NULL. A zero status transfers the
 * callback's release obligation. For next, a NULL release on success is EOF.
 * A failing producer's partially initialized object is released here.
 */
int32_t simple_arrow_schema_acquire(struct ArrowArrayStream *stream,
                                    struct ArrowSchema *out);
int32_t simple_arrow_batch_acquire(struct ArrowArrayStream *stream,
                                   struct ArrowArray *out);
void simple_arrow_schema_release(struct ArrowSchema *schema);
void simple_arrow_batch_release(struct ArrowArray *batch);
void simple_arrow_stream_release(struct ArrowArrayStream *stream);

/*
 * Narrow a CPU primitive leaf to its logical slice. The byte capacities
 * have to come from the authenticated producer allocation, since Arrow's
 * C structs supply pointers without capacities. The returned ranges are
 * borrowed only until the root batch's release; copy them before publishing.
 */
int32_t simple_arrow_fixed_span(const struct ArrowArray *leaf, size_t width,
                               size_t data_capacity, size_t validity_capacity,
                               struct SimpleArrowFixedSpan *out);

/*
 * Encode a leased, normalized Struct of little-endian uint32/float16 leaves
 * to an owned Simple Arrow snapshot. Root carries validity only. Field names and
 * spans remain live, immutable and disjoint from output through this call.
 * Return the required byte count, or -errno. A short output may be retried while
 * the producer is still leased.
 */
int64_t simple_arrow_record_snapshot(const struct ArrowSchema *schema,
                                     const struct SimpleArrowFixedSpan *root,
                                     const struct SimpleArrowFixedSpan *fields,
                                     size_t n_fields, uint8_t *output, size_t capacity);

/*
 * Copy a live CPU Arrow Struct from the stream into a Simple packet. Buffer
 * capacities describe the producer's original buffers in schema order. The
 * root row offset applies within each child, in addition to its leaf offset.
 * Schema, batch, capacities, and buffers stay leased, immutable, and disjoint
 * from output for this call. Caller owns their release obligations. Return the
 * required packet size or -errno.
 */
int64_t simple_arrow_array_snapshot(const struct ArrowSchema *schema,
                                    const struct ArrowArray *batch,
                                    size_t root_validity_capacity,
                                    const struct SimpleArrowBufferCapacity *children,
                                    size_t n_children, uint8_t *output, size_t capacity);

typedef int32_t (*SimpleArrowBatchCapacities)(void *context, const struct ArrowArray *batch,
    size_t *root_validity_size, struct SimpleArrowBufferCapacity *children, size_t n_children);

/*
 * Pull one batch through an already acquired schema from this stream. The
 * trusted capacity callback describes the acquired batch's original buffers
 * in schema order. The caller serializes reads and retains schema and stream
 * ownership. The batch is released before this call returns on every path.
 * With an initially NULL output, return the owned packet byte count, zero at
 * EOF, or -errno on failure. Release a packet with the paired free function.
 */
int64_t simple_arrow_stream_snapshot_next(struct ArrowArrayStream *stream,
                                          const struct ArrowSchema *schema,
                                          SimpleArrowBatchCapacities capacities,
                                          void *context, uint8_t **output);
void simple_arrow_stream_snapshot_free(uint8_t *packet);

/*
 * The trusted connector keeps the stream, callback code and storage alive
 * until release_storage. A successful open transfers the stream's release
 * obligation and the storage lease. On failure the caller still owns both.
 * The descriptor itself may be discarded after open.
 */
struct SimpleArrowCProducerLease {
    struct ArrowArrayStream *stream;
    SimpleArrowBatchCapacities capacities;
    void *context;
    void (*release_storage)(void *context);
};

/* Optional Arrow connector ABI, linked only by native Arrow consumers. Open
 * returns a positive cursor handle on success or zero on failure. The caller
 * closes the handle exactly once. Next writes an owned packet address to an
 * i64 slot on success and zero on error or EOF. */
int64_t simple_arrow_packet_cursor_open_v1(int64_t lease_address);
int64_t simple_arrow_packet_cursor_next_v1(int64_t handle, int64_t packet_slot_address);
void simple_arrow_packet_cursor_free_v1(int64_t packet_address);
void simple_arrow_packet_cursor_close_v1(int64_t handle);

#ifdef __cplusplus
}
#endif

#endif
