/* ARM64 bare-metal RuntimeArray bindings for the VirtIO-MMIO queue owner. */
/* Simple [u8] uses tagged slots. Keep raw DMA clients on the packed ABI
 * and convert array slots directly during the existing queue copy. */
static RuntimeArray *arm64_net_array(RuntimeValue value)
{
    if (!IS_HEAP(value)) return 0;
    RuntimeArray *a = (RuntimeArray *)DECODE_PTR(value);
    if (!arm64_heap_contains(a, sizeof(*a)) || a->hdr.type != HEAP_ARRAY ||
        !_arm64_arr_has_items(a) || !a->len || a->len > a->cap) return 0;
#ifndef SIMPLEOS_ARM64_HOSTED_ARRAY_ABI
    if (!arm64_heap_contains(a->items, sizeof(RuntimeValue) * (size_t)a->len)) return 0;
#endif
    return a;
}

RuntimeValue rt_arm64_virtio_net_send_array(RuntimeValue frame)
{
    RuntimeArray *a = arm64_net_array(frame);
    if (!a) return -22;
    return arm64_net_send((RuntimeValue)(uintptr_t)a->items, a->len, a);
}

RuntimeValue rt_arm64_virtio_net_recv_array(RuntimeValue buffer)
{
    RuntimeArray *a = arm64_net_array(buffer);
    if (!a) return -22;
    return arm64_net_recv((RuntimeValue)(uintptr_t)a->items, a->len, a);
}
