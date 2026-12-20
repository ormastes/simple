// Keep a bounded staging buffer. The socket owns bytes until ACK.
int64_t rt_net_send_bytes(int64_t fd, RuntimeValue data_rv)
{
    if (fd < 0 || fd >= RV_MAX_SOCKETS || !g_rv_sockets[fd].in_use ||
        g_rv_sockets[fd].state != RV_TCP_ESTABLISHED) return ENCODE_INT(-9);
    if (!IS_HEAP(data_rv)) return ENCODE_INT(-22);
    RuntimeArray *arr = (RuntimeArray *)DECODE_PTR(data_rv);
    if (!arr || arr->hdr.type != HEAP_ARRAY) return ENCODE_INT(-22);
    RuntimeValue *items = runtime_array_items(arr);
    uint8_t buf[1200];
    uint64_t sent = 0;
    while (sent < arr->len) {
        int room = rv_tcp_wait(fd, 1);
        if (room < 0) return ENCODE_INT(sent ? (int64_t)sent : room);
        uint64_t chunk = arr->len - sent;
        if (chunk > sizeof(buf)) chunk = sizeof(buf);
        if (chunk > (uint64_t)room) chunk = (uint64_t)room;
        for (uint64_t i = 0; i < chunk; i++)
            buf[i] = (uint8_t)DECODE_INT(items[sent + i]);
        int rc = rv_tcp_submit(fd, RV_TCP_ACK | RV_TCP_PSH, buf, (uint16_t)chunk);
        if (rc) return ENCODE_INT(sent ? (int64_t)sent : rc);
        sent += chunk;
    }
    return ENCODE_INT((int64_t)sent);
}
