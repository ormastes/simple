#include "baremetal_stubs.c"

static int accept_connection(int listener)
{
    int fd;
    do { fd = DECODE_INT(rt_net_accept(listener)); } while (fd == -11);
    return fd;
}

static int echo_line(int fd, int append_lf)
{
    RuntimeValue msg = rt_net_recv_version_text(fd);
    RuntimeString *line = (RuntimeString *)DECODE_PTR(msg);
    if (!line || !line->len || line->len > 255U) {
        uart_puts("TCP receive failure\n");
        return 0;
    }
    if (append_lf) {
        char response[256];
        for (unsigned i = 0; i < line->len; i++) response[i] = line->data[i];
        response[line->len] = '\n';
        int rc = rv_tcp_send_segment(fd, RV_TCP_ACK | RV_TCP_PSH, response, line->len + 1U);
        if (rc) uart_puts(rc == -11 ? "TCP TX queue full\n" : "TCP send failure\n");
        return rc == 0;
    } else {
        return rv_tcp_send_segment(fd, RV_TCP_ACK | RV_TCP_PSH, line->data, line->len) == 0;
    }
}

// Two peers may reuse a source port. Only a queued peer belongs to the app.
static int check_admission(void)
{
    struct rv_tcp_socket *listener = &g_rv_sockets[0];
    listener->in_use = 1;
    listener->state = RV_TCP_LISTEN;
    listener->local_port = 2222;
    for (int i = 1; i <= 2; i++) {
        struct rv_tcp_socket *peer = &g_rv_sockets[i];
        peer->in_use = 1;
        peer->state = RV_TCP_SYN_RECEIVED;
        peer->local_port = 2222;
        peer->remote_port = 3000;
        peer->remote_ip[3] = i;
        if (rv_tcp_find_peer(2222, 3000, peer->remote_ip) != i) return 0;
    }
    if (!rv_tcp_admit(2) || listener->aq_count != 1 || listener->accept_queue[0] != 2)
        return 0;
    listener->aq_count = RV_TCP_ACCEPT_QUEUE;
    if (rv_tcp_admit(1) || g_rv_sockets[1].in_use) return 0;
    rv_memzero(g_rv_sockets, sizeof(g_rv_sockets));
    return 1;
}

#ifdef RV64_TEST_RX_LOSS
// Retire exactly one used descriptor without passing it to TCP. Keep the
// buffer out of the available queue until the VM exits so it remains a
// stable record of the missing line while the normal driver receives retries.
static int check_rx_loss(int listener)
{
    int fd = accept_connection(listener);
    if (fd < 0) return 1;
    uart_puts("TCP drop ready\n");
    while (g_rv_vnet.rx_last_used == g_rv_vnet.rx_used->idx) rv_fence();
    rv_fence();
    uint16_t slot = g_rv_vnet.rx_last_used++ % g_rv_vnet.rx_qsize;
    uint32_t id = g_rv_vnet.rx_used->ring[slot].id;
    uint32_t len = g_rv_vnet.rx_used->ring[slot].len;
    if (id >= g_rv_vnet.rx_qsize || len > RV_VNET_BUF_SIZE ||
        len < RV_VNET_HDR_SIZE + RV_ETH_HLEN + 40U + 65U) return 1;
    const unsigned char *line = g_vnet_rx_bufs + id * RV_VNET_BUF_SIZE + len - 65U;
    if (line[64] != '\n') return 1;
    uart_puts("TCP RX dropped\n");
    // The host enforces a wall-clock deadline for the peer retransmission.
    while (rv_tcp_rx_available(fd) < 65 && !g_rv_sockets[fd].peer_fin)
        rv_vnet_poll();
    RuntimeValue msg = rt_net_recv_version_text(fd);
    RuntimeString *s = (RuntimeString *)DECODE_PTR(msg);
    if (!s || s->len != 64 || __builtin_memcmp(s->data, line, 64) ||
        rv_tcp_rx_available(fd)) return 1;
    if (rv_tcp_send_segment(fd, RV_TCP_ACK | RV_TCP_PSH, s->data, 64)) return 1;
    if (DECODE_INT(rt_net_close(fd))) return 1;
    uart_puts("TCP RX recovered\n");
    for (;;) rv_vnet_poll();
}
#endif

RuntimeValue spl_start(void)
{
    if (rt_net_init() != 0) return 1;
    if (g_rv_vnet.version == 2U) uart_puts("MMIO v2\n");
    else uart_puts("MMIO v1\n");
    if (!check_admission()) return 1;
    uart_puts("TCP admission OK\n");
    int listener = DECODE_INT(rt_net_socket(6));
    if (listener < 0 || DECODE_INT(rt_net_bind(listener, 2222)) ||
        DECODE_INT(rt_net_listen(listener, 2))) return 1;
    uart_puts("TCP ready\n");
#ifdef RV64_TEST_RX_LOSS
    return check_rx_loss(listener);
#elif defined(RV64_TEST_SOAK)
    // At least 65536 echo descriptors force a 16-bit VirtIO index wrap.
    for (int stream = 0; stream < 17; stream++) {
        int fd = accept_connection(listener);
        if (fd < 0) return 1;
        int lines = stream == 0 ? 32768 : 2048;
        for (int i = 0; i < lines; i++) {
            if (!echo_line(fd, 1)) {
                uart_puts("TCP soak failure\n");
                return 1;
            }
        }
        if (DECODE_INT(rt_net_close(fd))) return 1;
    }
    uart_puts("TCP soak done\n");
    for (;;) rv_vnet_poll();
#endif
    int first = accept_connection(listener);
    int second = accept_connection(listener);
    if (first < 0 || second < 0 || first == second) return 1;
    if (!echo_line(second, 1) || !echo_line(first, 1)) return 1;
    if (DECODE_INT(rt_net_close(second)) || DECODE_INT(rt_net_close(first))) return 1;
    int burst_fd = accept_connection(listener);
    if (burst_fd < 0) return 1;
    for (int i = 0; i < 64; i++) {
        if (!echo_line(burst_fd, 1)) return 1;
    }
    if (DECODE_INT(rt_net_close(burst_fd))) return 1;
    uart_puts("TCP burst done\n");

    for (int i = 0; i < 12; i++) {
        int fd = accept_connection(listener);
        if (fd < 0 || !echo_line(fd, 0)) return 1;
        if (DECODE_INT(rt_net_close(fd))) return 1;
    }
    uart_puts("TCP done\n");
    for (;;) rv_vnet_poll();
}
