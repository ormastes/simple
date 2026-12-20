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
    if (!line || !line->len || line->len > 255U) return 0;
    if (append_lf) {
        char response[256];
        for (unsigned i = 0; i < line->len; i++) response[i] = line->data[i];
        response[line->len] = '\n';
        return rv_tcp_send_segment(fd, RV_TCP_ACK | RV_TCP_PSH, response, line->len + 1U) == 0;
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
