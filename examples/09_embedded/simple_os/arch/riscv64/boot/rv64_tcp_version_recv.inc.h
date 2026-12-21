// Shared line reader for the two RV64 boot TCP runtimes.
RuntimeValue rt_net_recv_version_text(int64_t sock_fd)
{
    if (sock_fd < 0 || sock_fd >= RV_MAX_SOCKETS || !g_rv_sockets[sock_fd].in_use)
        return rt_string_from_cstr("");

    struct rv_tcp_socket *s = &g_rv_sockets[sock_fd];
    char line[256];
    uint32_t copied = 0;
    int pending_cr = 0;
    // The absolute poll budget covers the complete line, including fragments.
    for (int polls = 0; ; polls++) {
        while (s->rx_tail != s->rx_head) {
            uint8_t byte = s->rxbuf[s->rx_tail];
            s->rx_tail = (s->rx_tail + 1U) % RV_TCP_RXBUF_SIZE;
            // Publish newly available space even for receive-only callers.
            if (s->state == RV_TCP_ESTABLISHED &&
                rv_tcp_rx_window(sock_fd) >= s->rcv_wnd + RV_TCP_RXBUF_SIZE / 2U)
                rv_tcp_send_segment(sock_fd, RV_TCP_ACK, NULL, 0);
            // A failed read consumed a prefix. Never promote its suffix to a
            // fresh version line, even if the delimiter arrives in a later call.
            if (s->discard_version_tail) {
                if (byte == '\n') s->discard_version_tail = 0;
                continue;
            }
            if (byte == '\n') {
                line[copied] = 0;
                return rt_string_from_cstr(line);
            }
            // Only a CR immediately before LF is part of the delimiter.
            // Never join fragments on either side of an embedded CR.
            if (!pending_cr && byte == '\r') {
                pending_cr = 1;
                continue;
            }
            if (pending_cr || byte == 0 || copied + 1U == sizeof(line)) {
                s->discard_version_tail = 1;
                return rt_string_from_cstr("");
            }
            line[copied++] = (char)byte;
        }
        if (s->state != RV_TCP_ESTABLISHED || s->peer_fin || polls == 50000) break;
        rv_vnet_poll();
        rv_vnet_delay();
    }
    if (copied || pending_cr) s->discard_version_tail = 1;
    return rt_string_from_cstr("");
}
