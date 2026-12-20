// Shared by the monolithic and split RV64 boot runtimes.
static uint32_t rv_tcp_rx_available(int sid)
{
    struct rv_tcp_socket *s = &g_rv_sockets[sid];
    return (s->rx_head >= s->rx_tail) ? (s->rx_head - s->rx_tail) : (RV_TCP_RXBUF_SIZE - s->rx_tail + s->rx_head);
}

static uint16_t rv_tcp_rx_window(int sid)
{
    // One slot distinguishes a full ring from an empty one.
    return (uint16_t)(RV_TCP_RXBUF_SIZE - 1U - rv_tcp_rx_available(sid));
}

static int rv_vnet_poll(void);

// RV64 QEMU virt exposes a 10 MHz timebase. Only poll and application
// paths service this clock. The RX callback never recursively polls.
static uint64_t rv_tcp_ticks(void)
{
    uint64_t ticks;
    __asm__ volatile("rdtime %0" : "=r"(ticks));
    return ticks;
}

#ifndef RV_TCP_ENQUEUE
#define RV_TCP_ENQUEUE rv_vnet_send_frame
#endif

static int rv_tcp_emit(int sid, uint32_t seq, uint8_t flags, const void *data, uint16_t data_len)
{
    struct rv_tcp_socket *s = &g_rv_sockets[sid];
    unsigned char pkt[1500];
    if (data_len > sizeof(pkt) - RV_ETH_HLEN - 40U || (data_len && !data)) return -90;
    uint16_t tcp_len = (uint16_t)(20U + data_len);
    uint16_t ip_len = (uint16_t)(20U + tcp_len);
    struct rv_eth_hdr *eth = (struct rv_eth_hdr *)pkt;
    struct rv_ipv4_hdr *ip = (struct rv_ipv4_hdr *)(pkt + RV_ETH_HLEN);
    struct rv_tcp_hdr *tcp = (struct rv_tcp_hdr *)(pkt + RV_ETH_HLEN + 20U);
    __builtin_memcpy(eth->dst, s->remote_mac, 6);
    __builtin_memcpy(eth->src, g_rv_vnet.mac, 6);
    eth->ethertype = rv_net_htons(RV_ETH_P_IP);
    ip->ver_ihl = 0x45U;
    ip->tos = 0;
    ip->total_len = rv_net_htons(ip_len);
    ip->id = rv_net_htons((uint16_t)g_rv_tcp_isn);
    ip->frag_off = 0;
    ip->ttl = 64;
    ip->protocol = RV_IP_PROTO_TCP;
    ip->checksum = 0;
    __builtin_memcpy(ip->src_ip, g_rv_vnet.our_ip, 4);
    __builtin_memcpy(ip->dst_ip, s->remote_ip, 4);
    ip->checksum = rv_inet_checksum(ip, 20U);
    tcp->src_port = rv_net_htons(s->local_port);
    tcp->dst_port = rv_net_htons(s->remote_port);
    tcp->seq_num = rv_net_htonl(seq);
    tcp->ack_num = rv_net_htonl(s->rcv_nxt);
    tcp->data_off = 0x50U;
    tcp->flags = flags;
    uint16_t window = rv_tcp_rx_window(sid);
    tcp->window = rv_net_htons(window);
    tcp->checksum = 0;
    tcp->urgent = 0;
    if (data_len > 0 && data) __builtin_memcpy(pkt + RV_ETH_HLEN + 40U, data, data_len);
    tcp->checksum = rv_tcp_checksum(g_rv_vnet.our_ip, s->remote_ip, tcp, tcp_len);
    // Reclaim TX descriptors without recursively polling RX.
    uint64_t start = 0;
    for (;;) {
        int rc = RV_TCP_ENQUEUE(pkt, (uint16_t)(RV_ETH_HLEN + ip_len));
        if (!rc) break;
        // Bound queue pressure separately from peer ACK timeouts.
        if (rc != -11) return rc;
        if (!start) start = rv_tcp_ticks();
        if (rv_tcp_ticks() - start >= 200000ULL) return rc;
        rv_vnet_delay();
    }
    s->rcv_wnd = window;
    return 0;
}

// Acknowledge only a prefix of outstanding sequence space, including
// wrap through zero. Duplicate ACKs may reopen a closed receive window.
static void rv_tcp_ack(struct rv_tcp_socket *s, uint32_t ack, uint16_t window)
{
    uint32_t advance = ack - s->snd_una;
    if (advance > s->snd_nxt - s->snd_una) return;
    s->peer_window = window;
    if (!advance) return;
    s->snd_una = ack;
    s->retries = 0;
    if (ack != s->snd_nxt) s->retry_at = rv_tcp_ticks() + 10000000ULL;
}

static void rv_tcp_retry_due(void)
{
    uint64_t now = rv_tcp_ticks();
    for (int sid = 0; sid < RV_MAX_SOCKETS; sid++) {
        struct rv_tcp_socket *s = &g_rv_sockets[sid];
        if (!s->in_use || s->state != RV_TCP_ESTABLISHED || s->tx_error ||
            s->snd_nxt == s->snd_una || now < s->retry_at) continue;
        if (s->retries == 2) {
            s->tx_error = -110;
            continue;
        }
        uint32_t at = s->snd_una % sizeof(s->unacked);
        uint32_t len = s->snd_nxt - s->snd_una;
        if (len > sizeof(s->unacked) - at) len = sizeof(s->unacked) - at;
        if (len > 1200U) len = 1200U;
        if (len > s->peer_window) len = s->peer_window ? s->peer_window : 1U;
        // FIN is sent only after all payload bytes have been acknowledged.
        int rc = s->fin_sent
            ? rv_tcp_emit(sid, s->snd_una, RV_TCP_FIN | RV_TCP_ACK, NULL, 0)
            : rv_tcp_emit(sid, s->snd_una, RV_TCP_PSH | RV_TCP_ACK, s->unacked + at, len);
        if (rc) { s->tx_error = rc; continue; }
        s->retries++;
        s->retry_at = now + (10000000ULL << s->retries);
    }
}

static int rv_tcp_wait(int sid, uint16_t needed)
{
    struct rv_tcp_socket *s = &g_rv_sockets[sid];
    uint64_t start = 0;
    for (;;) {
        if (s->tx_error) return s->tx_error;
        uint32_t pending = s->snd_nxt - s->snd_una;
        if (!needed && !pending) return 0;
        if (needed && pending < sizeof(s->unacked) &&
            pending < s->peer_window) {
            uint32_t limit = s->peer_window;
            if (limit > sizeof(s->unacked)) limit = sizeof(s->unacked);
            return limit - pending;
        }
        if (!start) start = rv_tcp_ticks();
        // One tracked byte probes an idle peer after a lost window update.
        if (needed && !pending && rv_tcp_ticks() - start >= 10000000ULL) return 1;
        if (rv_tcp_ticks() - start >= 80000000ULL) return -110;
        rv_vnet_poll();
        rv_vnet_delay();
    }
}

static int rv_tcp_submit(int sid, uint8_t flags, const void *data, uint16_t data_len)
{
    struct rv_tcp_socket *s = &g_rv_sockets[sid];
    int rc = rv_tcp_emit(sid, s->snd_nxt, flags, data, data_len);
    if (rc) return rc;
    if (data_len || (flags & RV_TCP_FIN)) {
        if (s->snd_nxt == s->snd_una) {
            s->retries = 0;
            s->retry_at = rv_tcp_ticks() + 10000000ULL;
        }
        if (data_len) {
            size_t at = s->snd_nxt % sizeof(s->unacked);
            size_t first = sizeof(s->unacked) - at;
            if (first > data_len) first = data_len;
            __builtin_memcpy(s->unacked + at, data, first);
            if (first < data_len)
                __builtin_memcpy(s->unacked, (const uint8_t *)data + first, data_len - first);
        }
        if (flags & RV_TCP_FIN) s->fin_sent = 1;
    }
    s->snd_nxt += data_len;
    if ((flags & (RV_TCP_SYN | RV_TCP_FIN)) != 0U) s->snd_nxt++;
    return 0;
}

static int rv_tcp_send_segment(int sid, uint8_t flags, const void *data, uint16_t data_len)
{
    if (!data_len) return rv_tcp_submit(sid, flags, NULL, 0);
    if (!data) return -90;
    const uint8_t *bytes = data;
    while (data_len) {
        int room = rv_tcp_wait(sid, 1);
        if (room < 0) return room;
        uint16_t chunk = data_len > 1200U ? 1200U : data_len;
        if (chunk > room) chunk = (uint16_t)room;
        int rc = rv_tcp_submit(sid, flags, bytes, chunk);
        if (rc) return rc;
        bytes += chunk;
        data_len -= chunk;
    }
    return 0;
}

static int rv_tcp_finish(int sid)
{
    int rc = rv_tcp_wait(sid, 0);
    if (rc) return rc;
    rc = rv_tcp_send_segment(sid, RV_TCP_FIN | RV_TCP_ACK, NULL, 0);
    return rc ? rc : rv_tcp_wait(sid, 0);
}

static int rv_tcp_find_peer(uint16_t dst_port, uint16_t src_port, const uint8_t *remote_ip)
{
    for (int i = 0; i < RV_MAX_SOCKETS; i++) {
        if (!g_rv_sockets[i].in_use) continue;
        if (g_rv_sockets[i].state >= RV_TCP_SYN_RECEIVED &&
            g_rv_sockets[i].local_port == dst_port &&
            g_rv_sockets[i].remote_port == src_port &&
            __builtin_memcmp(g_rv_sockets[i].remote_ip, remote_ip, 4) == 0) {
            return i;
        }
    }
    return -1;
}

static int rv_tcp_admit(int sid)
{
    struct rv_tcp_socket *s = &g_rv_sockets[sid];
    for (int i = 0; i < RV_MAX_SOCKETS; i++) {
        struct rv_tcp_socket *ls = &g_rv_sockets[i];
        if (!ls->in_use || ls->state != RV_TCP_LISTEN || ls->local_port != s->local_port)
            continue;
        if (ls->aq_count >= RV_TCP_ACCEPT_QUEUE) break;
        ls->accept_queue[ls->aq_tail] = sid;
        ls->aq_tail = (ls->aq_tail + 1) % RV_TCP_ACCEPT_QUEUE;
        ls->aq_count++;
        s->state = RV_TCP_ESTABLISHED;
        return 1;
    }
    s->in_use = 0;
    return 0;
}

static void rv_tcp_handle_segment(const unsigned char *frame, uint16_t frame_len)
{
    if (frame_len < RV_ETH_HLEN + 40U) return;
    const struct rv_eth_hdr *eth = (const struct rv_eth_hdr *)frame;
    const struct rv_ipv4_hdr *ip = (const struct rv_ipv4_hdr *)(frame + RV_ETH_HLEN);
    uint16_t ip_hlen = (uint16_t)(ip->ver_ihl & 0x0FU) * 4U;
    uint16_t ip_total = rv_net_ntohs(ip->total_len);
    if (ip_hlen < 20U || ip_total < ip_hlen + 20U ||
        ip_total > frame_len - RV_ETH_HLEN) return;
    const struct rv_tcp_hdr *tcp = (const struct rv_tcp_hdr *)(frame + RV_ETH_HLEN + ip_hlen);
    uint16_t tcp_hlen = (uint16_t)(tcp->data_off >> 4) * 4U;
    if (tcp_hlen < 20U || tcp_hlen > ip_total - ip_hlen) return;
    uint16_t data_len = ip_total - ip_hlen - tcp_hlen;
    const unsigned char *data = frame + RV_ETH_HLEN + ip_hlen + tcp_hlen;
    uint16_t dst_port = rv_net_ntohs(tcp->dst_port);
    uint16_t src_port = rv_net_ntohs(tcp->src_port);
    uint32_t seq = rv_net_ntohl(tcp->seq_num);
    uint32_t ack = rv_net_ntohl(tcp->ack_num);
    uint8_t flags = tcp->flags;
    int sid = rv_tcp_find_peer(dst_port, src_port, ip->src_ip);
    int listen_sid = -1;
    if (sid < 0 && (flags & RV_TCP_SYN) != 0U) {
        for (int i = 0; i < RV_MAX_SOCKETS; i++) {
            if (g_rv_sockets[i].in_use &&
                g_rv_sockets[i].state == RV_TCP_LISTEN &&
                g_rv_sockets[i].local_port == dst_port) {
                listen_sid = i;
                break;
            }
        }
    }
    if (listen_sid >= 0 && (flags & RV_TCP_SYN) != 0U && (flags & RV_TCP_ACK) == 0U) {
        int new_sid = -1;
        for (int i = 0; i < RV_MAX_SOCKETS; i++) {
            if (!g_rv_sockets[i].in_use) {
                new_sid = i;
                break;
            }
        }
        if (new_sid < 0) return;
        rv_memzero(&g_rv_sockets[new_sid], sizeof(g_rv_sockets[new_sid]));
        g_rv_sockets[new_sid].in_use = 1;
        g_rv_sockets[new_sid].state = RV_TCP_SYN_RECEIVED;
        g_rv_sockets[new_sid].local_port = dst_port;
        g_rv_sockets[new_sid].remote_port = src_port;
        g_rv_sockets[new_sid].snd_nxt = g_rv_tcp_isn++;
        g_rv_sockets[new_sid].snd_una = g_rv_sockets[new_sid].snd_nxt;
        g_rv_sockets[new_sid].rcv_nxt = seq + 1U;
        g_rv_sockets[new_sid].rcv_wnd = RV_TCP_RXBUF_SIZE;
        __builtin_memcpy(g_rv_sockets[new_sid].remote_ip, ip->src_ip, 4);
        __builtin_memcpy(g_rv_sockets[new_sid].remote_mac, eth->src, 6);
        if (rv_tcp_send_segment(new_sid, RV_TCP_SYN | RV_TCP_ACK, NULL, 0))
            g_rv_sockets[new_sid].in_use = 0;
        return;
    }
    if (sid < 0) return;
    struct rv_tcp_socket *s = &g_rv_sockets[sid];
    if (s->state == RV_TCP_SYN_RECEIVED && (flags & RV_TCP_ACK) != 0U) {
        if (ack != s->snd_nxt || seq != s->rcv_nxt) return;
        if (!rv_tcp_admit(sid)) return;
        // The final handshake ACK can also carry the first payload.
    }
    if (s->state != RV_TCP_ESTABLISHED) return;
    if (flags & RV_TCP_ACK) rv_tcp_ack(s, ack, rv_net_ntohs(tcp->window));
    if (!data_len && !(flags & RV_TCP_FIN)) return;

    // Unsigned subtraction handles sequence wrap. Skip previously received
    // bytes, and leave gaps for the sender to retransmit.
    if (s->peer_fin) {
        rv_tcp_send_segment(sid, RV_TCP_ACK, NULL, 0);
        return;
    }
    uint32_t offset = s->rcv_nxt - seq;
    uint16_t room = rv_tcp_rx_window(sid);
    while (offset < data_len && room) {
        s->rxbuf[s->rx_head] = data[offset++];
        s->rx_head = (s->rx_head + 1U) % RV_TCP_RXBUF_SIZE;
        s->rcv_nxt++;
        room--;
    }
    if ((flags & RV_TCP_FIN) && offset == data_len) {
        // Retain queued input and the local write side until rt_net_close.
        s->rcv_nxt++;
        s->peer_fin = 1;
    }
    rv_tcp_send_segment(sid, RV_TCP_ACK, NULL, 0);
}
