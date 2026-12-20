#ifdef RV64_TEST_TX_LOSS
#include <stdint.h>
static int tx_loss_enqueue(const void *frame, uint16_t len);
#define RV_TCP_ENQUEUE(frame, len) tx_loss_enqueue((frame), (len))
#endif
#ifdef RV64_TEST_TX_WINDOW
#include <stdint.h>
static int window_enqueue(const void *, uint16_t);
#define RV_TCP_ENQUEUE window_enqueue
#endif
#include "baremetal_stubs.c"

#ifdef RV64_TEST_TX_WINDOW
static unsigned window_trial, first_length;
static uint64_t pressure_start;
static int window_enqueue(const void *frame, uint16_t len)
{
    const struct rv_tcp_hdr *tcp = (const struct rv_tcp_hdr *)
        ((const uint8_t *)frame + RV_ETH_HLEN + 20U);
    if ((tcp->flags & RV_TCP_PSH) && !first_length) {
        if (!pressure_start) pressure_start = rv_tcp_ticks();
        if (rv_tcp_ticks() - pressure_start < 50000U) return -11;
        first_length = len - RV_ETH_HLEN - 40U;
    }
    return rv_vnet_send_frame(frame, len);
}
#endif

static int accept_connection(int listener)
{
    int fd;
    do { fd = DECODE_INT(rt_net_accept(listener)); } while (fd == -11);
    return fd;
}

#if defined(RV64_TEST_LINE_FRAMING) || defined(RV64_TEST_LINE_BOUNDARIES)
static int version_record(int fd, unsigned length, char expected)
{
    RuntimeValue msg = rt_net_recv_version_text(fd);
    RuntimeString *line = (RuntimeString *)DECODE_PTR(msg);
    if (!line || line->len != length) return 0;
    for (unsigned i = 0; i < length; i++) {
        if (line->data[i] != expected) return 0;
    }
    return 1;
}
#endif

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

#ifdef RV64_TEST_TX_LOSS
enum tx_loss_mode { DROP_FIRST_PSH, DROP_ALL_PSH, DROP_FIRST_FIN };

static enum tx_loss_mode tx_loss_mode;
static unsigned tx_loss_attempts;
static int tx_loss_mismatch;
static uint8_t tx_loss_sequence[4];
static uint8_t tx_loss_payload[64];

static int tx_loss_enqueue(const void *frame, uint16_t len)
{
    // The boot TCP sender emits fixed Ethernet, IPv4 and TCP headers.
    const uint8_t *bytes = frame;
    if (len < 54U) return rv_vnet_send_frame(frame, len);
    uint8_t tested_flag = tx_loss_mode == DROP_FIRST_FIN ? RV_TCP_FIN : RV_TCP_PSH;
    if (!(bytes[47] & tested_flag)) return rv_vnet_send_frame(frame, len);
    if ((tested_flag == RV_TCP_FIN && len != 54U) ||
        (tested_flag == RV_TCP_PSH && (len != 118U ||
            __builtin_memcmp(bytes + 54, tx_loss_payload, sizeof(tx_loss_payload))))) {
        tx_loss_mismatch = 1;
        return -22;
    }
    if (tx_loss_attempts == 0)
        __builtin_memcpy(tx_loss_sequence, bytes + 38, sizeof(tx_loss_sequence));
    else if (__builtin_memcmp(tx_loss_sequence, bytes + 38, sizeof(tx_loss_sequence))) {
        tx_loss_mismatch = 1;
        return -22;
    }
    if (tx_loss_mode == DROP_ALL_PSH || tx_loss_attempts == 0) {
        tx_loss_attempts++;
        return 0; // Accepted by the local transport, lost before the peer.
    }
    int rc = rv_vnet_send_frame(frame, len);
    if (!rc) tx_loss_attempts++;
    return rc;
}

static int tx_loss_hex(char digit)
{
    if (digit >= '0' && digit <= '9') return digit - '0';
    if (digit >= 'a' && digit <= 'f') return digit - 'a' + 10;
    return -1;
}

static RuntimeValue tx_loss_read_payload(int fd)
{
    RuntimeString *request = (RuntimeString *)DECODE_PTR(rt_net_recv_version_text(fd));
    if (!request || request->len != 2U * sizeof(tx_loss_payload)) return NIL_VALUE;
    RuntimeValue bytes = rt_array_new(ENCODE_INT(sizeof(tx_loss_payload)));
    for (unsigned i = 0; i < sizeof(tx_loss_payload); i++) {
        int hi = tx_loss_hex(request->data[2U * i]);
        int lo = tx_loss_hex(request->data[2U * i + 1U]);
        if (hi < 0 || lo < 0) return NIL_VALUE;
        tx_loss_payload[i] = (uint8_t)((hi << 4) | lo);
        if (!rt_array_push(bytes, ENCODE_INT(tx_loss_payload[i]))) return NIL_VALUE;
    }
    return bytes;
}

static int check_tx_loss(int listener)
{
    int released_fd = -1;
    for (int trial = DROP_FIRST_PSH; trial <= DROP_FIRST_FIN; trial++) {
        int fd = accept_connection(listener);
        if (fd < 0 || (trial == DROP_FIRST_FIN && fd != released_fd)) return 1;
        RuntimeValue payload = tx_loss_read_payload(fd);
        if (payload == NIL_VALUE) return 1;
        tx_loss_mode = (enum tx_loss_mode)trial;
        tx_loss_attempts = 0;
        tx_loss_mismatch = 0;
        if (DECODE_INT(rt_net_send_bytes(fd, payload)) != sizeof(tx_loss_payload)) return 1;
        int64_t closed = DECODE_INT(rt_net_close(fd));
        if (tx_loss_mismatch || g_rv_sockets[fd].in_use) return 1;
        if (trial == DROP_ALL_PSH) {
            if (closed != -110 || tx_loss_attempts != 3 || DECODE_INT(rt_net_close(fd)) != -9)
                return 1;
            released_fd = fd;
            uart_puts("TCP TX PSH timeout released\n");
        } else {
            if (closed || tx_loss_attempts != 2) return 1;
            uart_puts(trial == DROP_FIRST_PSH ? "TCP TX PSH recovered\n" : "TCP TX FIN recovered\n");
        }
    }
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
#ifdef RV64_TEST_TX_WINDOW
    g_rv_tcp_isn = UINT32_MAX - 9U;
#endif
    uart_puts("TCP ready\n");
#ifdef RV64_TEST_LINE_BOUNDARIES
    int stream = accept_connection(listener);
    if (stream < 0 || !version_record(stream, 0, 0) ||
        !version_record(stream, 4, 'B') || !version_record(stream, 0, 0) ||
        !version_record(stream, 4, 'C')) return 1;
    uart_puts("TCP invalid CR isolated\n");
    if (!version_record(stream, 0, 0) || !g_rv_sockets[stream].discard_version_tail)
        return 1;
    uart_puts("TCP partial CR timed out\n");
    if (!version_record(stream, 4, 'D') || g_rv_sockets[stream].discard_version_tail)
        return 1;
    uart_puts("TCP timeout recovered\n");
    for (;;) rv_vnet_poll();
#endif
#ifdef RV64_TEST_LINE_FRAMING
    int stream = accept_connection(listener);
    if (stream < 0 || !version_record(stream, 255, 'A') ||
        !version_record(stream, 0, 0)) return 1;
    uart_puts("TCP oversized rejected\n");
    if (!version_record(stream, 4, 'B') || !version_record(stream, 0, 0) ||
        !version_record(stream, 4, 'C')) return 1;
    uart_puts("TCP framing recovered\n");
    for (;;) rv_vnet_poll();
#endif
#ifdef RV64_TEST_RX_LOSS
    return check_rx_loss(listener);
#elif defined(RV64_TEST_TX_WINDOW)
    for (window_trial = 0; window_trial < 2; window_trial++) {
        int fd = accept_connection(listener);
        if (fd < 0) return 1;
        RuntimeValue bytes = rt_array_new(ENCODE_INT(17000));
        for (int i = 0; i < 17000; i++)
            if (!rt_array_push(bytes, ENCODE_INT(i & 255))) return 1;
        first_length = 0;
        pressure_start = 0;
        g_rv_sockets[fd].peer_window = window_trial ? 0 : 17;
        if (DECODE_INT(rt_net_send_bytes(fd, bytes)) != 17000 ||
            first_length != (window_trial ? 1U : 17U) ||
            DECODE_INT(rt_net_close(fd))) return 1;
    }
    uart_puts("TCP window done\n");
    for (;;) rv_vnet_poll();
#elif defined(RV64_TEST_TX_LOSS)
    return check_tx_loss(listener);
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
