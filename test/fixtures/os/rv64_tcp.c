#include "baremetal_stubs.c"

RuntimeValue spl_start(void)
{
    if (rt_net_init() != 0) return 1;
    if (g_rv_vnet.version == 2U) uart_puts("MMIO v2\n");
    else uart_puts("MMIO v1\n");
    int listener = DECODE_INT(rt_net_socket(6));
    if (listener < 0 || DECODE_INT(rt_net_bind(listener, 2222)) ||
        DECODE_INT(rt_net_listen(listener, 2))) return 1;
    uart_puts("TCP ready\n");
    for (int i = 0; i < 12; i++) {
        int fd;
        do { fd = DECODE_INT(rt_net_accept(listener)); } while (fd == -11);
        if (fd < 0) return 1;
        RuntimeValue msg = rt_net_recv_version_text(fd);
        RuntimeString *s = (RuntimeString *)DECODE_PTR(msg);
        if (!s || !s->len) return 1;
        rv_tcp_send_segment(fd, RV_TCP_ACK | RV_TCP_PSH, s->data, s->len);
        rt_net_close(fd);
    }
    uart_puts("TCP done\n");
    for (;;) rv_vnet_poll();
}
