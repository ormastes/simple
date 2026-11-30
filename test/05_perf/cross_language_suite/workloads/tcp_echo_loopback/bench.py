import socket
import threading

srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
srv.bind(("127.0.0.1", 0))
srv.listen(4)
port = srv.getsockname()[1]

def server():
    conn, _ = srv.accept()
    conn.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    for _ in range(500):
        buf = bytearray()
        while len(buf) < 128:
            d = conn.recv(128 - len(buf))
            if not d:
                break
            buf.extend(d)
        conn.sendall(buf)
    conn.close()

t = threading.Thread(target=server)
t.start()
cli = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
cli.connect(("127.0.0.1", port))
cli.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
msg = ("0123456789abcdef" * 8)[:127].encode() + b"\n"
acc = 0
for _ in range(500):
    cli.sendall(msg)
    got = 0
    while got < 128:
        d = cli.recv(128 - got)
        if not d:
            break
        got += len(d)
    acc += got
cli.close()
t.join()
srv.close()
print(f"tcp_echo={acc}")
