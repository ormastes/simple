import java.io.*;
import java.net.*;

public class Bench {
  public static void main(String[] args) throws Exception {
    ServerSocket srv = new ServerSocket(0, 4, InetAddress.getByName("127.0.0.1"));
    int port = srv.getLocalPort();
    Thread t = new Thread(() -> {
      try (Socket c = srv.accept()) {
        c.setTcpNoDelay(true);
        InputStream in = c.getInputStream();
        OutputStream out = c.getOutputStream();
        byte[] buf = new byte[128];
        for (int i = 0; i < 500; i++) {
          int off = 0;
          while (off < 128) off += in.read(buf, off, 128 - off);
          out.write(buf, 0, 128);
        }
      } catch (Exception e) { throw new RuntimeException(e); }
    });
    t.start();
    try (Socket cli = new Socket("127.0.0.1", port)) {
      cli.setTcpNoDelay(true);
      InputStream in = cli.getInputStream();
      OutputStream out = cli.getOutputStream();
      byte[] msg = new byte[128];
      byte[] hex = "0123456789abcdef".getBytes();
      for (int i = 0; i < 127; i++) msg[i] = hex[i % 16];
      msg[127] = '\n';
      byte[] rbuf = new byte[128];
      long acc = 0;
      for (int i = 0; i < 500; i++) {
        out.write(msg);
        int off = 0;
        while (off < 128) off += in.read(rbuf, off, 128 - off);
        acc += 128;
      }
      System.out.println("tcp_echo=" + acc);
    }
    t.join();
    srv.close();
  }
}
