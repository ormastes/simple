import java.nio.file.*;
import java.util.Arrays;

public class Bench {
  public static void main(String[] args) throws Exception {
    String dir = System.getenv("BENCH_ASYNC_DIR");
    if (dir == null || dir.isEmpty()) dir = "/tmp";
    final String fdir = dir;
    final byte[] block = new byte[1024];
    Arrays.fill(block, (byte)'A');
    final long[] res = new long[4];
    Thread[] th = new Thread[4];
    for (int i = 0; i < 4; i++) {
      final int wid = i;
      th[i] = new Thread(() -> {
        try {
          Path p = Paths.get(fdir, "async_io_java_w" + wid + ".dat");
          byte[] all = new byte[16384];
          for (int k = 0; k < 16; k++) System.arraycopy(block, 0, all, k * 1024, 1024);
          Files.write(p, all);
          byte[] rd = Files.readAllBytes(p);
          Files.deleteIfExists(p);
          long s = 0;
          for (byte b : rd) s += (b & 0xff);
          res[wid] = s;
        } catch (Exception e) { throw new RuntimeException(e); }
      });
      th[i].start();
    }
    long total = 0;
    for (int i = 0; i < 4; i++) { th[i].join(); total += res[i]; }
    System.out.println("async_io=" + total);
  }
}
