import java.nio.MappedByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.*;

public class Bench {
  public static void main(String[] args) throws Exception {
    String p = System.getenv("BENCH_IO_FILE");
    if (p == null || p.isEmpty()) p = "/tmp/simple_bench_mmap_fallback.txt";
    Path path = Paths.get(p);
    long mmapChk = 0, readChk = 0;
    for (int r = 0; r < 5; r++) {
      try (FileChannel ch = FileChannel.open(path, StandardOpenOption.READ)) {
        MappedByteBuffer mb = ch.map(FileChannel.MapMode.READ_ONLY, 0, ch.size());
        long s = 0;
        for (int i = 0; i < mb.limit(); i++) s = (s + (mb.get(i) & 0xff)) % 2147483647L;
        mmapChk = (mmapChk + s) % 2147483647L;
      }
      byte[] all = Files.readAllBytes(path);
      long s2 = 0;
      for (byte b : all) s2 = (s2 + (b & 0xff)) % 2147483647L;
      readChk = (readChk + s2) % 2147483647L;
    }
    System.out.println("file_io=" + mmapChk + "," + readChk);
  }
}
