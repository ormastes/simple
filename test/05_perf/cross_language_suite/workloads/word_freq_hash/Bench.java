import java.util.HashMap;

public class Bench {
  public static void main(String[] args) {
    String[] vocab = new String[500];
    for (int i = 0; i < 500; i++) vocab[i] = "word_" + i;
    HashMap<String, Integer> counts = new HashMap<>(1024);
    long s = 1234567L;
    for (int i = 0; i < 30000; i++) {
      s = (s * 48271L) % 2147483647L;
      String w = vocab[(int)(s % 500)];
      counts.put(w, counts.getOrDefault(w, 0) + 1);
    }
    long maxCnt = 0, chk = 0;
    for (int c : counts.values()) {
      if (c > maxCnt) maxCnt = c;
      chk = (chk + (long)c * c) % 1000000007L;
    }
    System.out.println("word_freq=" + counts.size() + "," + maxCnt + "," + chk);
  }
}
