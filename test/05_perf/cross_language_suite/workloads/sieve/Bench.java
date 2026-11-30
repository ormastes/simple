import java.util.Arrays;

public class Bench {
  public static void main(String[] args) {
    final int LIMIT = 500000;
    boolean[] flags = new boolean[LIMIT + 1];
    long totalCnt = 0, lastPrime = 0;
    for (int r = 0; r < 3; r++) {
      Arrays.fill(flags, true);
      flags[0] = false; flags[1] = false;
      for (int p = 2; p * p <= LIMIT; p++) {
        if (flags[p]) {
          for (int m = p * p; m <= LIMIT; m += p) flags[m] = false;
        }
      }
      long cnt = 0, last = 0;
      for (int i = 2; i <= LIMIT; i++) if (flags[i]) { cnt++; last = i; }
      totalCnt += cnt; lastPrime = last;
    }
    System.out.println("sieve=" + totalCnt + "," + lastPrime);
  }
}
