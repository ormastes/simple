public class Bench {
  public static void main(String[] args) {
    final int N = 9;
    int[] perm = new int[N], perm1 = new int[N], count = new int[N];
    for (int i = 0; i < N; i++) perm1[i] = i;
    int maxFlips = 0, checksum = 0, permCount = 0, r = N;
    while (true) {
      while (r != 1) { count[r - 1] = r; r--; }
      System.arraycopy(perm1, 0, perm, 0, N);
      int flips = 0;
      while (perm[0] != 0) {
        int p0 = perm[0], half = (p0 + 1) / 2;
        for (int lo = 0; lo < half; lo++) {
          int hi = p0 - lo, t = perm[lo]; perm[lo] = perm[hi]; perm[hi] = t;
        }
        flips++;
      }
      if (flips > maxFlips) maxFlips = flips;
      checksum += (permCount % 2 == 0) ? flips : -flips;
      permCount++;
      while (true) {
        if (r == N) { System.out.println("fannkuch=" + checksum + "," + maxFlips); return; }
        int p0 = perm1[0];
        for (int j = 0; j < r; j++) perm1[j] = perm1[j + 1];
        perm1[r] = p0;
        if (--count[r] > 0) break;
        r++;
      }
    }
  }
}
