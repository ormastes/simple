public class Bench {
  static final int N = 10;
  static int[] cols = new int[N], d1 = new int[2 * N], d2 = new int[2 * N];
  static long solve(int row) {
    if (row == N) return 1;
    long tot = 0;
    for (int c = 0; c < N; c++) {
      int i1 = row - c + N - 1, i2 = row + c;
      if (cols[c] == 0 && d1[i1] == 0 && d2[i2] == 0) {
        cols[c] = d1[i1] = d2[i2] = 1;
        tot += solve(row + 1);
        cols[c] = d1[i1] = d2[i2] = 0;
      }
    }
    return tot;
  }
  public static void main(String[] args) {
    long acc = 0;
    for (int r = 0; r < 5; r++) acc += solve(0);
    System.out.println("queens=" + acc);
  }
}
