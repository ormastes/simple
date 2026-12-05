public class Bench {
  static double evalA(int i, int j) {
    int ij = i + j;
    return 1.0 / ((ij * (ij + 1)) / 2 + i + 1);
  }
  static void multAv(int n, double[] v, double[] av) {
    for (int i = 0; i < n; i++) {
      double s = 0.0;
      for (int j = 0; j < n; j++) s += evalA(i, j) * v[j];
      av[i] = s;
    }
  }
  static void multAtv(int n, double[] v, double[] atv) {
    for (int i = 0; i < n; i++) {
      double s = 0.0;
      for (int j = 0; j < n; j++) s += evalA(j, i) * v[j];
      atv[i] = s;
    }
  }
  static void multAtAv(int n, double[] v, double[] tmp, double[] out) {
    multAv(n, v, tmp);
    multAtv(n, tmp, out);
  }
  public static void main(String[] args) {
    int N = 200;
    double[] u = new double[N], v = new double[N], tmp = new double[N];
    for (int i = 0; i < N; i++) u[i] = 1.0;
    for (int it = 0; it < 10; it++) {
      multAtAv(N, u, tmp, v);
      multAtAv(N, v, tmp, u);
    }
    double vbv = 0.0, vv = 0.0;
    for (int i = 0; i < N; i++) { vbv += u[i] * v[i]; vv += v[i] * v[i]; }
    System.out.println("spectral=" + (long)(Math.sqrt(vbv / vv) * 1000000.0));
  }
}
