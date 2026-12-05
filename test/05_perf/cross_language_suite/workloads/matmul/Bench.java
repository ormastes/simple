public class Bench {
  public static void main(String[] args) {
    final int N = 120, NN = N * N;
    double[] a = new double[NN], b = new double[NN], c = new double[NN];
    double tmp = 1.0 / N / N;
    for (int i = 0; i < N; i++) {
      for (int j = 0; j < N; j++) {
        a[i * N + j] = tmp * (i - j) * (i + j);
        b[i * N + j] = tmp * ((j - i) + 1.0) * ((i + j) + 1.0);
      }
    }
    for (int i = 0; i < N; i++) {
      int row = i * N;
      for (int k = 0; k < N; k++) {
        double aik = a[row + k];
        int bk = k * N;
        for (int j = 0; j < N; j++) c[row + j] += aik * b[bk + j];
      }
    }
    double sum = 0.0;
    for (int i = 0; i < NN; i++) sum += c[i];
    System.out.println("matmul=" + (long)(sum * 1000.0));
  }
}
