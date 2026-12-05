import java.util.Arrays;

public class Bench {
  public static void main(String[] args) {
    final int N = 25000;
    long[] arr = new long[N];
    long s = 1234567L;
    for (int i = 0; i < N; i++) { s = (s * 48271L) % 2147483647L; arr[i] = s; }
    Arrays.sort(arr);
    long chk = 0;
    for (int i = 0; i < N; i++) chk = (chk * 131L + arr[i]) % 1000000007L;
    System.out.println("sort_chk=" + chk);
  }
}
