public class BenchLoader {
  public static void main(String[] args) {
    long s = 1234567L;
    for (int i = 0; i < 100000; i++) s = (s * 48271L) % 2147483647L;
    System.out.println("loader_ok=" + s);
  }
}
