public class Bench {
  public static void main(String[] args) {
    StringBuilder sb = new StringBuilder(262144);
    for (int i = 0; i < 5000; i++) {
      int r = (i * 17) % 256, g = (i * 31) % 256, b = (i * 47) % 256;
      sb.append("\u001b[38;2;").append(r).append(';').append(g).append(';').append(b)
        .append("mcell_").append(i).append("\u001b[0m\n");
    }
    byte[] data = sb.toString().getBytes(java.nio.charset.StandardCharsets.UTF_8);
    long chk = 0;
    for (byte by : data) chk = (chk * 31 + (by & 0xff)) % 1000000007L;
    System.out.println("term_ansi=" + data.length + "," + chk);
  }
}
