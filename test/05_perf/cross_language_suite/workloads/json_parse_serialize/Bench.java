public class Bench {
  public static void main(String[] args) {
    StringBuilder sb = new StringBuilder("[");
    for (int i = 0; i < 100; i++) {
      if (i > 0) sb.append(',');
      sb.append("{\"id\":").append(i).append(",\"name\":\"item_").append(i)
        .append("\",\"val\":").append((i * 37 + 13) % 1000)
        .append(",\"ok\":").append(i % 2 == 0 ? "true" : "false").append('}');
    }
    sb.append(']');
    String payload = sb.toString();
    long totalBytes = 0, sumVals = 0;
    for (int r = 0; r < 20; r++) {
      // Minimal deterministic scan matching other languages
      int idx = 0;
      for (int i = 0; i < 100; i++) {
        int idIdx = payload.indexOf("\"id\":", idx) + 5;
        int comma = payload.indexOf(',', idIdx);
        long id = Long.parseLong(payload.substring(idIdx, comma));
        int valIdx = payload.indexOf("\"val\":", comma) + 6;
        int comma2 = payload.indexOf(',', valIdx);
        long val = Long.parseLong(payload.substring(valIdx, comma2));
        sumVals += id + val;
        idx = comma2;
      }
      totalBytes += payload.length();
    }
    System.out.println("json_chk=" + totalBytes + "," + sumVals);
  }
}
