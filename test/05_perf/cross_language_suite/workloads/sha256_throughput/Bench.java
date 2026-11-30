import java.security.MessageDigest;

public class Bench {
  public static void main(String[] args) throws Exception {
    byte[] buf = new byte[65536];
    for (int i = 0; i < 65536; i++) buf[i] = (byte)((i * 17 + 31) & 0xff);
    MessageDigest md = MessageDigest.getInstance("SHA-256");
    long acc0 = 0, acc1 = 0;
    for (int r = 0; r < 4; r++) {
      byte[] d = md.digest(buf);
      long h0 = ((d[0]&0xffL)<<24)|((d[1]&0xffL)<<16)|((d[2]&0xffL)<<8)|(d[3]&0xffL);
      long h1 = ((d[4]&0xffL)<<24)|((d[5]&0xffL)<<16)|((d[6]&0xffL)<<8)|(d[7]&0xffL);
      long h7 = ((d[28]&0xffL)<<24)|((d[29]&0xffL)<<16)|((d[30]&0xffL)<<8)|(d[31]&0xffL);
      acc0 ^= h0;
      acc1 = (acc1 + (h1 ^ h7)) & 0xffffffffL;
      buf[0] = (byte)((buf[0] + 1) & 0xff);
    }
    System.out.println("sha256=" + acc0 + "," + acc1);
  }
}
