public class Bench {
  static class Node { Node l, r; Node(Node l, Node r) { this.l = l; this.r = r; } }
  static Node makeTree(int d) { return d <= 0 ? new Node(null, null) : new Node(makeTree(d - 1), makeTree(d - 1)); }
  static long itemCheck(Node n) { return n.l == null ? 1 : 1 + itemCheck(n.l) + itemCheck(n.r); }
  public static void main(String[] args) {
    int minD = 4, maxD = 12;
    long total = itemCheck(makeTree(maxD + 1));
    Node ll = makeTree(maxD);
    for (int d = minD; d <= maxD; d += 2) {
      int iters = 1 << (maxD - d + minD);
      long chk = 0;
      for (int i = 0; i < iters; i++) chk += itemCheck(makeTree(d));
      total += chk;
    }
    total += itemCheck(ll);
    System.out.println("binary_trees=" + total);
  }
}
