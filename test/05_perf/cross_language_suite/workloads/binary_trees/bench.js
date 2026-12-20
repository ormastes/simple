class Node { constructor(l, r) { this.l = l; this.r = r; } }
function makeTree(d) { return d <= 0 ? new Node(null, null) : new Node(makeTree(d - 1), makeTree(d - 1)); }
function itemCheck(n) { return n.l ? 1 + itemCheck(n.l) + itemCheck(n.r) : 1; }
const minD = 4, maxD = 12;
let total = itemCheck(makeTree(maxD + 1));
const ll = makeTree(maxD);
for (let d = minD; d <= maxD; d += 2) {
  const iters = 1 << (maxD - d + minD);
  let chk = 0;
  for (let i = 0; i < iters; i++) chk += itemCheck(makeTree(d));
  total += chk;
}
total += itemCheck(ll);
console.log(`binary_trees=${total}`);
