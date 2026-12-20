package main

import "fmt"

type Node struct{ l, r *Node }

func makeTree(d int) *Node {
	n := &Node{}
	if d <= 0 {
		return n
	}
	n.l = makeTree(d - 1)
	n.r = makeTree(d - 1)
	return n
}

func itemCheck(n *Node) int64 {
	if n.l != nil {
		return 1 + itemCheck(n.l) + itemCheck(n.r)
	}
	return 1
}

func main() {
	minD, maxD := 4, 12
	st := makeTree(maxD + 1)
	total := itemCheck(st)
	ll := makeTree(maxD)
	for d := minD; d <= maxD; d += 2 {
		iters := 1 << uint(maxD-d+minD)
		var chk int64
		for i := 0; i < iters; i++ {
			t := makeTree(d)
			chk += itemCheck(t)
		}
		total += chk
	}
	total += itemCheck(ll)
	fmt.Printf("binary_trees=%d\n", total)
}
