package main

import (
	"fmt"
	"sort"
)

func main() {
	const N = 25000
	arr := make([]int64, N)
	var s int64 = 1234567
	for i := 0; i < N; i++ {
		s = (s * 48271) % 2147483647
		arr[i] = s
	}
	sort.Slice(arr, func(a, b int) bool { return arr[a] < arr[b] })
	var chk int64
	for i := 0; i < N; i++ {
		chk = (chk*131 + arr[i]) % 1000000007
	}
	fmt.Printf("sort_chk=%d\n", chk)
}
