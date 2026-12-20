package main

import (
	"fmt"
	"os"
	"strconv"
)

func decimal(s string, max int) (int, bool) {
	n, err := strconv.Atoi(s)
	return n, err == nil && n >= 0 && n <= max && strconv.Itoa(n) == s
}

func heapSort(a []int32) {
	start, end := len(a)/2, len(a)
	for end > 1 {
		root := 0
		if start > 0 {
			start--
			root = start
		} else {
			end--
			a[0], a[end] = a[end], a[0]
		}
		value := a[root]
		for root*2+1 < end {
			child := root*2 + 1
			if child+1 < end && a[child] < a[child+1] {
				child++
			}
			if a[child] <= value {
				break
			}
			a[root] = a[child]
			root = child
		}
		a[root] = value
	}
}

func main() {
	if len(os.Args) != 3 {
		os.Exit(2)
	}
	n, ok := decimal(os.Args[1], 1000000)
	distribution, ok2 := decimal(os.Args[2], 3)
	if !ok || !ok2 {
		os.Exit(2)
	}
	state, total := int64(1234567), int64(0)
	values := make([]int32, n)
	for i := range values {
		state = state * 48271 % 2147483647
		v := int32(state % 65536)
		switch distribution {
		case 1:
			v = int32(i)
		case 2:
			v = int32(n - 1 - i)
		case 3:
			v = int32(state % 16)
		}
		values[i] = v
		total += int64(v)
	}
	sorted := make([]int32, n)
	copy(sorted, values)
	heapSort(sorted)
	sum, digest := int64(0), int64(0)
	for i, v := range sorted {
		if i > 0 && sorted[i-1] > v {
			os.Exit(1)
		}
		sum += int64(v)
		digest = (digest*131 + int64(v)) % 1000000007
	}
	if sum != total {
		os.Exit(1)
	}
	fmt.Printf("sort_i32=%d,%d\n", digest, total)
}
