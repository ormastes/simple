package main

import (
	"fmt"
	"os"
	"strconv"
)

func parse(s string, max uint64) uint64 {
	v, e := strconv.ParseUint(s, 10, 64)
	if e != nil || v > max || strconv.FormatUint(v, 10) != s {
		os.Exit(2)
	}
	return v
}
func main() {
	if len(os.Args) != 3 {
		os.Exit(2)
	}
	n, q := parse(os.Args[1], 1000000), parse(os.Args[2], 1000000)
	cap := uint64(1)
	for cap <= 2*n {
		cap *= 2
	}
	keys := make([]int32, cap)
	vals := make([]int32, cap)
	for i := range keys {
		keys[i] = -1
	}
	slot := func(k int32) uint64 {
		i := uint64(k) * 65599 % cap
		for keys[i] != -1 && keys[i] != k {
			i = (i + 1) % cap
		}
		return i
	}
	for i := uint64(0); i < n; i++ {
		k := int32(i * 4)
		j := slot(k)
		keys[j] = k
		vals[j] = int32(i*3 + 7)
	}
	for i := uint64(0); i < n; i += 3 {
		vals[slot(int32(i*4))] = int32(i*5 + 11)
	}
	var h, m, d, f uint64
	for i := uint64(0); i < q; i++ {
		k := int32(0)
		if n > 0 {
			k = int32(i * 17 % n * 4)
		}
		if i%3 == 0 {
			k++
		}
		j := slot(k)
		v := int32(-1)
		if keys[j] == k {
			h++
			v = vals[j]
		} else {
			m++
		}
		d = (d*131 + uint64(v+1)) % 1000000007
	}
	for i := uint64(0); i < n; i++ {
		f = (f*131 + uint64(vals[slot(int32(i*4))]+1)) % 1000000007
	}
	fmt.Printf("map_i32=%d,%d,%d,%d\n", h, m, d, f)
}
