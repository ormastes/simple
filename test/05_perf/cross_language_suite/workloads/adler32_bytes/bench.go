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
	seed, n := parse(os.Args[1], 255), parse(os.Args[2], 8388608)
	bytes := make([]uint8, n)
	for i := uint64(0); i < n; i++ {
		bytes[i] = uint8((seed + i*17) % 256)
	}
	a, b := uint64(1), uint64(0)
	for _, v := range bytes {
		a = (a + uint64(v)) % 65521
		b = (b + a) % 65521
	}
	fmt.Printf("adler32=%d\n", b*65536+a)
}
