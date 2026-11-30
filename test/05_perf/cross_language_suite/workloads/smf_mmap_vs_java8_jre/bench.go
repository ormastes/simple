package main

import "fmt"

func main() {
	var s int64 = 1234567
	for i := 0; i < 100000; i++ {
		s = (s * 48271) % 2147483647
	}
	fmt.Printf("loader_ok=%d\n", s)
}
