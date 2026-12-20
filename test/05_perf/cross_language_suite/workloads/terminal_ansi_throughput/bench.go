package main

import (
	"fmt"
	"strconv"
)

func main() {
	buf := make([]byte, 0, 262144)
	for i := 0; i < 5000; i++ {
		r, g, b := (i*17)%256, (i*31)%256, (i*47)%256
		buf = append(buf, "\x1b[38;2;"...)
		buf = strconv.AppendInt(buf, int64(r), 10)
		buf = append(buf, ';')
		buf = strconv.AppendInt(buf, int64(g), 10)
		buf = append(buf, ';')
		buf = strconv.AppendInt(buf, int64(b), 10)
		buf = append(buf, "mcell_"...)
		buf = strconv.AppendInt(buf, int64(i), 10)
		buf = append(buf, "\x1b[0m\n"...)
	}
	var chk int64
	for _, c := range buf {
		chk = (chk*31 + int64(c)) % 1000000007
	}
	fmt.Printf("term_ansi=%d,%d\n", len(buf), chk)
}
