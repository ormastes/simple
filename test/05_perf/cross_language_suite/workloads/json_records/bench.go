package main

import (
	"bytes"
	"fmt"
	"os"
	"strconv"
)

type parser struct {
	data []byte
	pos  int
}

func (p *parser) ws(i int) int {
	for i < len(p.data) && (p.data[i] == 32 || p.data[i] == 9 || p.data[i] == 10 || p.data[i] == 13) {
		i++
	}
	return i
}
func (p *parser) token(t string) bool {
	i := p.ws(p.pos)
	if len(t) > len(p.data)-i || !bytes.Equal(p.data[i:i+len(t)], []byte(t)) {
		return false
	}
	p.pos = i + len(t)
	return true
}
func (p *parser) number() (int64, bool) {
	i := p.ws(p.pos)
	start := i
	var v int64
	for i < len(p.data) && p.data[i] >= 48 && p.data[i] <= 57 {
		if i > start && p.data[start] == 48 {
			return 0, false
		}
		v = v*10 + int64(p.data[i]-48)
		if v > 2147483647 {
			return 0, false
		}
		i++
	}
	if i == start {
		return 0, false
	}
	p.pos = i
	return v, true
}
func parse(data []byte) []int64 {
	if len(data) > 16777216 {
		return nil
	}
	p := parser{data, 0}
	if !p.token("[") {
		return nil
	}
	rows := []int64{0}
	if p.token("]") {
		if p.ws(p.pos) == len(data) {
			return rows
		}
		return nil
	}
	for {
		if rows[0] >= 100000 || !p.token("{") || !p.token("\"id\"") || !p.token(":") {
			return nil
		}
		id, ok := p.number()
		if !ok || !p.token(",") || !p.token("\"name\"") || !p.token(":") || !p.token("\"") {
			return nil
		}
		head := len(rows)
		rows = append(rows, id, 0, 0, 0)
		n := 0
		for p.pos < len(data) && data[p.pos] != 34 {
			b := data[p.pos]
			if !((b >= 97 && b <= 122) || (b >= 48 && b <= 57) || b == 95) || n >= 1024 {
				return nil
			}
			rows = append(rows, int64(b))
			p.pos++
			n++
		}
		if p.pos >= len(data) {
			return nil
		}
		p.pos++
		if !p.token(",") || !p.token("\"val\"") || !p.token(":") {
			return nil
		}
		v, ok := p.number()
		if !ok || !p.token(",") || !p.token("\"ok\"") || !p.token(":") {
			return nil
		}
		var flag int64
		if p.token("true") {
			flag = 1
		} else if !p.token("false") {
			return nil
		}
		if !p.token("}") {
			return nil
		}
		rows[head+1] = v
		rows[head+2] = flag
		rows[head+3] = int64(n)
		rows[0]++
		if p.token("]") {
			if p.ws(p.pos) == len(data) {
				return rows
			}
			return nil
		}
		if !p.token(",") {
			return nil
		}
	}
}
func main() {
	var data []byte
	if len(os.Args) == 2 {
		n, e := strconv.ParseUint(os.Args[1], 10, 64)
		if e != nil || n > 100000 || strconv.FormatUint(n, 10) != os.Args[1] {
			os.Exit(2)
		}
		data = append(data, '[')
		for i := uint64(0); i < n; i++ {
			if i > 0 {
				data = append(data, ',')
			}
			data = append(data, fmt.Sprintf("{\"id\":%d,\"name\":\"item_%d\",\"val\":%d,\"ok\":%t}", i, i, (i*37+13)%1000, i%2 == 0)...)
		}
		data = append(data, ']')
	} else if len(os.Args) == 3 && os.Args[1] == "--json" {
		data = []byte(os.Args[2])
	} else {
		os.Exit(2)
	}
	rows := parse(data)
	if rows == nil {
		os.Exit(2)
	}
	if len(os.Args) == 3 {
		fmt.Print("json_values=")
		for i, v := range rows {
			if i > 0 {
				fmt.Print(",")
			}
			fmt.Print(v)
		}
		fmt.Println()
		return
	}
	var d int64
	for _, v := range rows {
		d = (d*131 + v + 1) % 1000000007
	}
	fmt.Printf("json_records=%d,%d,%d\n", rows[0], len(rows), d)
}
