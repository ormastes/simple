package main
import("fmt";"os";"strconv")
func fib(n int64)int64{
    if n<2{return n}
    return fib(n-1)+fib(n-2)
}
func main(){
    if len(os.Args)!=2{os.Exit(2)}
    n,e:=strconv.ParseInt(os.Args[1],10,64)
    if e!=nil||n<0||n>32||strconv.FormatInt(n,10)!=os.Args[1]{os.Exit(2)}
    fmt.Printf("fib_i64=%d\n",fib(n))
}
