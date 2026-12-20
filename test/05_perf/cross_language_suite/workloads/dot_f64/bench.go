package main
import("fmt";"os";"strconv")
func main(){
    if len(os.Args)!=2{os.Exit(2)}
    n,e:=strconv.ParseUint(os.Args[1],10,64)
    if e!=nil||n>524288||strconv.FormatUint(n,10)!=os.Args[1]{os.Exit(2)}
    left,right:=make([]float64,int(n)),make([]float64,int(n))
    for i:=range left{left[i]=float64(i%31-15)/8.0}
    for i:=range right{right[i]=float64(i*7%29-14)/16.0}
    total:=0.0
    for i:=range left{total=total+left[i]*right[i]}
    fmt.Printf("dot_f64_x128=%d\n",int64(total*128.0))
}
