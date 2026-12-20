package main
import("fmt";"os";"strconv")
func main(){
    if len(os.Args)!=4{os.Exit(2)}
    n,e1:=strconv.ParseUint(os.Args[1],10,64)
    q,e2:=strconv.ParseUint(os.Args[2],10,64)
    mode,e3:=strconv.ParseUint(os.Args[3],10,64)
    if e1!=nil||e2!=nil||e3!=nil||n>1000000||q>1000000||mode>1||(mode==0&&n*q>100000000)||strconv.FormatUint(n,10)!=os.Args[1]||strconv.FormatUint(q,10)!=os.Args[2]||strconv.FormatUint(mode,10)!=os.Args[3]{os.Exit(2)}
    keys:=make([]int32,int(n))
    for i:=range keys{keys[i]=int32(2*i)}
    var hits,digest,slot uint64
    for i:=uint64(0);i<q;i++{
        target:=int32(2*slot+i%2)
        lo,hi:=uint64(0),n
        if mode==1{for lo<hi{mid:=lo+(hi-lo)/2;if keys[mid]<target{lo=mid+1}else{hi=mid}}}else{for lo<n&&keys[lo]!=target{lo++}}
        var value uint64
        if lo<n&&keys[lo]==target{hits++;value=lo+1}
        digest=(digest*131+value)%1000000007
        if n>0{slot=(slot+48271)%n}
    }
    fmt.Printf("search_i32=%d,%d\n",hits,digest)
}
