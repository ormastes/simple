package main
import ("fmt"; "os"; "strconv")
func main(){
    if len(os.Args)!=2 { os.Exit(2) }
    n,err:=strconv.ParseUint(os.Args[1],10,64)
    if err!=nil || n>10000000 || strconv.FormatUint(n,10)!=os.Args[1] {os.Exit(2)}
    flags:=make([]byte,int(n)+1)
    for i:=range flags {flags[i]=1}
    flags[0]=0
    if n>=1 {flags[1]=0}
    for p:=uint64(2);p*p<=n;p++ {
        if flags[p]==1 {for m:=p*p;m<=n;m+=p {flags[m]=0}}
    }
    var count,last,digest uint64
    for i,flag:=range flags {
        digest=(digest*131+uint64(flag))%1000000007
        if flag==1 {count++;last=uint64(i)}
    }
    fmt.Printf("sieve_u8=%d,%d,%d\n",count,last,digest)
}
