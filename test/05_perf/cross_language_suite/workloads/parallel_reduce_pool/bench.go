package main
import("fmt";"os";"runtime";"strconv";"sync")
func main(){
 if len(os.Args)!=3 {os.Exit(2)}
 n,e:=strconv.ParseInt(os.Args[1],10,64)
 w,f:=strconv.Atoi(os.Args[2])
 if e!=nil||f!=nil||n<0||n>10000000||(w!=1&&w!=2&&w!=4)||strconv.FormatInt(n,10)!=os.Args[1]||strconv.Itoa(w)!=os.Args[2]{os.Exit(2)}
 runtime.GOMAXPROCS(w)
 if runtime.GOMAXPROCS(0)!=w {os.Exit(77)}
 partials:=make([]int64,w)
 var wg sync.WaitGroup
 for p:=0;p<w;p++{
  wg.Add(1)
  go func(p int){
   defer wg.Done()
   var total int64
   for i:=n*int64(p)/int64(w);i<n*int64(p+1)/int64(w);i++{total+=(i*48271+12345)%65521}
   partials[p]=total
  }(p)
 }
 wg.Wait()
 var total int64
 for _,v:=range partials{total+=v}
 fmt.Printf("parallel_reduce_pool=%d\n",total)
}
