package main
import("fmt";"os";"strconv")
func main(){
 if len(os.Args)!=2 {os.Exit(2)}
 n,e:=strconv.Atoi(os.Args[1]);if e!=nil || n<0 || n>512 || strconv.Itoa(n)!=os.Args[1]{os.Exit(2)}
 a:=make([]float64,n*n);b:=make([]float64,n*n);c:=make([]float64,n*n)
 for i:=0;i<n;i++{for j:=0;j<n;j++{a[i*n+j]=float64((i*5+j*3)%17-8)*0.125;b[i*n+j]=float64((i*7+j*11)%19-9)*0.125}}
 for ii:=0;ii<n;ii+=16{for kk:=0;kk<n;kk+=16{for jj:=0;jj<n;jj+=16{
 for i:=ii;i<n&&i<ii+16;i++{for k:=kk;k<n&&k<kk+16;k++{av:=a[i*n+k];for j:=jj;j<n&&j<jj+16;j++{c[i*n+j]+=av*b[k*n+j]}}}}}}
 h:=int64(0);for _,v:=range c{h=(h*131+int64(v*64)+40000)%1000000007};fmt.Printf("matmul_f64=%d\n",h)
}
