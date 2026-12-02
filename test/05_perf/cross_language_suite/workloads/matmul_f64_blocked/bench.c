#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
int main(int argc,char **argv){
 if(argc!=2)return 2;
 char *end; long v=strtol(argv[1],&end,10);
 char canonical[32]; snprintf(canonical,sizeof canonical,"%ld",v);
 if(*end||strcmp(argv[1],canonical)||v<0||v>512)return 2;
 int n=(int)v;
 double *a=calloc(n*n+1,sizeof(double)),*b=calloc(n*n+1,sizeof(double)),*c=calloc(n*n+1,sizeof(double));
 if(!a||!b||!c){free(a);free(b);free(c);return 1;}
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){a[i*n+j]=((i*5+j*3)%17-8)*0.125;b[i*n+j]=((i*7+j*11)%19-9)*0.125;}
 for(int ii=0;ii<n;ii+=16)for(int kk=0;kk<n;kk+=16)for(int jj=0;jj<n;jj+=16)
 for(int i=ii;i<n&&i<ii+16;i++)for(int k=kk;k<n&&k<kk+16;k++){
 double av=a[i*n+k];for(int j=jj;j<n&&j<jj+16;j++)c[i*n+j]+=av*b[k*n+j];}
 int64_t h=0;for(int i=0;i<n*n;i++)h=(h*131+(int64_t)(c[i]*64.0)+40000)%1000000007;
#ifdef _WIN32
 _setmode(_fileno(stdout),_O_BINARY);
#endif
 printf("matmul_f64=%lld\n",(long long)h);
 free(a);free(b);free(c);return 0;
}
