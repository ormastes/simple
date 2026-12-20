#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <float.h>
#pragma STDC FP_CONTRACT OFF
_Static_assert(sizeof(double)==8 && DBL_MANT_DIG==53, "requires binary64 double");
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
int main(int argc,char**argv){
    if(argc!=2||!*argv[1]||(argv[1][0]=='0'&&argv[1][1]))return 2;
    uint64_t n=0;
    for(const char*s=argv[1];*s;++s){
        if(*s<'0'||*s>'9')return 2;
        n=n*10+(unsigned)(*s-'0');if(n>524288)return 2;
    }
    double *left=malloc(n*sizeof(*left)),*right=malloc(n*sizeof(*right));
    if(n&&(!left||!right)){free(left);free(right);return 1;}
    for(uint64_t i=0;i<n;++i)left[i]=(double)((int64_t)(i%31)-15)/8.0;
    for(uint64_t i=0;i<n;++i)right[i]=(double)((int64_t)(i*7%29)-14)/16.0;
    double total=0.0;
    for(uint64_t i=0;i<n;++i)total=total+left[i]*right[i];
    free(left);free(right);
#ifdef _WIN32
    if(_setmode(_fileno(stdout),_O_BINARY)==-1)return 1;
#endif
    printf("dot_f64_x128=%" PRId64 "\n",(int64_t)(total*128.0));
    return 0;
}
