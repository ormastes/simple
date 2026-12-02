#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
static int64_t fib(int64_t n){
    if(n<2)return n;
    return fib(n-1)+fib(n-2);
}
int main(int argc,char**argv){
    if(argc!=2||!*argv[1]||(argv[1][0]=='0'&&argv[1][1]))return 2;
    int64_t n=0;
    for(const char*s=argv[1];*s;++s){
        if(*s<'0'||*s>'9')return 2;
        n=n*10+(*s-'0');if(n>32)return 2;
    }
#ifdef _WIN32
    if(_setmode(_fileno(stdout),_O_BINARY)==-1)return 1;
#endif
    printf("fib_i64=%" PRId64 "\n",fib(n));
    return 0;
}
