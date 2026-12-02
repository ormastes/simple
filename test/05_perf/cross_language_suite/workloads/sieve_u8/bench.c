#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
#include <string.h>
int main(int argc, char **argv) {
    if (argc != 2 || !*argv[1] || (argv[1][0]=='0' && argv[1][1])) return 2;
    uint64_t n=0;
    for (const char *s=argv[1]; *s; ++s) {
        if (*s<'0'||*s>'9') return 2;
        n=n*10+(unsigned)(*s-'0');
        if(n>10000000) return 2;
    }
    uint8_t *flags=malloc((size_t)n+1);
    if(!flags) return 1;
    memset(flags,1,(size_t)n+1);
    flags[0]=0;
    if(n>=1)flags[1]=0;
    for(uint64_t p=2;p*p<=n;++p) if(flags[p])
        for(uint64_t m=p*p;m<=n;m+=p) flags[m]=0;
    uint64_t count=0,last=0,digest=0;
    for(uint64_t i=0;i<=n;++i) {
        digest=(digest*131+flags[i])%1000000007;
        if(flags[i]) {++count;last=i;}
    }
    free(flags);
    #ifdef _WIN32
    if (_setmode(_fileno(stdout), _O_BINARY) == -1) return 1;
    #endif
    printf("sieve_u8=%" PRIu64 ",%" PRIu64 ",%" PRIu64 "\n",count,last,digest);
    return 0;
}
