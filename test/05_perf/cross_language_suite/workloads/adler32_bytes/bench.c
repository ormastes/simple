#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
static int parse(const char*s,uint64_t max,uint64_t*out){if(!*s||(*s=='0'&&s[1]))return 0;uint64_t v=0;for(;*s;s++){if(*s<'0'||*s>'9')return 0;v=v*10+(uint64_t)(*s-'0');if(v>max)return 0;}*out=v;return 1;}
int main(int argc,char**argv){uint64_t seed,n;if(argc!=3||!parse(argv[1],255,&seed)||!parse(argv[2],8388608,&n))return 2;uint8_t*bytes=malloc(n?n:1);if(!bytes)return 1;
 for(uint64_t i=0;i<n;i++)bytes[i]=(uint8_t)((seed+i*17)%256);uint64_t a=1,b=0;for(uint64_t i=0;i<n;i++){a=(a+bytes[i])%65521;b=(b+a)%65521;}
#ifdef _WIN32
 if(_setmode(_fileno(stdout),_O_BINARY)<0)return 1;
#endif
 printf("adler32=%"PRIu64"\n",b*65536+a);free(bytes);return 0;
}
