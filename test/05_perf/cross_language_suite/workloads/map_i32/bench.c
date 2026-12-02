#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif
static int parse(const char*s,uint64_t max,uint64_t*out){if(!*s||(*s=='0'&&s[1]))return 0;uint64_t v=0;for(;*s;s++){if(*s<'0'||*s>'9')return 0;v=v*10+(uint64_t)(*s-'0');if(v>max)return 0;}*out=v;return 1;}
static size_t slot(const int32_t*keys,size_t cap,int32_t key){size_t i=(uint64_t)key*65599%cap;while(keys[i]!=-1&&keys[i]!=key)i=(i+1)%cap;return i;}
int main(int argc,char**argv){uint64_t n,q;if(argc!=3||!parse(argv[1],1000000,&n)||!parse(argv[2],1000000,&q))return 2;
 size_t cap=1;while(cap<=2*n)cap*=2;int32_t*keys=malloc(cap*sizeof(*keys));int32_t*vals=calloc(cap,sizeof(*vals));if(!keys||!vals){free(keys);free(vals);return 1;}
 for(size_t i=0;i<cap;i++)keys[i]=-1;
 for(uint64_t i=0;i<n;i++){int32_t k=(int32_t)(i*4);size_t j=slot(keys,cap,k);keys[j]=k;vals[j]=(int32_t)(i*3+7);}
 for(uint64_t i=0;i<n;i+=3)vals[slot(keys,cap,(int32_t)(i*4))]=(int32_t)(i*5+11);
 uint64_t h=0,m=0,d=0,f=0;for(uint64_t i=0;i<q;i++){int32_t k=n?(int32_t)(i*17%n*4):0;if(i%3==0)k++;size_t j=slot(keys,cap,k);int32_t v=-1;if(keys[j]==k){h++;v=vals[j];}else m++;d=(d*131+(uint64_t)(v+1))%1000000007;}
 for(uint64_t i=0;i<n;i++)f=(f*131+(uint64_t)(vals[slot(keys,cap,(int32_t)(i*4))]+1))%1000000007;
#ifdef _WIN32
 if(_setmode(_fileno(stdout),_O_BINARY)<0)return 1;
#endif
 printf("map_i32=%"PRIu64",%"PRIu64",%"PRIu64",%"PRIu64"\n",h,m,d,f);free(keys);free(vals);return 0;
}
