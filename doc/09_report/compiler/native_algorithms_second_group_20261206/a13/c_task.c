#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#pragma STDC FP_CONTRACT OFF
double c_dot(const double*left,const double*right,size_t n){
 double total=0.0;
 for(size_t i=0;i<n;++i)total=total+left[i]*right[i];
 return total;
}
int64_t c_task(size_t n){
 double*left=malloc(n*sizeof(*left)),*right=malloc(n*sizeof(*right));
 if(n&&(!left||!right))abort();
 for(size_t i=0;i<n;++i)left[i]=(double)((int64_t)(i%31)-15)/8.0;
 for(size_t i=0;i<n;++i)right[i]=(double)((int64_t)(i*7%29)-14)/16.0;
 double total=c_dot(left,right,n);
 free(left);free(right);
 return (int64_t)(total*128.0);
}
