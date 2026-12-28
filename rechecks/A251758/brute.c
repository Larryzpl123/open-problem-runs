#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
int main(int c,char**v){ int N=atoi(v[1]), K=atoi(v[2]); long cnt=0;
 for(u64 n=2;n<(u64)N;n++){ u64 D[2000]; int nd=0,hi=0; u64 H[2000];
   for(u64 d=1;d*d<=n;d++) if(n%d==0){ D[nd++]=d; if(d*d!=n) H[hi++]=n/d; }
   for(int i=hi-1;i>=0;i--) D[nd++]=H[i];
   u128 s=0; for(int i=0;i+1<nd;i++) s+=(u128)D[i]*D[i+1]; u128 n2=(u128)n*n;
   if((u128)K*s<=n2 && n2<(u128)(K+1)*s && nd>2) cnt++; }
 printf("%ld\n",cnt); }
