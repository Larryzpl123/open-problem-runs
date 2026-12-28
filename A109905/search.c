// For n in [lo,hi): find whether some k in [1,n/2] gives k(n-k)+1 prime. Print n if none.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int mr(u64 n,u64 a){u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}u64 x=powmod(a,d,n);if(x==1||x==n-1)return 1;for(int i=1;i<s;i++){x=mulmod(x,x,n);if(x==n-1)return 1;}return 0;}
static const int sp[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
static int isprime(u64 n){ if(n<2)return 0; if(n%2==0)return n==2;
  for(int i=0;i<24;i++){if(n%sp[i]==0)return n==(u64)sp[i];}
  if(n<10000)return 1;
  static const u64 B[]={2,325,9375,28178,450775,9780504,1795265022};
  for(int i=0;i<7;i++){u64 a=B[i]%n; if(a==0)continue; if(!mr(n,a))return 0;} return 1;}
int main(int c,char**v){u64 lo=strtoull(v[1],0,10),hi=strtoull(v[2],0,10);u64 maxk=0,maxkn=0,cnt=0;
 for(u64 n=lo;n<hi;n++){u64 K=n/2;int found=0;u64 step=(n%2==0)?2:1;u64 k=(n%2==0)?2:1; if(n==2){found=1;}
  for(;k<=K;k+=step){u128 val=(u128)k*(n-k)+1; if(val>>64){fprintf(stderr,"overflow n=%llu\n",(unsigned long long)n);exit(2);}
   if(isprime((u64)val)){found=1;break;}}
  if(!found){printf("ZERO %llu\n",(unsigned long long)n);fflush(stdout);}
  else if(k>maxk){maxk=k;maxkn=n;}
  cnt++;}
 printf("DONE %llu %llu checked=%llu maxfirstk=%llu at n=%llu\n",(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)cnt,(unsigned long long)maxk,(unsigned long long)maxkn);}
