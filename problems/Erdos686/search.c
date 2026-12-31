// Search P(m,k) = N * P(n,k), P(x,k)=(x+1)...(x+k), m>=n+k.
// Track D = sum log(m+i) - sum log(n+i) - log N via increments.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static const uint64_t P1=0xFFFFFFFFFFFFFFC5ULL, P2=0xFFFFFFFFFFFFFF43ULL;
static uint64_t mm(uint64_t a,uint64_t b,uint64_t p){return (uint64_t)((u128)a*b%p);}
static int check(uint64_t N,long k,uint64_t n,uint64_t m){
  const uint64_t ps[2]={P1,P2};
  for(int t=0;t<2;t++){uint64_t p=ps[t],a=N%p,b=1;
    for(long i=1;i<=k;i++){a=mm(a,(n+i)%p,p);b=mm(b,(m+i)%p,p);}
    if(a!=b) return 0;}
  return 1;}
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10); long k0=atol(argv[2]),k1=atol(argv[3]);
  double cA=atof(argv[4]); double nabs=atof(argv[5]); // n_max = n_min + cA*k^2 + nabs
  long stride=argc>6?atol(argv[6]):1, off=argc>7?atol(argv[7]):0;
  double lN=log((double)N); unsigned long long steps=0,cands=0;
  for(long k=k0+off;k<=k1;k+=stride){
    // n_min: smallest n with P(n+k)/P(n) <= N, i.e. sum log1p(k/(n+i)) <= lN
    uint64_t lo=0,hi=1; 
    for(;;){double s=0;for(long i=1;i<=k;i++)s+=log1p((double)k/(hi+i)); if(s<=lN)break; hi*=2;}
    while(lo<hi){uint64_t mid=(lo+hi)/2;double s=0;for(long i=1;i<=k;i++)s+=log1p((double)k/(mid+i)); if(s<=lN)hi=mid;else lo=mid+1;}
    uint64_t n=lo>0?lo-1:0, nmax=lo+(uint64_t)(cA*k*(double)k+nabs);
    uint64_t m=n+k; // D for (n,m)
    double D=-lN; for(long i=1;i<=k;i++) D+=log((double)(m+i)/(double)(n+i));
    for(;n<=nmax;n++){
      if(n>lo-1||n==0){ }
      // advance m while D<0
      double last=0; while(D<0){ last=log1p((double)k/(double)(m+1)); D+=last; m++; steps++; }
      // now D>=0 with m minimal-ish; check m and m-1 candidates
      double gap=(double)k/(double)(m+1);
      if(last>0 && fabs(D-last)<1e-6*last && m-1>=n+k){cands++; if(check(N,k,n,m-1)) {printf("SOL N=%llu k=%ld n=%llu m=%llu\n",(unsigned long long)N,k,(unsigned long long)n,(unsigned long long)(m-1));fflush(stdout);}}
      if(D<1e-6*gap && m>=n+k){cands++; if(check(N,k,n,m)) {printf("SOL N=%llu k=%ld n=%llu m=%llu\n",(unsigned long long)N,k,(unsigned long long)n,(unsigned long long)m);fflush(stdout);}}
      // move n -> n+1: D -= log((n+k+1)/(n+1))
      D-=log1p((double)k/(double)(n+1)); steps++;
    }
    if(k%50==0||k<=12){fprintf(stderr,"N=%llu k=%ld nmin=%llu nmax=%llu steps=%llu cands=%llu\n",(unsigned long long)N,k,(unsigned long long)lo,(unsigned long long)nmax,steps,cands);}
  }
  fprintf(stderr,"DONE N=%llu steps=%llu cands=%llu\n",(unsigned long long)N,steps,cands);
}
