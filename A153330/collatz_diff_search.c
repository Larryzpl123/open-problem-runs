// a(n)=s(n+1)-s(n); also j = odd(n+1)-odd(n). Check: small |d|, zeros, and 6^j/2^d in (3/4,4/3).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <pthread.h>
typedef unsigned __int128 u128;
#define CB 28
#define CS (1ULL<<CB)
static uint16_t *S,*O;
static inline void calc(uint64_t n,int *s,int *o){
  if(n<CS){*s=S[n];*o=O[n];return;}
  u128 x=n; int st=0,od=0;
  while(x>=CS){ if(x&1){x=3*x+1;od++;} else x>>=1; st++; }
  *s=st+S[(uint64_t)x]; *o=od+O[(uint64_t)x];
}
static const double L3=1.5849625007211562, LB=0.41503749927884376; // log2 3, log2(4/3)
typedef struct{uint64_t lo,hi; uint64_t zeros; uint64_t cnt[64]; uint64_t cntn[64]; uint64_t viol; double minmarg; uint64_t argmin; uint64_t first[64],firstn[64];} job;
static void *work(void*p){
  job*J=p; int s0,o0,s1,o1; calc(J->lo,&s0,&o0);
  J->minmarg=9;
  for(uint64_t n=J->lo;n<J->hi;n++){
    calc(n+1,&s1,&o1);
    int d=s1-s0,j=o1-o0;
    if(d==0)J->zeros++;
    if(d>0&&d<64){J->cnt[d]++; if(!J->first[d])J->first[d]=n;}
    if(d<0&&d>-64){J->cntn[-d]++; if(!J->firstn[-d])J->firstn[-d]=n;}
    double t=j*L3-(d-j); // log2(3^j/2^(d-j)) = log2(6^j/2^d)
    double m=LB-fabs(t);
    if(m<=1e-9){ J->viol++; if(J->viol<20) fprintf(stderr,"viol n=%llu d=%d j=%d\n",(unsigned long long)n,d,j);}
    else if(m<J->minmarg){J->minmarg=m;J->argmin=n;}
    s0=s1;o0=o1;
  }
  return 0;
}
int main(int c,char**v){
  uint64_t lo=strtoull(v[1],0,10),hi=strtoull(v[2],0,10); int T=atoi(v[3]);
  S=malloc(CS*2);O=malloc(CS*2); S[0]=0;O[0]=0;S[1]=0;O[1]=0;
  for(uint64_t n=2;n<CS;n++){ u128 x=n;int st=0,od=0; while(x>=n){ if(x&1){x=3*x+1;od++;}else x>>=1; st++;} S[n]=st+S[(uint64_t)x];O[n]=od+O[(uint64_t)x];}
  job J[8]={0}; pthread_t th[8]; uint64_t step=(hi-lo)/T;
  for(int i=0;i<T;i++){J[i].lo=lo+i*step;J[i].hi=(i==T-1)?hi:lo+(i+1)*step;pthread_create(&th[i],0,work,&J[i]);}
  uint64_t z=0,viol=0,cnt[64]={0},cntn[64]={0},fi[64]={0},fin[64]={0};double mm=9;uint64_t am=0;
  for(int i=0;i<T;i++){pthread_join(th[i],0);z+=J[i].zeros;viol+=J[i].viol;if(J[i].minmarg<mm){mm=J[i].minmarg;am=J[i].argmin;}
    for(int k=0;k<64;k++){cnt[k]+=J[i].cnt[k];cntn[k]+=J[i].cntn[k];if(!fi[k]&&J[i].first[k])fi[k]=J[i].first[k];if(!fin[k]&&J[i].firstn[k])fin[k]=J[i].firstn[k];}}
  printf("range [%llu,%llu): zeros=%llu frac=%.6f viol=%llu minmargin=%.6f at n=%llu\n",(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)z,(double)z/(hi-lo),(unsigned long long)viol,mm,(unsigned long long)am);
  printf("|d|<=30 counts (d:count@first):\n");
  for(int k=1;k<=30;k++) printf(" +%d:%llu@%llu  -%d:%llu@%llu\n",k,(unsigned long long)cnt[k],(unsigned long long)fi[k],k,(unsigned long long)cntn[k],(unsigned long long)fin[k]);
}
