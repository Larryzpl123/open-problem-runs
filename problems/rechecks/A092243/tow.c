// Prime gap tug of war, A092243. Index n: p_1=2 (OEIS 1-indexed), gap g_k = p_{k+1}-p_k, a(1)=0,
// a(n)=a(n-1)+sign(g_n - g_{n-1}). Equivalent to Lean (0-indexed primes, primeGap k = p_k - p_{k-1}).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef uint64_t u64;
int main(int argc,char**argv){
  u64 LIMIT=strtoull(argv[1],0,10);
  u64 SEG=1<<21; // odd numbers per segment -> covers 2*SEG range
  u64 sq=(u64)sqrtl((long double)LIMIT)+2;
  // small primes
  char*sm=calloc(sq+1,1); u64 *sp=malloc(sizeof(u64)*(sq/2+10)); u64 ns=0;
  for(u64 i=3;i<=sq;i+=2) if(!sm[i]){sp[ns++]=i; for(u64 j=i*i;j<=sq;j+=2*i) sm[j]=1;}
  u64 *nxt=malloc(sizeof(u64)*ns); // next odd multiple index
  for(u64 i=0;i<ns;i++){u64 p=sp[i]; nxt[i]=p*p;}
  unsigned char*seg=malloc(SEG);
  // state: primes 2,3 handled: n=2 means last prime p_2=3; prev gap g1=1
  u64 n=2, last=3; long long gprev=1; long long s=0; // a(1)=0; a(2) computed when gap g2 known
  // after we see next prime q: g_n = q-last ; a(n)=a(n-1)+sign(g_n-g_{n-1}); then n++
  long long maxs=0,mins=0; u64 lastpos=0, npos_after=0; long long maxafter=-1000000000; u64 maxafter_n=0;
  u64 maxafter2_n=0; long long maxafter2=-1000000000; // after 1e6
  int inrun=0; u64 runstart=0; long long runmax=0;
  FILE*runs=fopen(argv[2],"w");
  long long ck[]={2,3,4,9,72,41252,41253,100000,250000,261150,965562,0};
  time_t t0=time(0); u64 nextrep=1000000000ULL;
  for(u64 lo=5; lo<=LIMIT; lo+=2*SEG){ // lo odd
    u64 hi=lo+2*SEG; if(hi>LIMIT+1) hi=LIMIT+1;
    u64 cnt=(hi-lo+1)/2;
    memset(seg,0,cnt);
    for(u64 i=0;i<ns;i++){u64 p=sp[i]; u64 m=nxt[i]; if(m>=hi){ if(p*p>=hi) break; else continue;}
      if(m<lo){ u64 r=(lo+p-1)/p*p; if(!(r&1)) r+=p; m=r; }
      for(;m<hi;m+=2*p) seg[(m-lo)>>1]=1; nxt[i]=m; }
    for(u64 k=0;k<cnt;k++) if(!seg[k]){ u64 q=lo+2*k; if(q>LIMIT) break;
      long long g=(long long)(q-last);
      s += (g>gprev)-(g<gprev);
      // this is a(n)
      if(s>maxs)maxs=s; if(s<mins)mins=s;
      for(int c=0;ck[c];c++) if((u64)ck[c]==n) fprintf(stderr,"CHECK a(%llu)=%lld p_n=%llu\n",(unsigned long long)n,s,(unsigned long long)last);
      if(s>0){ lastpos=n; if(n>250000){npos_after++; if(!inrun){inrun=1;runstart=n;runmax=s;} if(s>runmax)runmax=s;} }
      else if(inrun){ fprintf(runs,"run %llu..%llu max %lld p_start=? \n",(unsigned long long)runstart,(unsigned long long)(n-1),runmax); fflush(runs); inrun=0; }
      if(n>250000 && s>maxafter){maxafter=s;maxafter_n=n;}
      if(n>1000000 && s>maxafter2){maxafter2=s;maxafter2_n=n;}
      gprev=g; last=q; n++;
    }
    if(hi>nextrep){ fprintf(stderr,"x=%llu n=%llu a=%lld min=%lld max=%lld lastpos=%llu maxafter250k=%lld@%llu maxafter1e6=%lld@%llu t=%lds\n",
      (unsigned long long)hi,(unsigned long long)n-1,s,mins,maxs,(unsigned long long)lastpos,maxafter,(unsigned long long)maxafter_n,maxafter2,(unsigned long long)maxafter2_n,(long)(time(0)-t0)); nextrep+=1000000000ULL; }
  }
  fprintf(stderr,"FINAL limit=%llu n=%llu (last prime %llu) a=%lld min=%lld max=%lld lastpos=%llu npos_after250k=%llu maxafter250k=%lld@%llu maxafter1e6=%lld@%llu t=%lds\n",
    (unsigned long long)LIMIT,(unsigned long long)n-1,(unsigned long long)last,s,mins,maxs,(unsigned long long)lastpos,(unsigned long long)npos_after,maxafter,(unsigned long long)maxafter_n,maxafter2,(unsigned long long)maxafter2_n,(long)(time(0)-t0));
  if(inrun) fprintf(runs,"run %llu..open max %lld\n",(unsigned long long)runstart,runmax);
  fclose(runs); return 0;}
