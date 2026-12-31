// Exhaustive search for n in [1,N] with a(n-1) = rad(n+1), A195441.
// a(n-1) = prod of primes p <= Bn=(n+1)/(2+((n-1)&1)) with s_p(n) >= p (Kellner-Sondow).
// n solution  <=>  n+1 composite and no prime p<=Bn with s_p(n)>=p and p !| n+1.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 *bm; static u64 BMAX; // bit i set <=> 2i+1 prime, 2i+1 <= BMAX
static inline int isp(u64 x){ if(x<2) return 0; if(x==2) return 1; if(!(x&1)) return 0; u64 i=x>>1; return (bm[i>>6]>>(i&63))&1; }
static void sieve(u64 M){
  BMAX=M; u64 nb=(M>>1)+1; bm=malloc(((nb>>6)+2)*8); memset(bm,0xff,((nb>>6)+2)*8);
  bm[0]&=~1ULL; // 1 not prime
  u64 r=(u64)sqrtl((long double)M)+1;
  // small sieve
  char *sm=calloc(r+1,1); 
  for(u64 i=2;i*i<=r;i++) if(!sm[i]) for(u64 j=i*i;j<=r;j+=i) sm[j]=1;
  const u64 SEG=1ULL<<21; // in odd-indices
  for(u64 lo=0; lo<nb; lo+=SEG){
    u64 hi=lo+SEG; if(hi>nb) hi=nb;
    for(u64 p=3;p<=r;p+=2){ if(sm[p]) continue;
      u64 s=p*p; if(s>2*hi+1) break;
      u64 si=s>>1; if(si<lo){ u64 d=(lo-si+p-1)/p; si+=d*p; }
      for(u64 i=si;i<hi;i+=p) bm[i>>6]&=~(1ULL<<(i&63));
    }
  }
  // clear bits beyond nb
  for(u64 i=nb;i<((nb>>6)+1)*64;i++) bm[i>>6]&=~(1ULL<<(i&63));
  free(sm);
}
static u64 *smallp; static u64 nsmall;
static int sp_ge(u64 n,u64 p){ u64 s=0; while(n){ s+=n%p; n/=p; if(s>=p) return 1;} return s>=p; }
static int mr(u64 n){ // deterministic MR for 64-bit
  if(n<2) return 0; static const u64 bs[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ if(n==bs[i]) return 1; if(n%bs[i]==0) return 0; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ u64 a=bs[i],x=1,b=a%n,e=d; while(e){ if(e&1) x=(u128)x*b%n; b=(u128)b*b%n; e>>=1; }
    if(x==1||x==n-1) continue; int ok=0; for(int r=1;r<s;r++){ x=(u128)x*x%n; if(x==n-1){ok=1;break;} } if(!ok) return 0; }
  return 1;
}
static inline int prime_any(u64 x){ return x<=BMAX? isp(x): mr(x); }
// exact check
static int exact(u64 n){
  if(n<1) return 0;
  if(prime_any(n+1)) return 0;
  u64 Bn=(n+1)/(2+((n-1)&1));
  // primes with p*p<=n
  for(u64 i=0;i<nsmall;i++){ u64 p=smallp[i]; if(p*p>n) break; if(p>Bn) break;
    if(sp_ge(n,p) && (n+1)%p) return 0; }
  // two-digit primes
  for(u64 k=2;k*k<=n;k++){ u64 j=(k+1-(n%(k+1)))%(k+1); if(j<1) continue; u64 p=(n+j)/(k+1);
    if(p*p<=n || p>Bn || !prime_any(p)) continue;
    u64 s=n/p + n%p; if(s>=p && (n+1)%p) return 0; }
  return 1;
}
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10); u64 K=argc>2?strtoull(argv[2],0,10):400;
  u64 START=argc>3?strtoull(argv[3],0,10):1;
  sieve(N/3+10);
  { u64 r=(u64)sqrtl((long double)N)+2; smallp=malloc(sizeof(u64)*(r)); nsmall=0; for(u64 x=2;x<=r;x++) if(isp(x)) smallp[nsmall++]=x; }
  fprintf(stderr,"sieve done\n");
  const u64 B=1ULL<<22; u64 nblocks=(N-START)/B+1; u64 surv_total=0;
  #pragma omp parallel for schedule(dynamic,1) reduction(+:surv_total)
  for(u64 bi=0;bi<nblocks;bi++){
    u64 L=START+bi*B, H=L+B; if(H>N+1) H=N+1; if(L>=H) continue;
    unsigned char *alive=malloc(H-L); memset(alive,1,H-L);
    for(u64 k=2;k<=K;k++){
      // p with (k+1)p - k <= H-1 and (k+1)p - 2 >= L
      u64 plo=(L+2+k)/(k+1); u64 phi=(H-1+k)/(k+1); if(plo<=k) plo=k+1;
      if(plo<3) plo=3; if(!(plo&1)) plo++;
      u64 i0=plo>>1, i1=phi>>1; if(phi<plo) continue;
      for(u64 w=i0>>6; w<=(i1>>6); w++){ u64 word=bm[w];
        if(w==(i0>>6)) word&= ~0ULL<<(i0&63);
        if(w==(i1>>6) && (i1&63)!=63) word&= (1ULL<<((i1&63)+1))-1;
        while(word){ u64 i=(w<<6)+__builtin_ctzll(word); word&=word-1; u64 p=2*i+1;
          u64 a=(k+1)*p-k, b=(k+1)*p-2; if(a<L) a=L; if(b>H-1) b=H-1;
          if(a<16){ for(u64 n=a;n<=b;n++){ u64 Bn=(n+1)/(2+((n-1)&1)); if(p<=Bn) alive[n-L]=0; } }
          else if(a<=b) memset(alive+(a-L),0,b-a+1);
        }
      }
    }
    for(u64 n=L;n<H;n++) if(alive[n-L]){ surv_total++; if(exact(n)){
      #pragma omp critical
      { printf("SOLUTION %llu\n",(unsigned long long)n); fflush(stdout);} } }
    free(alive);
    if(bi%256==0){
      #pragma omp critical
      { fprintf(stderr,"block %llu/%llu L=%llu\n",(unsigned long long)bi,(unsigned long long)nblocks,(unsigned long long)L); }
    }
  }
  printf("done N=%llu K=%llu survivors=%llu\n",(unsigned long long)N,(unsigned long long)K,(unsigned long long)surv_total);
}
