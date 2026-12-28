// Search integers z with |z^3+1| powerful, via a=z+1, b=a^2-3a+3, gcd(a,b)|3.
// Enumerate |a| = 3^e * u^2 v^3 (v squarefree, gcd(uv,3)=1), |a|<=A. Rigorous for b<=T^5.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128;
static uint32_t *pr; static int np;
static uint64_t isqrt128(u128 x, int *exact){ long double d=sqrtl((long double)x); u128 s=(u128)d; while(s*s>x)s--; while((s+1)*(s+1)<=x)s++; *exact=(s*s==x); return (uint64_t)s;}
static int iscube(u128 x){ long double d=cbrtl((long double)x); u128 c=(u128)d; if(c>2)c-=2; while(c*c*c<x)c++; return c*c*c==x;}
static long long tested=0, found=0;
static void test(long long a){ // a = z+1, nonzero
  tested++;
  u128 A=(a<0)?(u128)(-(__int128)a):(u128)a;
  __int128 bb=(__int128)a*a-3*(__int128)a+3; u128 b=(u128)bb;
  if(a%3==0){ if(b%3) {printf("BUG\n");exit(1);} b/=3; if(b%3==0){printf("BUG2\n");exit(1);} }
  uint64_t am=(uint64_t)(a<0?-a:a);
  for(int i=0;i<np;i++){ uint32_t p=pr[i]; uint64_t r=am%p; if(a<0) r=(p-r)%p;
    uint64_t v=(r*r+3*p-3*r+3)%p; // a^2-3a+3 mod p
    if(v==0){ if(b%p){ /* only when p | b' ; b'=b or b/3, p!=3 so same */ printf("BUG3\n");exit(1);} b/=p; if(b%p) return; while(b%p==0) b/=p; }
  }
  int ex; if(b==1){goto ok;} isqrt128(b,&ex); if(ex||iscube(b)) goto ok; return;
 ok: found++; printf("FOUND z=%lld (a=%lld)\n",a-1,a); fflush(stdout);
}
int main(int argc,char**argv){
  double Ad=atof(argv[1]); long long A=(long long)Ad;
  // T = (b_max)^(1/5), b_max ~ A^2 (b'<=b<=A^2+3A+3)
  double bmax=(Ad+2)*(Ad+2); uint32_t T=(uint32_t)pow(bmax,0.2)+2;
  char *s=calloc(T+1,1); pr=malloc(sizeof(uint32_t)*(T/2+10)); np=0;
  for(uint32_t i=2;i<=T;i++) if(!s[i]){ if(i%3==1) pr[np++]=i; for(uint64_t j=(uint64_t)i*i;j<=T;j+=i) s[j]=1; }
  fprintf(stderr,"A=%lld T=%u primes(1mod3)=%d\n",A,T,np);
  long long vmax=(long long)cbrt(Ad)+2;
  // squarefree sieve up to vmax
  char *sqf=malloc(vmax+1); for(long long i=0;i<=vmax;i++) sqf[i]=1;
  for(long long d=2;d*d<=vmax;d++) for(long long j=d*d;j<=vmax;j+=d*d) sqf[j]=0;
  for(long long v=1;v<=vmax;v++){ if(!sqf[v]||v%3==0) continue; __int128 v3=(__int128)v*v*v; if(v3>A) break;
    for(long long u=1;;u++){ if(u%3==0) continue; __int128 m=v3*u*u; if(m>A) break;
      for(__int128 t=m; t<=A; t*=3){ test((long long)t); test(-(long long)t); }
    }
  }
  fprintf(stderr,"tested=%lld found=%lld\n",tested,found); printf("tested=%lld found=%lld\n",tested,found);
}
