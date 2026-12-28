// Find all pairs (q,q+2), q+2 <= N, with both q and q+2 proper prime powers p^a (a>=2).
// Every such pair has at least one exponent >=3 (two squares never differ by 2).
// So: for every y = p^a with a>=3, y <= N, check y-2 and y+2 for being a proper prime power.
// Usage: ./a113609 P3max   (cubes p^3 for primes p <= P3max; N = P3max^3)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int mr(u64 n,u64 a){u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}u64 x=powmod(a,d,n);if(x==1||x==n-1)return 1;for(int i=1;i<s;i++){x=mulmod(x,x,n);if(x==n-1)return 1;}return 0;}
static int isprime(u64 n){ if(n<2)return 0; static const int sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%sp[i]==0)return n==(u64)sp[i];} if(n<1369)return 1;
  static const u64 B[]={2,325,9375,28178,450775,9780504,1795265022};
  for(int i=0;i<7;i++){u64 a=B[i]%n; if(a==0)continue; if(!mr(n,a))return 0;} return 1;}
static void pr(u128 x){char b[64];int i=63;b[i]=0;if(!x){b[--i]='0';}while(x){b[--i]='0'+(int)(x%10);x/=10;}printf("%s",b+i);}
// integer k-th root floor
static u128 ipow(u64 b,int k){u128 r=1;for(int i=0;i<k;i++)r*=b;return r;}
static u64 iroot(u128 x,int k){ long double est=powl((long double)x,1.0L/k); u64 r=(u64)est; if(r>2)r-=2; else r=0;
  // increase while (r+1)^k <= x ; guard overflow by checking with long double first
  while(1){ long double t=powl((long double)(r+1),k); if(t>(long double)x*1.01L+10) break; if(ipow(r+1,k)<=x) r++; else break;}
  return r;}
// return exponent a>=2 if x = p^a with p prime, storing p; else 0. kmax limits exponents to check
static int proper_pp(u128 x,u64*base){ if(x<4) return 0; int kmax=0; u128 t=x; while(t>1){t>>=1;kmax++;}
  for(int k=2;k<=kmax;k++){ u64 r=iroot(x,k); if(r>=2 && ipow(r,k)==x && isprime(r)){*base=r;return k;} } return 0;}
static u64 N_hi; static u128 NN;
static long long npairs=0;
static void check(u128 y,u64 p,int a){
  for(int s=-1;s<=1;s+=2){ u128 z = s<0? y-2 : y+2; u64 b; int e=proper_pp(z,&b);
    if(e){ npairs++; printf("PAIR "); if(s<0){pr(z);printf(" (%llu^%d), ",(unsigned long long)b,e);pr(y);printf(" (%llu^%d)\n",(unsigned long long)p,a);}
      else {pr(y);printf(" (%llu^%d), ",(unsigned long long)p,a);pr(z);printf(" (%llu^%d)\n",(unsigned long long)b,e);} fflush(stdout);} } }
// fast check used for cubes: y±2 square of prime, or in high-power set (exponent>=4) handled by proper_pp only when needed
static u128 *H; static long nH=0;
static int cmp(const void*a,const void*b){u128 x=*(u128*)a,y=*(u128*)b;return x<y?-1:x>y;}
static int inH(u128 z){long lo=0,hi=nH-1;while(lo<=hi){long m=(lo+hi)/2;if(H[m]==z)return 1;if(H[m]<z)lo=m+1;else hi=m-1;}return 0;}
static int issq(u128 z,u64*r){ long double e=sqrtl((long double)z); u64 s=(u64)e; while((u128)s*s>z)s--; while((u128)(s+1)*(s+1)<=z)s++; *r=s; return (u128)s*s==z;}
int main(int c,char**v){ u64 P=strtoull(v[1],0,10); NN=(u128)P*P*P; 
  // small primes up to sqrt(P) for segmented sieve, also used to build H (exponent>=4: base <= N^(1/4))
  u64 Q4=iroot(NN,4)+1; u64 L=(u64)sqrtl((long double)P)+2; if(L<Q4) L=Q4; 
  char*s=calloc(L+1,1); u64*ps=malloc(sizeof(u64)*(L/2+10)); long np=0;
  for(u64 i=2;i<=L;i++){ if(!s[i]){ps[np++]=i; for(u64 j=i*i;j<=L;j+=i)s[j]=1;} }
  // build H: p^a, a>=4, <= NN+2
  H=malloc(sizeof(u128)*4000000); 
  for(long i=0;i<np;i++){ u64 p=ps[i]; u128 x=(u128)p*p*p*p; if(x>NN+2)break; int a=4; while(x<=NN+2){ H[nH++]=x; check(x,p,a); if(x> (NN+2)/p) break; x*=p; a++; } }
  // exponents a>=4 with p=2 included above (p=2 gives even numbers; harmless)
  qsort(H,nH,sizeof(u128),cmp);
  fprintf(stderr,"H size %ld, Q4=%llu\n",nH,(unsigned long long)Q4);
  // cubes: segmented sieve over [2,P]
  u64 seg=1<<24; char*sv=malloc(seg); long long ncubes=0;
  for(u64 lo=2; lo<=P; lo+=seg){ u64 hi=lo+seg-1; if(hi>P)hi=P; memset(sv,0,seg);
    for(long i=0;i<np;i++){u64 p=ps[i]; if(p*p>hi)break; u64 st=(lo+p-1)/p*p; if(st<p*p)st=p*p; for(u64 j=st;j<=hi;j+=p) sv[j-lo]=1;}
    for(u64 n=lo;n<=hi;n++) if(!sv[n-lo]){ u64 p=n; ncubes++; u128 y=(u128)p*p*p; u64 r;
      // y-2, y+2: square of prime? (cube impossible: cubes never differ by 2 except -1,1) in H?
      if(y>2){ u128 z=y-2; if((issq(z,&r)&&isprime(r)) || inH(z)) check(y,p,3);} 
      { u128 z=y+2; if((issq(z,&r)&&isprime(r)) || inH(z)) check(y,p,3);} }
  }
  printf("DONE P=%llu N=",(unsigned long long)P); pr(NN); printf(" cubes=%lld Hsize=%ld pairs_reported=%lld\n",ncubes,nH,npairs);
}
