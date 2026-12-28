// Search for n > nlo, k>=2, p = k*n+1 prime, with p^2 | Phi_n(n).
// Criterion (proved): p | Phi_n(n) with p not dividing n  <=> ord_p(n) = n (so p = 1 mod n).
// p | n never divides Phi_n(n) for n>1 (Phi_n(n) = Phi_n(0) = +-1 mod p).
// For p with ord_p(n)=n: v_p(Phi_n(n)) = v_p(n^n - 1). So witness <=> n^n = 1 mod p^2 and ord_p(n)=n.
// Usage: search nlo nhi_cap T kstart kend kstep   (n in (nlo, min(nhi_cap, T/k^2)])
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static inline u64 mulmod(u64 x,u64 y,u64 p){ // p < 2^62, x,y<p
  u128 pr=(u128)x*y; u64 q=(u64)((long double)x*(long double)y/(long double)p);
  __int128 r=(__int128)pr-(__int128)((u128)q*p);
  while(r<0) r+=p; while(r>=(__int128)p) r-=p; return (u64)r;}
static u64 powmod(u64 b,u64 e,u64 p){u64 r=1%p;b%=p;while(e){if(e&1)r=mulmod(r,b,p);b=mulmod(b,b,p);e>>=1;}return r;}
// mod p^2 via pair (a,b) = a + b p
static inline void mul2(u64 a1,u64 b1,u64 a2,u64 b2,u64 p,u64*ra,u64*rb){
  u128 pr=(u128)a1*a2; u64 d=(u64)((long double)a1*(long double)a2/(long double)p);
  __int128 c=(__int128)pr-(__int128)((u128)d*p);
  while(c<0){c+=p;d--;} while(c>=(__int128)p){c-=p;d++;}
  u64 b=(d%p + mulmod(a1,b2,p))%p; b=(b+mulmod(a2,b1,p))%p;
  *ra=(u64)c;*rb=b;}
static int pow_is_one_mod_p2(u64 n,u64 e,u64 p){ // n < p
  u64 ra=1,rb=0,ba=n,bb=0;
  while(e){if(e&1)mul2(ra,rb,ba,bb,p,&ra,&rb);mul2(ba,bb,ba,bb,p,&ba,&bb);e>>=1;}
  return ra==1&&rb==0;}
static int order_is_n(u64 n,u64 p){u64 m=n;for(u64 q=2;q*q<=m;q++){if(m%q==0){if(powmod(n,n/q,p)==1)return 0;while(m%q==0)m/=q;}}
  if(m>1&&powmod(n,n/m,p)==1)return 0; return 1;}
static int isprime_mr(u64 n){if(n<2)return 0;u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}for(int i=0;i<12;i++){u64 x=powmod(sp[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int j=1;j<s;j++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static u64 inv(u64 a,u64 m){long long t=0,nt=1,r=m,nr=a%m;while(nr){long long q=r/nr,tmp=t-q*nt;t=nt;nt=tmp;tmp=r-q*nr;r=nr;nr=tmp;}if(t<0)t+=m;return t;}
int main(int argc,char**argv){
  u64 nlo=strtoull(argv[1],0,10),ncap=strtoull(argv[2],0,10);double T=atof(argv[3]);
  long ks=atol(argv[4]),ke=atol(argv[5]),kst=atol(argv[6]);
  u64 pmax=2; for(long k=ks;k<=ke;k+=kst){double nh=T/((double)k*k); if(nh>(double)ncap)nh=(double)ncap; u64 v=(u64)((double)k*nh)+2; if(v>pmax)pmax=v;}
  u64 sq=1; while(sq*sq<=pmax) sq++;
  char*isc=calloc(sq+1,1); u64*pr=malloc(sizeof(u64)*(sq+1)); int np=0;
  for(u64 i=2;i<=sq;i++){if(!isc[i]){pr[np++]=i;for(u64 j=i*i;j<=sq;j+=i)isc[j]=1;}}
  const u64 S=1<<20; unsigned char*seg=malloc(S); u64*rq=malloc(sizeof(u64)*np);
  u64 nprimes=0,npass1=0,ncand=0;
  for(long k=ks;k<=ke;k+=kst){
    u64 nhi=(u64)(T/((double)k*k)); if(nhi>ncap)nhi=ncap; if(nhi<=nlo) continue;
    u64 pk=(u64)k*nhi+1; u64 lim=1; while(lim*lim<=pk) lim++;
    for(int i=0;i<np;i++){u64 q=pr[i]; if(k%q==0) rq[i]=(u64)-1; else rq[i]=(q-inv(k%q,q))%q;}
    for(u64 base=nlo+1;base<=nhi;base+=S){
      u64 len=S; if(base+len-1>nhi) len=nhi-base+1; memset(seg,0,len);
      for(int i=0;i<np&&pr[i]<lim;i++){u64 q=pr[i]; if(rq[i]==(u64)-1)continue;
        u64 st=(rq[i]+q-base%q)%q;
        for(u64 j=st;j<len;j+=q){ if((u64)k*(base+j)+1!=q) seg[j]=1; }}
      for(u64 j=0;j<len;j++) if(!seg[j]){u64 n=base+j,p=(u64)k*n+1; nprimes++;
        if(powmod(n,n,p)!=1) continue; npass1++;
        if(!pow_is_one_mod_p2(n,n,p)) continue;
        if(!order_is_n(n,p)) continue;
        ncand++; printf("CANDIDATE n=%llu k=%ld p=%llu prime=%d\n",(unsigned long long)n,k,(unsigned long long)p,isprime_mr(p)); fflush(stdout);}
    }
    if(k<20||k%100==0){fprintf(stderr,"k=%ld nhi=%llu primes=%llu pass1=%llu cand=%llu\n",k,(unsigned long long)nhi,(unsigned long long)nprimes,(unsigned long long)npass1,(unsigned long long)ncand);}
  }
  printf("DONE primes_tested=%llu pass_modp=%llu candidates=%llu\n",(unsigned long long)nprimes,(unsigned long long)npass1,(unsigned long long)ncand);
}
