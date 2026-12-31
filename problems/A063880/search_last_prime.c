// prefix P0 (powerful, <= B, primes <= L) with exact ratio u/v < 2; solve exactly for one more prime q^2 or q^3 (q arbitrary)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128; typedef long double ld;
int np; u64*pr; ld B; long long nodes=0, sols=0, tested=0;
u64 sp[64]; int se[64]; int sd=0;
u128 gcd128(u128 a,u128 b){while(b){u128 t=a%b;a=b;b=t;}return a;}
u128 isqrt128(u128 n){ if(!n) return 0; u128 x=(u128)sqrtl((ld)n); while(x*x>n) x--; while((x+1)*(x+1)<=n) x++; return x; }
u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
u64 pw(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
int isprime(u64 n){ if(n<2)return 0; static const u64 W[12]={2,3,5,7,11,13,17,19,23,29,31,37}; for(int t=0;t<12;t++){ u64 p=W[t]; if(n%p==0) return n==p; } u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(int t=0;t<12;t++){ u64 a=W[t]; u64 x=pw(a,d,n); if(x==1||x==n-1)continue; int ok=0; for(int i=1;i<s;i++){x=mulmod(x,x,n); if(x==n-1){ok=1;break;}} if(!ok) return 0;} return 1; }
void report(u64 q,int e){ sols++; printf("SOLUTION"); for(int k=0;k<sd;k++) printf(" %llu^%d",sp[k],se[k]); printf(" %llu^%d\n",q,e); fflush(stdout); }
int inprefix(u64 q){ for(int k=0;k<sd;k++) if(sp[k]==q) return 1; return 0; }
void trylast(u128 u,u128 v){ // need factor F = 2v/u = 1 + a/b with a=2v-u, b=u
  if(2*v<=u) return; u128 a=2*v-u, b=u, g=gcd128(a,b); a/=g; b/=g; tested++;
  // e=2: a q^2 - b q + a = 0 ; disc = b^2 - 4a^2
  if(b>2*a){ u128 D=b*b-4*a*a, s=isqrt128(D); if(s*s==D){ for(int sg=-1;sg<=1;sg+=2){ u128 num= sg<0? b-s : b+s; if(num%(2*a)==0){ u128 q=num/(2*a); if(q>1 && q<((u128)1<<63) && isprime((u64)q) && !inprefix((u64)q)) report((u64)q,2);} } } }
  // e=3: r = 1 + q/(q^2-q+1): a q^2 - (a+b) q + a = 0 ; disc = (a+b)^2 - 4a^2
  { u128 c=a+b; if(c>2*a){ u128 D=c*c-4*a*a, s=isqrt128(D); if(s*s==D){ for(int sg=-1;sg<=1;sg+=2){ u128 num= sg<0? c-s : c+s; if(num%(2*a)==0){ u128 q=num/(2*a); if(q>1 && q<((u128)1<<63) && isprime((u64)q) && !inprefix((u64)q)) report((u64)q,3);} } } } }
}
void dfs(int i, ld P, u128 u, u128 v){
  nodes++; if(sd>0) trylast(u,v);
  if((ld)u >= 2*(ld)v) return;
  ld R=B/P;
  for(int j=i;j<np;j++){ ld q=pr[j]; if(q*q>R) break;
    u128 pe=(u128)pr[j]*pr[j], s=1+(u128)pr[j]+pe; int e=2;
    while((ld)pe<=R){ u128 nu=u*s, nv=v*(pe+1), g=gcd128(nu,nv); nu/=g; nv/=g; sp[sd]=pr[j]; se[sd]=e; sd++; dfs(j+1,P*(ld)pe,nu,nv); sd--; pe*=pr[j]; s+=pe; e++; }
  }
}
int main(int c,char**v){ B=powl(10,atof(v[1])); u64 L=(u64)sqrtl(B)+2; char*s=calloc(L+1,1); pr=malloc(sizeof(u64)*(L/2+100)); np=0;
  for(u64 i=2;i<=L;i++) if(!s[i]){pr[np++]=i; for(u64 j=i*i;j<=L;j+=i) s[j]=1;}
  dfs(0,1,1,1); fprintf(stderr,"prefix bound 1e%s: nodes=%lld prefixes tested=%lld solutions=%lld\n",v[1],nodes,tested,sols); }
