// find powerful P <= B with prod_{p^e || P} sigma(p^e)/(p^e+1) == 2  (filter in long double, print candidates)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64; typedef long double ld;
int np; u64 *pr; ld B; long long found=0, nodes=0;
u64 stackp[64]; int stacke[64]; int sd=0;
ld Lp; long long nearleaf=0;
ld maxfac(ld R, int i){ // upper bound on extra ratio using primes pr[i..] with product of squares <= R
  ld f=1; ld rem=R; for(int j=i;j<np;j++){ ld q=pr[j]; if(q*q>rem) break; rem/= q*q; f*= q/(q-1); }
  { ld L2=Lp*Lp; while(rem>=L2){ rem/=L2; f*= Lp/(Lp-1);} } return f; }
void dfs(int i, ld P, ld r){
  nodes++;
  if(fabsl(r-2)<1e-15L*4){ found++; printf("cand"); for(int k=0;k<sd;k++) printf(" %llu^%d",stackp[k],stacke[k]); printf("\n"); fflush(stdout); }
  if(r>2+1e-12L) return;
  ld R=B/P;
  { ld f=1, rem=R, L2=Lp*Lp; while(rem>=L2){rem/=L2; f*=Lp/(Lp-1);} if(f>1 && r*f>=2-1e-12L){ nearleaf++; if(nearleaf<=20){printf("NEAR r=%.20Lf P=%.6Le",r,P); for(int k=0;k<sd;k++) printf(" %llu^%d",stackp[k],stacke[k]); printf("\n");} } }
  for(int j=i;j<np;j++){
    ld q=pr[j]; if(q*q>R) break;
    if(r*maxfac(R,j) < 2-1e-12L) break;   // primes are increasing: bound only gets worse
    ld pe=q*q; ld s=1+q+q*q; int e=2;
    while(pe<=R){ ld rr=r*s/(pe+1); stackp[sd]=pr[j]; stacke[sd]=e; sd++; dfs(j+1,P*pe,rr); sd--; pe*=q; s+=pe; e++; }
  }
}
int main(int c,char**v){ B=powl(10,atof(v[1])); u64 L=(u64)sqrtl(B)+2; if(L>200000000ULL) L=200000000ULL;
  char*s=calloc(L+1,1); pr=malloc(sizeof(u64)*(L/2+100)); np=0; for(u64 i=2;i<=L;i++) if(!s[i]){pr[np++]=i; for(u64 j=i*i;j<=L;j+=i) s[j]=1;}
  Lp=(ld)pr[np-1]; dfs(0,1,1); fprintf(stderr,"B=1e%s nearleaf(large-prime completions possible)=%lld nodes=%lld candidates=%lld (prime list to %llu)\n",v[1],nearleaf,nodes,found,L); }
