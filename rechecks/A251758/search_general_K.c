// Independent check: least x>=2 with floor(x^2/s(x)) == 8, s = sum of products of consecutive divisors. Search x < X.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128; typedef long double ld;
u64 X; int np; u64 *pr; long long leaves=0, hits=0; int ranout=0; int K=8; u64 found[64]; int nf=0;
int cmpu(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
// divisors maintained as array
void check(u64 n, u64*D, int nd){ // D sorted
  leaves++; if(nd<2) return;
  u128 s=0; for(int i=0;i+1<nd;i++) s+=(u128)D[i]*D[i+1];
  u128 n2=(u128)n*n; if((u128)K*s<=n2 && n2<(u128)(K+1)*s){ hits++; if(nf<64) found[nf++]=n; }
}
void dfs(u64 n, u64*D, int nd, int pi){
  check(n,D,nd);
  for(int j=pi;j<np;j++){
    u64 q=pr[j]; if((u128)n*q>=X) break;
    // divisors of n below q, consecutive pair sum L, largest d_j
    ld L=0; u64 dj=1; for(int i=0;i+1<nd && D[i+1]<q;i++){ L+=1.0L/((ld)D[i]*D[i+1]); dj=D[i+1]; }
    if(L>1.0L/K+1e-15L) break;                       // L only grows with q
    ld ub=L+1.0L/((ld)dj*q)+1.0L/q;
    if(ub<=1.0L/(K+1)-1e-15L){ if(q>n) break; else continue; }
    // add q^e
    u64 pe=1; int e=0;
    while((u128)n*pe*q<X){
      pe*=q; e++;
      int cap=nd*(e+1); u64*E=malloc(sizeof(u64)*cap); int ne=0;
      u64 f=1; for(int t=0;t<=e;t++){ for(int i=0;i<nd;i++) E[ne++]=D[i]*f; f*=q; }
      qsort(E,ne,sizeof(u64),cmpu);
      dfs(n*pe,E,ne,j+1); free(E);
    }
    if(j==np-1) ranout=1;
  }
}
int main(int c,char**v){ X=strtoull(v[1],0,10); u64 L=c>2?strtoull(v[2],0,10):2000000; char*sv=calloc(L+1,1); pr=malloc(sizeof(u64)*L); np=0;
  for(u64 i=2;i<=L;i++) if(!sv[i]){ if(i>=11) pr[np++]=i; for(u64 k=i*i;k<=L;k+=i) sv[k]=1; }
  K=c>3?atoi(v[3]):8; u64 D1[1]={1}; dfs(1,D1,1,0);
  printf("X=%llu leaves=%lld hits(a=8)=%lld ranout_prime_list=%d\n",X,leaves,hits,ranout);
  qsort(found,nf,sizeof(u64),cmpu); for(int i=0;i<nf;i++) printf("  hit %llu\n",found[i]); }
