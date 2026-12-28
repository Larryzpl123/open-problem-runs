/* Method 2: no group theory from GAP beyond the presentation itself.
   Builds the full multiplication table from the output of export.g, proves it is a
   group table, then evaluates both sides of the question element by element.
   Also checks the lemma: 2^ceil(d/2) divides the number of x with x^2 = 1.
   gcc -O3 table_check.c && ./a.out < p.txt > t.txt
   Output has the same format as structural.g: order id hyp d z */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned char M[256][256];
static int lg(int x){ int r=0; while((1<<r)<x) r++; if((1<<r)!=x){fprintf(stderr,"not a power of 2\n");exit(1);} return r; }
int main(void){
  int N,id,n;
  while(scanf("%d %d %d",&N,&id,&n)==3){
    int sq[8], cj[8][8];
    if(n<1||n>8||N!=1<<n){fprintf(stderr,"bad input %d %d\n",N,id);return 1;}
    for(int a=0;a<n;a++){ if(scanf("%d",&sq[a])!=1) return 1;
      for(int b=a+1;b<n;b++) if(scanf("%d",&cj[a][b])!=1) return 1; }
    /* H_a = <g_a..g_n>, built from the bottom up. Elements of H_a have bits >= a. */
    M[0][0]=0;
    for(int a=n-1;a>=0;a--){
      int s=1<<(a+1), g=1<<a; unsigned char c[256];
      if(sq[a]%s){fprintf(stderr,"bad power %d %d\n",N,id);return 1;}
      for(int v=0;v<N;v+=s){ int r=0;            /* c[v] = v^(g_a) */
        for(int b=a+1;b<n;b++) if(v>>b&1){
          if(cj[a][b]%s){fprintf(stderr,"bad conjugate %d %d\n",N,id);return 1;}
          r=M[r][cj[a][b]]; }
        c[v]=r; }
      for(int v=0;v<N;v+=s) for(int w=0;w<N;w+=s){
        int vw=M[v][w], cvw=M[c[v]][w];
        M[v|g][w]=vw|g;                          /* g v w       */
        M[v][w|g]=cvw|g;                         /* g v^g w     */
        M[v|g][w|g]=M[sq[a]][cvw];               /* g^2 v^g w   */
      }
    }
    /* Group axioms. Latin square + identity + Light's associativity test on the g_k
       (every element is a product of the g_k, checked through the normal form). */
    for(int x=0;x<N;x++){
      char r[256]={0},q[256]={0};
      if(M[x][0]!=x||M[0][x]!=x){fprintf(stderr,"identity %d %d\n",N,id);return 1;}
      for(int y=0;y<N;y++){ r[M[x][y]]=1; q[M[y][x]]=1; }
      for(int y=0;y<N;y++) if(!r[y]||!q[y]){fprintf(stderr,"latin %d %d\n",N,id);return 1;}
      int p=0; for(int k=0;k<n;k++) if(x>>k&1) p=M[p][1<<k];
      if(p!=x){fprintf(stderr,"normal form %d %d\n",N,id);return 1;}
    }
    for(int k=0;k<n;k++) for(int x=0;x<N;x++){ int xg=M[x][1<<k];
      for(int y=0;y<N;y++) if(M[xg][y]!=M[x][M[1<<k][y]]){fprintf(stderr,"assoc %d %d\n",N,id);return 1;} }
    /* The question itself. */
    int hyp=1, zinv=1, t=0; char S[256]={0}; int L[256], m=0;
    for(int x=0;x<N;x++){
      t+=M[x][x]==0;
      int central=1; for(int y=0;y<N&&central;y++) central=M[x][y]==M[y][x];
      if(x&&M[x][x]==0){ if(central) zinv++; else hyp=0; }
    }
    /* G^2: closure of {1} under right multiplication by squares */
    S[0]=1; L[m++]=0;
    for(int i=0;i<m;i++) for(int x=0;x<N;x++){ int t=M[L[i]][M[x][x]]; if(!S[t]){S[t]=1;L[m++]=t;} }
    if(t%(1<<(lg(N/m)+1)/2)){fprintf(stderr,"lemma fails %d %d\n",N,id);return 1;}
    printf("%d %d %d %d %d\n",N,id,hyp,lg(N/m),lg(zinv));  /* rank Z = log2 |Omega_1(Z)| */
  }
  return 0;
}
