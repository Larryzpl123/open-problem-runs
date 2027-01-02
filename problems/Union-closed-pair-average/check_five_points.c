// All union-closed families on five labelled points that contain the empty set (1,385,552), and each of them without it.
// Exact check of Conjecture H (multiplied by the least common multiple of 1..32) and of Conjecture L.
// gcc -O2 check_five_points.c -o check_five_points && ./check_five_points     (about 20 seconds, 600 MB of memory)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint32_t fam;
static uint8_t *seen; static fam *Q; static uint64_t qn=0;
static inline int test(fam F){uint64_t b=F;if(seen[b>>3]>>(b&7)&1)return 1;seen[b>>3]|=1<<(b&7);return 0;}
fam closure(fam F){int ch=1;while(ch){ch=0;for(int a=0;a<32;a++)if(F>>a&1)for(int b=a+1;b<32;b++)if(F>>b&1){int c=a|b;if(!(F>>c&1)){F|=1u<<c;ch=1;}}}return F;}
const int64_t LCM=144403552893600LL;
void eval(fam F,int64_t*hs,int64_t*ls,int*N_){
  int mem[32],N=0;for(int s=0;s<32;s++)if(F>>s&1)mem[N++]=s;*N_=N;
  int f[5]={0};int V=0;for(int k=0;k<N;k++){V|=mem[k];for(int i=0;i<5;i++)f[i]+=mem[k]>>i&1;}
  int ord[5],no=0;for(int i=0;i<5;i++)if(f[i])ord[no++]=i;
  for(int i=0;i<no;i++)for(int j=i+1;j<no;j++)if(f[ord[j]]>f[ord[i]]){int t=ord[i];ord[i]=ord[j];ord[j]=t;}
  int64_t S=0;int mask=0;
  for(int k=0;k<no;k++){int c=ord[k];int cin[32]={0},cout_[32]={0};
    for(int m=0;m<N;m++){if(mem[m]>>c&1)cin[mem[m]&mask]++;else cout_[mem[m]&mask]++;}
    int64_t cnt=0;for(int g=0;g<32;g++)cnt+=(int64_t)cin[g]*cout_[g];
    S+=cnt*(LCM/f[c]);mask|=1<<c;}
  *hs=(int64_t)(N-1)*LCM-S;
  int64_t s=0;for(int m=0;m<N;m++){if(mem[m]==V)continue;for(int k=0;k<no;k++)if(!(mem[m]>>ord[k]&1)){s+=f[ord[k]];break;}}
  *ls=2*s-(int64_t)N*(N-1);}
int main(){
  seen=calloc(1ULL<<29,1);Q=malloc(sizeof(fam)*20000000ULL);
  fam s0=1;test(s0);Q[qn++]=s0;
  for(uint64_t i=0;i<qn;i++){fam F=Q[i];for(int s=1;s<32;s++)if(!(F>>s&1)){fam G=closure(F|(1u<<s));if(!test(G))Q[qn++]=G;}}
  printf("families with empty set: %lu\n",qn);fflush(stdout);
  int64_t minH=1LL<<62,minL=1LL<<62;uint64_t negH=0,negL=0,eqH=0,eqL=0,tot=0;fam argH=0,argL=0;
  for(uint64_t i=0;i<qn;i++)for(int v=0;v<2;v++){fam F=v?(Q[i]&~1u):Q[i];if(__builtin_popcount(F)<2)continue;
    int64_t h,l;int N;eval(F,&h,&l,&N);tot++;
    if(h<minH){minH=h;argH=F;} if(l<minL){minL=l;argL=F;} negH+=h<0;negL+=l<0;eqH+=h==0;eqL+=l==0;}
  printf("evaluated %lu families; H: min slack %.6f neg %lu equality %lu (arg %08x); L: min %ld neg %lu equality %lu (arg %08x)\n",tot,(double)minH/LCM,negH,eqH,argH,minL,negL,eqL,argL);}
