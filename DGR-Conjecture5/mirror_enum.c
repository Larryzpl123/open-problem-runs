// enumerate mirror-symmetric partitions of [1,N] (N=I*J, I even) into Golomb rulers: rulers paired r <-> r^1
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
int I,J,N,H; int cnt[32],mk[32][40]; u128 D[32]; long long nsol,lim; int opened;
int add(int r,int p,u128*sv){ u128 nd=0; for(int i=0;i<cnt[r];i++){int d=p>mk[r][i]?p-mk[r][i]:mk[r][i]-p; u128 b=(u128)1<<d; if((D[r]&b)||(nd&b))return 0; nd|=b;} *sv=D[r]; D[r]|=nd; mk[r][cnt[r]++]=p; return 1; }
void undo(int r,u128 sv){ cnt[r]--; D[r]=sv; }
void out(){ for(int r=0;r<I;r+=2){ int a[40]; for(int i=0;i<J;i++)a[i]=mk[r][i]; for(int i=0;i<J;i++)for(int j=i+1;j<J;j++)if(a[j]<a[i]){int t=a[i];a[i]=a[j];a[j]=t;} printf("{");for(int i=0;i<J;i++)printf(i?",%d":"%d",a[i]);printf("} ");} printf("\n"); }
void dfs(int x){
  if(nsol>=lim) return;
  if(x>H){ nsol++; out(); return; }
  int y=N+1-x;
  for(int r=0;r<I && r<=opened;r++){
    if(cnt[r]>=J) continue; int s=r^1; if(cnt[s]>=J) continue;
    // rulers r gets x, s gets y; r!=s always
    u128 a,b; if(!add(r,x,&a)) continue; if(!add(s,y,&b)){undo(r,a);continue;}
    int o=opened; if(r==opened||s==opened) opened=(r>s?r:s)+1; if(opened%2) opened++;
    dfs(x+1); opened=o; undo(s,b); undo(r,a);
  }
}
int main(int c,char**v){ I=atoi(v[1]); J=I+2; N=I*J; H=N/2; lim=c>2?atoll(v[2]):1000000000LL; opened=0; dfs(1); fprintf(stderr,"I=%d mirror solutions (up to ruler relabeling within pair order): %lld\n",I,nsol); }
