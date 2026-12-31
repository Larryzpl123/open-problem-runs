// Lists of class sizes 1=j1<=...<=jv with sum k<=floor(2^d/3), d=6,7,8 tail bits, for dimensions 7 to 10.
// L = upper bound for the sum of signs (best of the two-cutoff bounds, rounded down to the right parity).
// Checks: d=6: 3L+4v<=-2, or <=0 if v=3; d=7: 3L+4v<=6 and 2L+v<=0; for lists possible in the first section
// (one class; or at least three classes of size 1; or exactly two and all others even) L+v<=-3,-2,1 for d=6,7,8.
// For d=8 only the lists possible in the first section are visited. Floating point with a margin of 1e-7.
#include <cstdio>
#include <vector>
#include <cmath>
#include <algorithm>
using namespace std;
int d,N,cap; double f[300]; long long cnt; 
const int NR=64; struct Ru{int l,q,m;}; vector<Ru> ru;
static double tau(int j,int l,int q){return j<=q?min(1.0,2.0-(double)j/l):0;}
double P(int m,int i){return d*i-2*f[i]-(m==2?2.0*max(0,i-N/4):0);}
double cc[300]; int parts[300]; int bad=0;
double fx[NR][100],gx[NR][100],px[3][100]; int R;
void leaf(int v,int k,const double*A,const double*G){
  cnt++; double b=1e9; double c=cc[k]; for(int r=0;r<R;r++)b=min(b,A[r]-c*G[r]);
  long L=(long)floor(b+1e-7); if(((L-(long)d*v)%2+2)%2)L--; 
  if(d==6){ if(v!=3&&3*L+4*v>-2)bad++; if(v==3&&3*L+4*v>0)bad++; }
  if(d==7){ if(3*L+4*v>6)bad++; if(2*L+v>0)bad++; }
  int ones=0;while(ones<v&&parts[ones]==1)ones++; bool ev=true; for(int i=ones;i<v;i++)if(parts[i]&1)ev=false;
  bool ok=v==1||ones>=3||(ones==2&&ev);
  if(ok){ long lim=d==6?-3:d==7?-2:1; if(L+v>lim)bad++; }
}
void go(int v,int k,int last,const double*A,const double*G){
  leaf(v,k,A,G); double a[NR],g[NR];
  for(int j=last;k+j<=cap;j++){
    if(d==8){ if(v==1&&j>1)break; if(v==2&&j>1&&(j&1))continue; if(v>2&&parts[2]>1&&(j&1))continue; }
    for(int r=0;r<R;r++){a[r]=A[r]+fx[r][j]-(px[ru[r].m][k+j]-px[ru[r].m][k])/max(j,ru[r].l);g[r]=G[r]+gx[r][j];}
    parts[v]=j; go(v+1,k+j,j,a,g);
  }
}
int main(){ f[0]=0; for(int i=0;i<299;i++)f[i+1]=f[i]+__builtin_popcount(i);
 for(d=6;d<=8;d++){ N=1<<d; cap=N/3; cnt=0;bad=0; ru.clear(); for(int l=1;l<=16;l++)for(int m=1;m<=2;m++){ru.push_back({l,l,m}); if(l>1)ru.push_back({l,2*l-1,m});} R=ru.size();
  for(int k=1;k<=cap;k++){cc[k]=1;for(int i=1;i<=N-k;i++)cc[k]=min(cc[k],(d*i-2*f[i])/i);}
  for(int r=0;r<R;r++)for(int j=1;j<=cap;j++){auto&u=ru[r];double x=2*f[j]/j;fx[r][j]=x-u.m*j*min(1.0/u.q,max(0.0,1.0/j-1.0/u.l));gx[r][j]=tau(j,u.l,u.q)*x;}
  for(int m=1;m<=2;m++)for(int i=0;i<=cap;i++)px[m][i]=P(m,i);
  double a[NR],g[NR]; for(int r=0;r<R;r++){a[r]=fx[r][1]-(px[ru[r].m][1])/ru[r].l;g[r]=0;} parts[0]=1; go(1,1,1,a,g);
  printf("tail bits %d lists %lld bad %d\n",d,cnt,bad); fflush(stdout);} }
