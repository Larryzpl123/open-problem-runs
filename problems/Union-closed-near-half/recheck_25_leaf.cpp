// Leaf checker for recheck_25.py (reads one interval of one table on stdin).
// Exact integers; the objective is rounded upwards. Prints OK, the number of leaves, the bound times 10^15.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <iostream>
#include <string>
using namespace std; typedef __int128 I; typedef long long L; typedef vector<L> V;
const L S=900000000000LL, CD=1000000000000LL; const int BIG=4096;
static I fl(I a,I b){I q=a/b; if(a%b&&((a<0)!=(b<0)))q--; return q;} static I up(I a,I b){return -fl(-a,b);}
#define REQ(c) do{ if(!(c)){ printf("FAIL line %d: %s\n",__LINE__,#c); exit(1);} }while(0)
L rd(){L x; if(!(cin>>x)){puts("FAIL input");exit(1);} return x;}
I rdI(){string s;cin>>s;I r=0;bool n=0;for(char c:s){if(c=='-')n=1;else r=10*r+(c-'0');}return n?-r:r;}
L f[BIG+2]; vector<V> fb;
// tests (7): r[j]*j*k is an integer. X[j]=j*k*R(j)
void sources(const vector<I>&X,int k,L T){
  auto num=[&](int j,int h){return X[j]-(I)2*h*T*j*k;}; // j*k*B(j,h)
  for(int kind=0;kind<2;kind++) for(int t=1;(kind?2*t:t)<=k;t++){
    int s=kind?k-2*t:k-t, m0=kind?t:0; I D=kind?0:X[t]; // k*D
    if(s==0){REQ(D>=0);continue;}
    int js=1; for(int j=1;j<=min(t,s);j++) if(num(j,1)*js<num(js,1)*j) js=j;
    I A=num(js,1); REQ(D*js+(I)s*A>=0);
    for(int h=2;((L)1<<h)+m0<=k;h++) for(int j=1;j<=t&&((L)j<<h)+m0<=k;j++){
      int d=j*max(0,h+1-t/j); if(j+d>s)continue;
      REQ(D*j*js+(I)d*A*j+(I)(s-d)*num(j,h)*js>=0);
    }
  }
}
int main(){
  for(int i=0;i<=BIG;i++) f[i+1]=f[i]+__builtin_popcount(i);
  fb.assign(12,V(BIG+2,0)); for(int b=0;b<12;b++)for(int i=0;i<=BIG;i++)fb[b][i+1]=fb[b][i]+((i>>b)&1);
  L a8=rd(),p=rd(),d16=rd(); int K=rd(),M=rd(),nz=rd(); I Z=rdI(); vector<I> z(nz); for(auto&x:z)x=rdI();
  vector<vector<I>> gap(M,vector<I>(nz)); for(auto&r:gap)for(auto&x:r)x=rdI(); // floor(1000*Z*(P_m(z)-2z))
  int one=rd(); vector<pair<int,int>> fix; int nf=rd(); while(nf--){int j=rd(),i=rd();fix.push_back({j,i});}
  L cl=rd(); int nd=rd(); V De(nd); for(auto&x:De)x=rd(); L W=rd(); // W>=CD*(1-l)*sum Delta
  int nn=rd(); vector<V> node(nn); for(auto&v:node){v.resize(4);for(auto&x:v)x=rd();}
  int ni=rd(); vector<vector<V>> it(ni,vector<V>(2*M+3,V(K+1,0))); for(auto&q:it)for(auto&r:q)for(int j=1;j<=K;j++){r[j]=rd();REQ(r[j]>=0);}
  I inf=up((I)(a8+8*12)*S*10000,(I)8*BIG);
  vector<int> lo(K,0),hi(K,nz-1); hi[1]=one; for(auto&q:fix)for(int j=q.first;j<K;j++)lo[j]=max(lo[j],q.second);
  vector<char> seen(ni,0); bool any=false; I worst=0;
  struct F{int n;vector<int> lo,hi;}; vector<F> st; st.push_back({0,lo,hi});
  while(!st.empty()){
    F c=st.back(); st.pop_back(); V&n=node[c.n];
    if(n[0]>0){int j=n[0],q=n[1];REQ(j<K&&q>=0&&q<nz);F a=c,b=c;a.n=n[2];b.n=n[3];
      for(int i=1;i<=j;i++)a.hi[i]=min(a.hi[i],q); for(int i=j;i<K;i++)b.lo[i]=max(b.lo[i],q); st.push_back(a);st.push_back(b);continue;}
    int ix=n[1]; REQ(ix>=0&&ix<ni); seen[ix]=1; auto&q=it[ix]; V&g=q[2*M],&T=q[2*M+1],&Y=q[2*M+2];
    auto A=[&](int m,int j)->L{return q[m][j];}; auto B=[&](int m,int j)->L{return q[M+m][j];};
    I th=0; for(int m=0;m<M;m++){th+=(I)K*A(m,K);REQ(B(m,K)==0);} REQ(th<=S&&g[K]==0&&Y[K]==0&&(I)K*T[K]==S-th);
    for(int j=1;j<=K;j++){ I s=g[j]; for(int m=0;m<M;m++){s+=A(m,j)+B(m,j);REQ(B(m,j)<=A(m,j));}
      REQ(s*j<=th&&(I)j*T[j]<=S&&Y[j]<=T[j]&&(I)16*j*g[j]<=(I)d16*S);
      if(j<K){I d=0;for(int m=0;m<M;m++){REQ(A(m,j)>=A(m,j+1));d+=A(m,j)-A(m,j+1);} REQ(d*j*(j+1)<=S&&Y[j]>=Y[j+1]&&T[j]-Y[j]>=T[j+1]-Y[j+1]);}}
    for(int k=1;k<K;k++){ vector<I> X(k+1,0),X2(k+1,0);
      for(int j=1;j<=k;j++){I u=0;for(int m=0;m<M;m++)u+=A(m,j)-A(m,k)+max(0LL,B(m,j)-A(m,k));
        X[j]=(I)S*(k-j)-u*j*k; X2[j]=X[j]+(I)2*(d16*(S/16))*j-(I)(g[j]+g[k])*j*k;}
      sources(X,k,T[k]); if(p)sources(X2,k,T[k]); }
    // rewards at scale S*10000
    vector<I> Q(K+1); 
    auto rate=[&](int j)->I{I r=(I)cl*f[j];for(int i=0;i<nd;i++)r-=(I)De[i]*fb[i][j];return 2*r;}; // CD*j*C_j
    auto rew=[&](int j,I num)->I{ // num: S*CD*j*j scale of negative terms
      return up((I)(a8*j+16*f[j])*S*(CD/8)-num,(I)j*j*(CD/10000)); };
    for(int j=1;j<K;j++){ I E=-(I)W*j; for(int i=0;i<nd;i++)E+=(I)2*De[i]*fb[i][j];
      I deb=(I)p*g[j]; for(int m=0;m<M;m++)deb+=(I)2*A(m,j)+(I)(m+1)*B(m,j);
      Q[j]=rew(j,(rate(j)*T[j]+E*Y[j])*j)-deb*10000; }
    I U=max((I)0,inf); for(int j=K;j<=BIG;j++) U=max(U,rew(j,rate(j)*(S-th)+(I)2*th*CD*j)); Q[K]=U;
    for(int m=0;m<M;m++) if(A(m,K)>0) for(I x:gap[m]) REQ(x>=0);
    const I NONE=-((I)1<<120); vector<I> best(nz,0);
    for(int j=1;j<K;j++){ I cur=NONE; vector<I> nx(nz);
      for(int i=0;i<nz;i++){ if(i>=c.lo[j]&&i<=c.hi[j]&&best[i]>NONE){ I v=best[i]+(Q[j]-Q[j+1])*z[i]; for(int m=0;m<M;m++)v-=(I)(A(m,j)-A(m,j+1))*10*gap[m][i]; cur=max(cur,v);} nx[i]=cur;} best=nx; }
    if(best[nz-1]>NONE){ I v=best[nz-1]+U*z[nz-1]; if(!any||v>worst)worst=v; any=true; }
  }
  REQ(any); for(char s:seen)REQ(s);
  I r=up(worst,Z*9); // scale 1e15
  printf("OK %d %lld\n",ni,(L)r);
}
