// Random search for certificates (chains of refinements, then rounding).  Checked by verify.py, not trusted.
//   g++ -O3 -std=c++17 -o search search.cpp
//   ./search J A B seconds seed maxcoords tag 0.58575      e.g. ./search 12 2 40 20 1 8000 test 0.58575
// writes certificates for n in [A, B] to cert_<tag>.txt; vectors have denominator 2^J.
// guided search on window [A,B]: chains of steps, elite per n, mutate by truncating / appending / changing steps
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <map>
#include <random>
#include <string>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
template <class T> T gcd_(T a, T b) { while (b) { T c = a % b; a = b; b = c; } return a < 0 ? -a : a; }
typedef long long ll; typedef map<ll,ll,greater<ll>> M;
struct St{int a,b,sg,j;}; typedef vector<St> Ch; struct Ct{Ch ch; int i; ll s; int l,sg; vector<ll> z; };
int J; ll D; int A,B; ll maxc; mt19937_64 g;
bool step(M&m,const St&s){ vector<ll> v; for(auto&p:m)v.push_back(p.first); int k=v.size(); ll a=v[s.a%k]; int q=s.b%(k+1); ll b=q==k?0:v[q]; if(a==b&&m[a]<2)b=0; if(s.sg)b=-b;
  ll df=a-b; if(!df)return false; int tz=__builtin_ctzll(df); if(!tz)return false; int j=1+(s.j-1)%tz; ll cc=df>>j,cnt=(2LL<<j)-2; ll tot=0; for(auto&p:m)tot+=p.second; if(tot+cnt>maxc)return false;
  if(--m[a]==0)m.erase(a); if(b){ll y=llabs(b); if(--m[y]==0)m.erase(y);} for(ll x:{a-cc,b+cc}) if(x)m[llabs(x)]++; m[llabs(cc)]+=cnt; return true;}
int main(int c,char**v){ J=atoi(v[1]); A=atoi(v[2]); B=atoi(v[3]); double T=atof(v[4]); g.seed(atoi(v[5])); D=1LL<<J; maxc=atoll(v[6]); double C=atof(v[8]);
 int W=B-A+1; vector<vector<pair<ll,Ct>>> el(W); const int E=30; auto t0=chrono::steady_clock::now(); ll it=0; double rm=sqrt((double)B)+1;
 auto loss=[&](int n,ll R){double s=sqrt((double)n);return s*(s-R/(double)D);}; vector<int> act; vector<char> want(W,1); if(c>9){fill(want.begin(),want.end(),0); ifstream f(v[9]); ll q; while(f>>q)if(q>=A&&q<=B)want[q-A]=1;} for(int i=0;i<W;i++)if(want[i])act.push_back(i);
 auto rs=[&]{St s; s.a=g()%(1+g()%6); s.b=g()%12; s.sg=g()&1; s.j=1+g()%(1+g()%9); return s;};
 while(true){ if(it%2000==0){ if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>T)break; act.clear(); for(int i=0;i<W;i++) if(want[i]&&(el[i].empty()||loss(A+i,el[i][0].first)>C))act.push_back(i); if(act.empty())break; }
  it++; Ch ch; int w=act[g()%act.size()]; if(g()%5&&!el[w].empty()){ ch=el[w][g()%el[w].size()].second.ch; int r=g()%4; if(r==0&&ch.size())ch.resize(g()%ch.size()); else if(r==1&&ch.size())ch[g()%ch.size()]=rs(); else if(r==2&&ch.size())ch.erase(ch.begin()+g()%ch.size()); int add=r==3?1+g()%2:g()%2; while(add--)ch.insert(ch.begin()+(g()%2?ch.size():g()%(ch.size()+1)),rs()); }
  else {int d=1+g()%6; while(d--)ch.push_back(rs());}
  M m; m[D]=1; Ch c2; for(auto&s:ch) if(step(m,s))c2.push_back(s); ch=c2;
  int k=m.size(); if(k>40)continue; vector<ll> u,mu; for(auto&p:m){u.push_back(p.first);mu.push_back(p.second);} 
  double ts=sqrt((double)A)-1.5; if(ts<0)ts=0; vector<ll> z(k); ll n=0,R=0; for(int i=0;i<k;i++){z[i]=(ll)floor(ts*u[i]/D+.5); n+=mu[i]*z[i]*z[i]; R+=mu[i]*u[i]*z[i];}
  vector<pair<double,int>> ev; for(int i=0;i<k;i++)for(ll q=z[i];(q+.5)*D/u[i]<rm;q++)ev.push_back({(q+.5)*D/u[i],i}); sort(ev.begin(),ev.end());
  auto rec=[&](ll nn,ll RR,int i,ll s,int l,int sg){ if(nn<A||nn>B)return; auto&e=el[nn-A]; if((int)e.size()>=E&&RR<=e.back().first)return; bool part=s<mu[i]; ll G=0; for(int q=0;q<k;q++){ if(q==i){G=gcd_(G,z[q]+1); if(part)G=gcd_(G,z[q]);} else if(q==l){G=gcd_(G,llabs(z[q]+sg)); if(mu[q]>1)G=gcd_(G,z[q]);} else G=gcd_(G,z[q]);} if(!G||(G&(G-1)))return;
     int same=0; for(auto&p:e)if(p.first==RR)same++; if(same>=3)return; e.push_back({RR,Ct{ch,i,s,l,sg,z}}); for(int x=e.size()-1;x>0&&e[x].first>e[x-1].first;x--)swap(e[x],e[x-1]); if((int)e.size()>E)e.pop_back(); };
  for(auto&[t,i]:ev){ for(ll s=1;s<=mu[i];s++){ ll nn=n+s*(2*z[i]+1),RR=R+s*u[i]; if(nn>B+2*rm)break; rec(nn,RR,i,s,-1,0); for(int l=0;l<k;l++)if(l!=i){rec(nn+1+2*z[l],RR+u[l],i,s,l,1);rec(nn+1-2*z[l],RR-u[l],i,s,l,-1);} } n+=mu[i]*(2*z[i]+1); R+=mu[i]*u[i]; z[i]++; if(n>B+2*rm)break; }
 }
 string fn="cert_"+string(v[7])+".txt"; FILE*f=fopen(fn.c_str(),"a"); for(int w=0;w<W;w++) if(want[w]&&!el[w].empty()&&loss(A+w,el[w][0].first)<=0.5858){auto&c=el[w][0].second; fprintf(f,"%d %d %lld ;",A+w,J,el[w][0].first); for(auto&q:c.ch)fprintf(f," %d,%d,%d,%d",q.a,q.b,q.sg,q.j); fprintf(f," ; %d %lld %d %d ;",c.i,c.s,c.l,c.sg); for(ll q:c.z)fprintf(f," %lld",q); fprintf(f,"\n");} fclose(f);
 int bad=0; double mx=0; string o; for(int i=0;i<W;i++)if(want[i]){double L=el[i].empty()?9:loss(A+i,el[i][0].first); if(L>C){bad++; char b[40]; sprintf(b," %d(%.3f)",A+i,L); if(bad<50)o+=b;} mx=max(mx,L);} printf("[%d,%d] J=%d iter %lld bad %d max %.4f:%s\n",A,B,J,it,bad,mx,o.c_str()); }
