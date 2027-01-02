// Finite part of Result 11 (proofs.md, section 10).
// Lists all partial orders with N elements in which any two elements have a least upper bound, up to isomorphism.
// Each stands for all union-closed families with that inclusion order. The point of an element M with one upper
// neighbour lies in the members not below M. For each order the numerator of T(F,w) is computed in exact integers.
// Output per N: number of orders; orders with some d(c) < 0 (summed over points of equal frequency); orders with a negative coefficient; orders where H fails.
// g++ -O3 -std=c++17 -pthread check_few_members.cpp -o few && ./few 13 4      (largest N, threads)
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std;typedef uint16_t u16;typedef unsigned __int128 u128;typedef uint64_t u64;
const int MX=14;struct F{u16 up[MX];};// up[i]: elements >= i (incl. i), element 0 = top
static inline u64 mix(u64 x){x^=x>>31;x*=0x7fb5d329728ea185ULL;x^=x>>27;x*=0x81dadef4bc2dd44dULL;x^=x>>33;return x;}
struct Canon{int n;const u16*up;u16 dn[MX];array<u16,MX>best;bool has;
 void refine(u64*c){int k0=0;while(1){u64 d[MX];for(int i=0;i<n;i++){u64 a=0,b=0;for(int m=up[i]&~(1<<i);m;m&=m-1)a+=mix(c[__builtin_ctz(m)]+11);for(int m=dn[i]&~(1<<i);m;m&=m-1)b+=mix(c[__builtin_ctz(m)]+77);d[i]=mix(c[i]*3+mix(a+1)+5*mix(b+2));}
   u64 s[MX];copy(d,d+n,s);sort(s,s+n);int k=unique(s,s+n)-s;copy(d,d+n,c);if(k==k0||k==n){return;}k0=k;}}
 void rec(u64*c){refine(c);int o[MX];iota(o,o+n,0);sort(o,o+n,[&](int a,int b){return c[a]<c[b];});int bs=99,bp=-1;for(int i=0;i<n;){int j=i;while(j<n&&c[o[j]]==c[o[i]])j++;if(j-i>1&&j-i<bs)bs=j-i,bp=i;i=j;}
  if(bp<0){int pos[MX];for(int i=0;i<n;i++)pos[o[i]]=i;array<u16,MX>r{};for(int i=0;i<n;i++){u16 v=0;for(int m=up[o[i]];m;m&=m-1)v|=1<<pos[__builtin_ctz(m)];r[i]=v;}if(!has||r<best)best=r,has=1;return;}
  for(int k=bp;k<bp+bs;k++){int e=o[k];bool tw=0;for(int l=bp;l<k;l++){int f=o[l];if((up[e]&~(1<<e))==(up[f]&~(1<<f))&&(dn[e]&~(1<<e))==(dn[f]&~(1<<f)))tw=1;}if(tw)continue;u64 d[MX];copy(c,c+n,d);d[e]=mix(d[e]+999);rec(d);}}
 u128 run(int N,const u16*u,u64*col){n=N;up=u;has=0;for(int i=0;i<n;i++)dn[i]=0;for(int i=0;i<n;i++)for(int m=u[i];m;m&=m-1)dn[__builtin_ctz(m)]|=1<<i;u64 c[MX];for(int i=0;i<n;i++)c[i]=1;refine(c);copy(c,c+n,col);/*caller may reject*/ return 0;}
 u128 finish(u64*col){u64 c[MX];copy(col,col+n,c);rec(c);u64 a=1,b=2;for(int i=0;i<n;i++){a=mix(a*31+best[i]+1);b=mix(b*37+best[i]*1000003ULL+7);}return(u128)a<<64|b;}};
struct St{long cnt=0,eq=0,badH=0,badE=0,badT=0;long minH=LONG_MAX;F mh;double minE=1e9,minT=1e9;};
const long LC=360360;int Nmax;double LG[20];
// T(F,w)=sum d_f/(f+w), d_f = f*A - P summed over points of frequency f; numerator coefficients in w (exact, 128 bit)
atomic<long> bad{0},neg{0},negd{0};
void test(const F&f,int N,St&s){s.cnt++;u16 dn[MX]={0};for(int i=0;i<N;i++)for(int m=f.up[i];m;m&=m-1)dn[__builtin_ctz(m)]|=1<<i;vector<pair<int,u16>>pt;for(int i=1;i<N;i++){int u=f.up[i]&~(1<<i),c=0;for(int m=u;m;m&=m-1){int j=__builtin_ctz(m);if((dn[j]&u)==(1<<j))c++;}if(c==1)pt.push_back({N-__builtin_popcount(dn[i]),(u16)(((1<<N)-1)&~dn[i])});}
 sort(pt.begin(),pt.end(),[](auto&a,auto&b){return a.first>b.first;});u16 P[MX];int k=1;P[0]=(1<<N)-1;long d[MX]={0};u16 full=(1<<N)-1;
 for(auto&q:pt){int k2=k;for(int j=0;j<k;j++){int a=P[j]&q.second,b=P[j]&~q.second;if(a&&b){d[q.first]-=__builtin_popcount(a)*__builtin_popcount(b);P[j]=a;P[k2++]=b;}}k=k2;int miss=full&~q.second;d[q.first]+=(long)q.first*__builtin_popcount(miss);full&=q.second;}
 if(k!=N||full!=1){puts("structure");exit(1);}
 vector<int>fr;for(int x=1;x<N;x++)if(d[x])fr.push_back(x);bool nd=0;for(int x:fr)if(d[x]<0)nd=1;if(nd)negd++;if(!nd)return;
 int r=fr.size();vector<__int128>S(r,0);for(int a=0;a<r;a++){vector<__int128>p(1,1);for(int b=0;b<r;b++)if(b!=a){vector<__int128>q(p.size()+1,0);for(size_t z=0;z<p.size();z++)q[z]+=p[z]*fr[b],q[z+1]+=p[z];p=q;}for(int z=0;z<r;z++)S[z]+=p[z]*d[fr[a]];}
 bool n=0;for(auto x:S)if(x<0)n=1;if(n)neg++; if(S[0]<0)bad++;}
int main(int c,char**w){Nmax=atoi(w[1]);int TH=atoi(w[2]);for(int i=1;i<20;i++)LG[i]=log(i);vector<F>cur(1);memset(&cur[0],0,sizeof(F));cur[0].up[0]=1;
 for(int N=2;N<=Nmax;N++){const int SH=256;vector<vector<pair<u128,F>>>out(TH);struct Sh{mutex m;unordered_set<u64>s;};/*64-bit part keyed, other half compared*/
  static vector<unordered_map<u64,u64>>*S;S=new vector<unordered_map<u64,u64>>(SH);vector<mutex>mu(SH);vector<St>st(TH);vector<vector<F>>nx(TH);atomic<size_t>ix{0};atomic<long>coll{0};bool keep=N<Nmax;
  auto work=[&](int t){Canon C;int n=N-1;while(1){size_t a=ix.fetch_add(64);if(a>=cur.size())break;for(size_t q=a;q<min(a+64,cur.size());q++){const F&g=cur[q];u16 dn[MX]={0};for(int i=0;i<n;i++)for(int m=g.up[i];m;m&=m-1)dn[__builtin_ctz(m)]|=1<<i;
     // order elements so that larger ones come first
     int o[MX];iota(o,o+n,0);sort(o,o+n,[&](int x,int y){return __builtin_popcount(g.up[x])<__builtin_popcount(g.up[y]);});
     function<void(int,u16)>rec=[&](int k,u16 W){if(k==n){for(int x=0;x<n;x++){u16 z=W&g.up[x];bool ok=0;for(int m=z;m;m&=m-1){int y=__builtin_ctz(m);if((g.up[y]&z)==z){ok=1;break;}}if(!ok)return;}
        F f=g;f.up[n]=W|1<<n;u64 col[MX];C.run(N,f.up,col);/*the new element must have the largest colour among minimal elements*/for(int i=0;i<n;i++)if(C.dn[i]==(1<<i)&&col[i]>col[n])return;
        u128 h=C.finish(col);u64 hi=h>>64,lo=(u64)h;int sh=hi&(SH-1);{lock_guard<mutex>lk(mu[sh]);auto r=(*S)[sh].emplace(hi,lo);if(!r.second){if(r.first->second!=lo)coll++;return;}}
        test(f,N,st[t]);if(keep)nx[t].push_back(f);return;}
       int e=o[k];if((g.up[e]&~(1<<e)&~W)==0)rec(k+1,W|1<<e);if(e!=0)rec(k+1,W);};
     rec(0,0);}}};
  vector<thread>T;for(int t=0;t<TH;t++)T.emplace_back(work,t);for(auto&t:T)t.join();St s;for(auto&x:st){s.cnt+=x.cnt;s.eq+=x.eq;s.badH+=x.badH;s.badE+=x.badE;s.badT+=x.badT;if(x.minH<s.minH)s.minH=x.minH,s.mh=x.mh;s.minE=min(s.minE,x.minE);s.minT=min(s.minT,x.minT);}
  printf("N=%d families %ld some d<0: %ld, a negative coefficient: %ld, H false: %ld\n",N,s.cnt,negd.exchange(0),neg.exchange(0),bad.exchange(0));fflush(stdout);
  cur.clear();for(auto&v:nx){cur.insert(cur.end(),v.begin(),v.end());vector<F>().swap(v);}delete S;}}
