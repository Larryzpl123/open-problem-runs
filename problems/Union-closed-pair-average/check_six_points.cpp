// Finite part of Result 12 (proofs.md, section 11): T(F,w) >= 0 for all union-closed families on six points.
// F = F0 u {X u {6} : X in F1}. F0: one family per class under permutations of five points. F1: built from the largest set down.
// The sums weighted by symmetry count labelled families; each must leave rest 0.
// g++ -O3 -std=c++17 -pthread check_six_points.cpp -o six && ./six 4      (threads)
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef uint32_t u32;typedef uint64_t u64;typedef __int128 L;
int pm[120][32];u64 PT[6];
struct R{u64 tested=0,neg=0,eq=0,bad=0,leaves=0;u64 wall=0/*sum of orbit*60*6/mins*/,weq=0;double minc=1e9;};
static inline int pc(u64 x){return __builtin_popcountll(x);}
void test(u64 F,int orb,R&r){int f[6],o[6]={0,1,2,3,4,5};for(int i=0;i<6;i++)f[i]=pc(F&PT[i]);int mn=f[5],nm=0;for(int i=0;i<6;i++)nm+=f[i]==mn;
 r.tested++;r.wall+=(u64)orb*(360/nm);
 for(int i=1;i<6;i++)for(int j=i;j&&f[o[j]]>f[o[j-1]];j--)swap(o[j],o[j-1]);
 long d[6];int k=1;u64 C[64];C[0]=F;u64 top=F;bool ng=0;int fr[6],m=0;
 for(int q=0;q<6;q++){u64 M=PT[o[q]];int fq=f[o[q]];long P=0;int k2=k;for(int j=0;j<k;j++){u64 a=C[j]&M,b=C[j]&~M;if(a&&b){P+=pc(a)*pc(b);C[j]=a;C[k2++]=b;}}k=k2;long D=(long)fq*pc(top&~M)-P;top&=M;if(m&&fr[m-1]==fq)d[m-1]+=D;else fr[m]=fq,d[m++]=D;}
 bool any=0;for(int i=0;i<m;i++){if(d[i]<0)ng=1;if(d[i])any=1;}
 if(!any){r.eq++;r.weq+=(u64)orb*(360/nm);return;}
 if(ng){r.neg++;L S[6]={0};for(int a=0;a<m;a++){L p[7]={1};int g=0;for(int b=0;b<m;b++)if(b!=a){for(int z=++g;z>0;z--)p[z]=p[z]*fr[b]+p[z-1];p[0]*=fr[b];}for(int z=0;z<m;z++)S[z]+=p[z]*d[a];}
  for(int z=0;z<m;z++)if(S[z]<0){r.bad++;break;}if(S[0]==0){r.eq++;r.weq+=(u64)orb*(360/nm);}}}
int main(int c,char**v){int TH=c>1?atoi(v[1]):4;for(int i=0;i<6;i++){PT[i]=0;for(int x=0;x<64;x++)if(x>>i&1)PT[i]|=1ull<<x;}
 int p[5]={0,1,2,3,4};for(int t=0;t<120;t++){for(int x=0;x<32;x++){int y=0;for(int i=0;i<5;i++)if(x>>i&1)y|=1<<p[i];pm[t][x]=y;}next_permutation(p,p+5);}
 vector<u32>all;{function<void(int,u32)>go=[&](int x,u32 F){if(x<0){if(F)all.push_back(F);return;}go(x-1,F);for(u32 m=F;m;m&=m-1)if(!(F>>(x|__builtin_ctz(m))&1))return;go(x-1,F|1u<<x);};go(31,0);}
 vector<pair<u32,int>>rep;{unordered_set<u32>S;for(u32 F:all){if(S.count(F))continue;set<u32>O;for(int t=0;t<120;t++){u32 G=0;for(u32 m=F;m;m&=m-1)G|=1u<<pm[t][__builtin_ctz(m)];O.insert(G);}for(u32 g:O)S.insert(g);rep.push_back({F,(int)O.size()});}}
 printf("families on 5 points %zu, orbits %zu\n",all.size(),rep.size());fflush(stdout);
 mt19937 rg(1);shuffle(rep.begin(),rep.end(),rg);size_t lim=rep.size();atomic<size_t>ix{0};vector<R>rr(TH);vector<thread>T;
 for(int t=0;t<TH;t++)T.emplace_back([&,t]{R&r=rr[t];size_t a;while((a=ix++)<lim){u32 F0=rep[a].first;int orb=rep[a].second;u32 up[32];for(int x=0;x<32;x++){up[x]=0;for(u32 m=F0;m;m&=m-1){int z=x|__builtin_ctz(m);if(z!=x)up[x]|=1u<<z;}}
   int f0[5];for(int i=0;i<5;i++)f0[i]=pc(F0&(u32)PT[i]);
   auto go=[&](auto&self,int x,u32 F,int n)->void{for(;x>=0;x--){if(up[x]&~F)continue;bool ok=1;for(u32 m=F;m;m&=m-1)if(!(F>>(x|__builtin_ctz(m))&1)){ok=0;break;}if(ok)self(self,x-1,F|1u<<x,n+1);}
     r.leaves++;if(!n)return;for(int i=0;i<5;i++)if(f0[i]+pc(F&(u32)PT[i])<n)return;test((u64)F<<32|F0,orb,r);};
   go(go,31,0,0);}});
 for(auto&t:T)t.join();R s;u64 W=0,E=0;for(auto&r:rr){s.tested+=r.tested;s.neg+=r.neg;s.eq+=r.eq;s.bad+=r.bad;s.leaves+=r.leaves;W+=r.wall;E+=r.weq;}
 printf("leaves %lu tested %lu some d<0 %lu negative coefficient %lu equality %lu\nlabelled families on exactly 6 points %lu rest %lu; labelled equality %lu rest %lu\n",s.leaves,s.tested,s.neg,s.bad,s.eq,W/60,W%60,E/60,E%60);}
