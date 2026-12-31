// Independent checker for the conflict-pair certificates.  All arithmetic in integers.
// usage: check file.   Known members: V_1,V_2,V_3 (coordinates), Z (bit 0), Z' (bit 1), possibly a third one Y (bit 2).  Values: 0 empty, 1 partial, 2 full.
// Optional last line of the file: mode, type of Y (or -), number of excluded types, the excluded types, number of types in the class of Y, the class; see three_disjoint.md, section 5.
//   mode 1: conflict pairs that are disjoint on one of the two covered coordinates are settled; Z, Z' is an extremal conflict pair
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int m;ll L;int co[32],mem[32],pt[32];
struct Opt{ll w;vector<int> D,al;};
bool sub(unsigned a,unsigned b){return (a&~b)==0;}
int main(int c,char**v){
  ifstream in(v[1]);in>>m>>L;for(int i=0;i<m;i++)in>>co[i]>>mem[i]>>pt[i];
  unsigned K[6]={0,0,0,0,0,0},all=(1u<<m)-1;for(int i=0;i<m;i++){K[co[i]]|=1u<<i;if(mem[i]&1)K[3]|=1u<<i;if(mem[i]&2)K[4]|=1u<<i;if(mem[i]&4)K[5]|=1u<<i;}int nk=K[5]?6:5;
  // the configuration is a conflict pair: every Z, Z' trace nonempty, no point of C in both, Z|Z' contains V_2,V_3 and misses a point of V_1
  unsigned P=0;for(int i=0;i<m;i++)if(pt[i])P|=1u<<i;
  bool good=!(K[3]&K[4]&P)&&sub(K[1]|K[2],K[3]|K[4])&&(K[0]&P&~(K[3]|K[4]));
  for(int j=0;j<3;j++){good&=(K[j]&K[3]&P)&&(K[j]&K[4]&P);int n=__builtin_popcount(K[j]&P);good&=n<=3;}
  // twin convention: a rest atom sits in a cell with a point of C, except the cells inside Z & Z'
  for(int i=0;i<m;i++)if(!pt[i]&&(mem[i]&3)!=3){bool t=false;for(int k=0;k<m;k++)t|=pt[k]&&co[k]==co[i]&&(mem[k]&3)==(mem[i]&3);good&=t;}
  vector<unsigned> U;for(int s=1;s<(1<<nk);s++){unsigned u=0;for(int k=0;k<nk;k++)if(s>>k&1)u|=K[k];U.push_back(u);}sort(U.begin(),U.end());U.erase(unique(U.begin(),U.end()),U.end());
  int q;in>>q;vector<Opt> O(q);ll mass=0;
  for(auto&o:O){int a,b;in>>o.w>>a;o.D.resize(a);for(int&x:o.D)in>>x;in>>b;o.al.resize(b);for(int&x:o.al)in>>x;mass+=o.w;good&=o.w>0;
    unsigned D=0;for(int x:o.D)D|=1u<<x;int j=co[o.D[0]];good&=sub(D,K[j]);
    if(o.al.size()==1){bool t=false;for(unsigned u:U)t|=!(u&D)&&(u>>o.al[0]&1);good&=t;}
    if(o.al.size()==2){bool s=false,t=false;int a1=o.al[0],a2=o.al[1];for(unsigned u:U)if(!(u&D)){s|=(u>>a1&1)&&!(u>>a2&1);t|=(u>>a2&1)&&!(u>>a1&1);}good&=s&&t;}
    good&=o.al.size()<=2;}
  good&=mass==3*L; if(!good){puts("BAD configuration or weights");return 1;}
  ll fl;in>>fl;vector<tuple<string,string,ll>> flow(fl);for(auto&[x,y,w]:flow)in>>x>>y>>w;bool rd=!in.fail();
  int mode=0,ex=0;string ty="-";vector<string> no,cl;if(in>>mode){in>>ty>>ex;no.resize(ex);for(auto&t:no)in>>t;rd&=!in.fail();int k=0;if(in>>k){cl.resize(k);for(auto&t:cl)in>>t;rd&=!in.fail();}}
  // parent atoms: forget Y.  A type is a string over the parent atoms, in the order of first appearance
  vector<unsigned> par;for(int i=0;i<m;i++){bool f=false;if(!pt[i])for(auto&p:par){int k=__builtin_ctz(p);if(!pt[k]&&co[k]==co[i]&&(mem[k]&3)==(mem[i]&3)){p|=1u<<i;f=true;break;}}if(!f)par.push_back(1u<<i);}
  auto type=[&](unsigned E,unsigned F){string t;for(unsigned p:par)t+=!(E&p)?'0':sub(p,F)?'2':'1';return t;};
  if(nk==6)good&=type(K[5],K[5])==ty;else good&=ty=="-"&&cl.empty();if(cl.size())good&=count(cl.begin(),cl.end(),ty)>0;unsigned Sc=K[3]&K[4];
  if(mode>=1){good&=(K[1]&K[3]&K[4])&&(K[2]&K[3]&K[4]);good&=mode==1;}
  if(!good||!rd){puts("BAD file");return 1;}
  // all candidate states as (E = nonempty atoms, F = full atoms)
  unordered_map<unsigned long long,int> id;vector<pair<unsigned,unsigned>> S;
  auto key=[](unsigned E,unsigned F){return (unsigned long long)E<<32|F;};
  vector<array<unsigned,3>> tri;for(int a=0;a<nk;a++)for(int b=a+1;b<nk;b++)for(int d=b+1;d<nk;d++)tri.push_back({K[a],K[b],K[d]});
  function<void(int,unsigned,unsigned)> rec=[&](int i,unsigned E,unsigned F){
    if(i<m){rec(i+1,E,F);rec(i+1,E|1u<<i,F|1u<<i);if(!pt[i])rec(i+1,E|1u<<i,F);return;}
    int nf=0,ne=0;for(int j=0;j<3;j++){bool e=E&K[j];if(e&&!(F&K[j]&P))return;ne+=e;nf+=sub(K[j],F);}   // C_j hits every nonempty trace
    if(!nf){ if(ne<2)return;                                                                              // Lemma 11
      for(int k=3;k<nk;k++){int cv=0;bool cmp=true;for(int j=0;j<3;j++){cv+=sub(K[j],F|K[k]);cmp&=!(E&K[j]&~K[k])||sub(K[k]&K[j],F);}
        if(cv==1||(cv==0&&!cmp))return;}}                                                                 // Lemma 10
    if(!nf&&(ex||nk==6)){string t=type(E,F);for(auto&q:no)if(t==q)return;                                  // excluded types
      for(auto&q:cl)if(t==q&&!(E&Sc&~K[5])&&!sub(K[5]&Sc,F))return;                                       // Y has the smallest Z & Z' part in its class
      if(nk==6&&t==ty&&!(E&~K[5])&&!sub(K[5],F))return;}                                                 // Y is a minimal member of its type
    if(mode&&!nf&&ne==3)for(int k=3;k<nk;k++){unsigned W=K[k];                                            // is X in a conflict pair with W ?
      if(!(W&K[0]&P)||!(W&K[1]&P)||!(W&K[2]&P)||(E&W&P))continue;                                        // W has an empty trace, or a common point of C
      int un=0,bad=0;for(int j=0;j<3;j++){bool u=(K[j]&P&~W&~F),mt=E&W&K[j];un+=u;if(!u)bad+=!mt;}
      if(un==0)continue; if(un!=1||bad)return;                                                           // settled pattern
      if(k>4)continue; unsigned Y=K[7-k];                                                                // could X replace the other one, Y ?
      if((K[0]&P&~W&~F)&&!(E&K[0]&~Y)){ if(!sub(K[0]&Y,F))return; if(!(E&~Y)&&!sub(Y,F))return;}
    }
    for(auto&t:tri){unsigned p0=t[0]&~(t[1]|t[2]),p1=t[1]&~(t[0]|t[2]),p2=t[2]&~(t[0]|t[1]),o=all&~(t[0]|t[1]|t[2]);
      if(p0&&p1&&p2&&(E&o)&&!sub(p0,F)&&!sub(p1,F)&&!sub(p2,F))return;}                                   // four members without a cover
    id[key(E,F)]=S.size();S.push_back({E,F});};
  rec(0,0,0);
  // X exists => X|W exists
  vector<char> al(S.size(),1);bool ch=true;while(ch){ch=false;for(size_t i=0;i<S.size();i++)if(al[i])for(unsigned u:U){auto[E,F]=S[i];if((E&u)&~F)continue;auto it=id.find(key(E|u,F|u));if(it==id.end()||!al[it->second]){al[i]=0;ch=true;break;}}}
  vector<ll> b(S.size());size_t n=0;
  for(size_t i=0;i<S.size();i++)if(al[i]){n++;auto[E,F]=S[i];ll s=-18*L;
    for(auto&o:O){bool fu=true,hit=false;for(int x:o.D){fu&=F>>x&1;hit|=E>>x&1;}for(int x:o.al)hit&=!(E>>x&1);int h=fu?6:hit?(o.al.size()==0?2:o.al.size()==1?3:6):0;s+=2*o.w*h;}b[i]=s;}
  bool f=true;
  for(auto&[x,y,w]:flow){f&=w>0;unsigned E=0,F=0,E2=0,F2=0;for(int i=0;i<m;i++){if(x[i]!='0')E|=1u<<i;if(x[i]=='2')F|=1u<<i;if(y[i]!='0')E2|=1u<<i;if(y[i]=='2')F2|=1u<<i;}
    bool ok=false;for(unsigned u:U)ok|=!((E&u)&~F)&&!sub(u,F)&&(E|u)==E2&&(F|u)==F2;
    auto a=id.find(key(E,F)),d=id.find(key(E2,F2));if(!ok||a==id.end()||d==id.end()){f=false;break;}
    b[a->second]+=w;b[d->second]-=w;}
  ll mn=LLONG_MAX,top=0;for(size_t i=0;i<S.size();i++)if(al[i]){mn=min(mn,b[i]);if(S[i].second==all)top=b[i];}
  printf("%s states %zu options %d payments %lld min balance %lld balance of V1|V2|V3 %lld -> %s\n",v[1],n,q,fl,mn,top,f&&mn>=0&&top>0?"OK":"FAILED");return !(f&&mn>=0&&top>0);
}
