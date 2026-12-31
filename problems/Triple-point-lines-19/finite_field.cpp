// Exhaustive search over F_p: all drawings of each class, and all extensions to 19 points realizing an STS(19).
// g++ -O2 -o finite_field finite_field.cpp ; ./finite_field 13            (reads classes.txt, written by classify.py)
// control: ./finite_field 11 1 0 9 control12.txt 12                      (12 points and 14 blocks of the known example)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef array<int,3> P3; int p; vector<int> inv_;
static inline P3 cr(const P3&a,const P3&b){return {(int)((((ll)a[1]*b[2]-(ll)a[2]*b[1])%p+p)%p),(int)((((ll)a[2]*b[0]-(ll)a[0]*b[2])%p+p)%p),(int)((((ll)a[0]*b[1]-(ll)a[1]*b[0])%p+p)%p)};}
static inline int dt(const P3&a,const P3&b){return ((ll)a[0]*b[0]+(ll)a[1]*b[1]+(ll)a[2]*b[2])%p;}
static inline bool z(const P3&a){return !(a[0]|a[1]|a[2]);}
struct St{int q;vector<pair<int,int>>b;}; struct Pl{int np;int fr[4];vector<St>st;vector<array<int,3>> B;};
long long nreal,nsts; map<vector<array<int,3>>,int> found; set<vector<int>> classes;
int NW=11,K=8,EE=2; vector<array<int,3>> NB; vector<pair<int,int>> Lv; P3 V[19];
int curid;
struct Cand{int e,f;P3 v;};
void extend(){ nreal++; int m=Lv.size(); static P3 ln[32]; for(int i=0;i<m;i++)ln[i]=cr(V[Lv[i].first],V[Lv[i].second]);
  static vector<Cand> C; C.clear(); vector<int> at[32];
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){ P3 v=cr(ln[i],ln[j]); if(z(v))continue; int es=0,ws=0,c=0;bool ok=true;
    for(int k=0;k<m&&ok;k++)if(!dt(ln[k],v)){ if(k<j&&k!=i){ok=false;break;} int q=(1<<Lv[k].first)|(1<<Lv[k].second); if(ws&q)ok=false; ws|=q;es|=1<<k;c++;}
    if(!ok||c!=EE)continue;
    int w[12],k=0;for(int x=0;x<NW;x++)if(!(ws>>x&1))w[k++]=x; P3 l[12];
    for(int x=0;x<k&&ok;x++){l[x]=cr(v,V[w[x]]);if(z(l[x])){ok=false;break;} for(int y=0;y<NW;y++)if(y!=w[x]&&!dt(l[x],V[y])){ok=false;break;}}
    if(ok){for(int q=0;q<m;q++)if(es>>q&1)at[q].push_back(C.size()); C.push_back({es,ws,v});}}
  for(int i=0;i<m;i++)if(at[i].empty())return;
  int n=C.size(); vector<vector<signed char>> co(n,vector<signed char>(n,-1));
  auto comp=[&](int x,int y)->int{ if(co[x][y]!=-1)return co[x][y]; int r=-2; auto&A=C[x];auto&D=C[y]; if(!(A.e&D.e)){P3 l=cr(A.v,D.v); if(!z(l)){int c=0,w=-1;for(int k=0;k<NW;k++)if(!dt(l,V[k])){c++;w=k;} if(c==1)r=w;}} return co[x][y]=co[y][x]=r;};
  vector<int> ch; 
  function<void(int)> go=[&](int used){ if((int)ch.size()==K){ // third-point consistency
      vector<array<int,3>> T; for(int a=0;a<K;a++){int um=0;for(int b=0;b<K;b++)if(b!=a){int w=comp(ch[a],ch[b]);if(um>>w&1)return;um|=1<<w;}}
      nsts++; vector<int> o; for(int k=0;k<NW;k++)for(int c=0;c<3;c++)o.push_back(V[k][c]); for(int a:ch)for(int c=0;c<3;c++)o.push_back(C[a].v[c]); if(classes.size()<20&&classes.insert(o).second){printf("p=%d class=%d STS:",p,curid);for(int x=0;x<57;x++)printf(" %d",o[x]);puts("");} return;}
    int bi=-1,bc=1e9; for(int i=0;i<m;i++)if(!(used>>i&1)){int c=0;for(int x:at[i]){auto&A=C[x];if(used&A.e)continue;c++;} if(c<bc){bc=c;bi=i;}}
    if(!bc)return; for(int x:at[bi]){auto&A=C[x];if(used&A.e)continue;bool ok=true;int um=0;for(int y:ch){int w=comp(x,y);if(w<0||(um>>w&1)){ok=false;break;}um|=1<<w;}if(!ok)continue;ch.push_back(x);go(used|A.e);ch.pop_back();}};
  go(0);}
Pl*L; 
void rec(size_t i){ if(i==L->st.size()){ for(auto&T:NB)if(!dt(cr(V[T[0]],V[T[1]]),V[T[2]]))return; extend(); return;}
  auto&S=L->st[i]; P3 v; if(S.b.size()>=2){ v=cr(cr(V[S.b[0].first],V[S.b[0].second]),cr(V[S.b[1].first],V[S.b[1].second])); if(z(v))return; for(size_t k=2;k<S.b.size();k++)if(dt(cr(V[S.b[k].first],V[S.b[k].second]),v))return; V[S.q]=v; rec(i+1);}
  else if(S.b.size()==1){P3 a=V[S.b[0].first],b=V[S.b[0].second]; for(int u=1;u<p;u++){for(int c=0;c<3;c++)v[c]=((ll)u*a[c]+b[c])%p; V[S.q]=v; rec(i+1);}}
  else {for(int x=0;x<p;x++)for(int y=0;y<p;y++){V[S.q]={x,y,1};rec(i+1);} for(int x=0;x<p;x++){V[S.q]={x,1,0};rec(i+1);} V[S.q]={1,0,0};rec(i+1);}}
int main(int c,char**a){ p=atoi(a[1]); int md=c>2?atoi(a[2]):1,rs=c>3?atoi(a[3]):0; ifstream f(c>5?a[5]:"classes.txt"); if(c>6){NW=atoi(a[6]);K=19-NW;EE=(NW-(K-1))/2;} int NBk=(NW*(NW-1)/2-K*EE)/3; string s; int id=-1; int maxnp=c>4?atoi(a[4]):9;
  while(getline(f,s)){id++; if(id%md!=rs)continue; istringstream I(s);Pl l;int ns;I>>l.np;for(int i=0;i<4;i++)I>>l.fr[i];I>>ns;for(int i=0;i<ns;i++){St t;int k;I>>t.q>>k;while(k--){int x,y;I>>x>>y;t.b.push_back({x,y});}l.st.push_back(t);}l.B.resize(NBk);for(auto&b:l.B)for(int&x:b)I>>x; if(l.np>maxnp)continue;
    bool pr[12][12]={};set<array<int,3>>bs;for(auto&b:l.B){array<int,3>t{b[0],b[1],b[2]};sort(t.begin(),t.end());bs.insert(t);for(int x:b)for(int y:b)pr[x][y]=1;} NB.clear();Lv.clear();for(int x=0;x<NW;x++)for(int y=x+1;y<NW;y++){if(!pr[x][y])Lv.push_back({x,y});for(int zz=y+1;zz<NW;zz++)if(!bs.count({x,y,zz}))NB.push_back({x,y,zz});}
    L=&l;curid=id; V[l.fr[0]]={1,0,0};V[l.fr[1]]={0,1,0};V[l.fr[2]]={0,0,1};V[l.fr[3]]={1,1,1}; rec(0);}
  printf("p=%d r=%d realizations=%lld STS=%lld\n",p,rs,nreal,nsts);}
