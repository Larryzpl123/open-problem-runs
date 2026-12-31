// usage: tri7 THREADS                      enumerate the classes into tri7.bin
//        tri7 THREADS LO HI STEP [LIST]    solve classes LO..HI in steps of STEP, or those in the file LIST with more restarts;
//        prints the unsolved ones. With DUMP=1 set, also prints the matrices found.
// All 3-uniform hypergraphs H on 7 points up to isomorphism (H = non-permitted triples). For each, find an integer symmetric
// matrix (diag 1000) with |a_ij|<1000 whose PD triples are exactly the triples outside H and with no PD 4-set. Exact integer check.
#include <bits/stdc++.h>
#include <thread>
using namespace std;typedef uint64_t u;typedef long long ll;
int T[35][3],Q[35][4],TI[7][7][7],EI[7][7],E[21][2],TE[35][3],QT[35][4];u tab[5040][4][512];
u canon(u x){u b=~0ull;for(int p=0;p<5040;p++){u r=tab[p][3][x>>27];if((r|(511))<0)continue;r|=tab[p][0][x&511]|tab[p][1][x>>9&511]|tab[p][2][x>>18&511];if(r<b)b=r;}return b;}
struct Rng{u s;double U(){s^=s<<13;s^=s>>7;s^=s<<17;return (s>>11)*0x1p-53;}double N(){return sqrt(-2*log(U()+1e-300))*cos(6.283185307*U());}};
ll d3(const int*a,int t){ll x=a[TE[t][0]],y=a[TE[t][1]],z=a[TE[t][2]];return 1000000000ll+2*x*y*z-1000*(x*x+y*y+z*z);}
bool exact(const int*a,u H){for(int e=0;e<21;e++)if(abs(a[e])>=1000)return false;for(int t=0;t<35;t++)if((d3(a,t)>0)!=!(H>>t&1))return false;
 for(int q=0;q<35;q++){bool f=true;for(int k=0;k<4;k++)if(H>>QT[q][k]&1)f=false;if(!f)continue;__int128 M[4][4],pr=1;for(int i=0;i<4;i++)for(int j=0;j<4;j++)M[i][j]=i==j?1000:a[EI[Q[q][i]][Q[q][j]]];
  bool pd=true;for(int c=0;c<4&&pd;c++){if(M[c][c]<=0){pd=false;break;}for(int i=c+1;i<4;i++)for(int j=c+1;j<4;j++)M[i][j]=(M[i][j]*M[c][c]-M[i][c]*M[c][j])/pr;pr=M[c][c];}if(pd)return false;}return true;}
bool solve(u H,Rng&R,double*a,int tries,bool warm){int f4[35],n4=0;for(int q=0;q<35;q++){bool f=true;for(int k=0;k<4;k++)if(H>>QT[q][k]&1)f=false;if(f)f4[n4++]=q;}
 for(int tr=0;tr<tries;tr++){if(tr||!warm)for(int e=0;e<21;e++)a[e]=.55*R.N();
  for(int it=0;it<800;it++){double g[21]={0};bool ok=true;for(int e=0;e<21;e++){if(a[e]>.985)a[e]=.985;if(a[e]<-.985)a[e]=-.985;}
   for(int t=0;t<35;t++){int*E3=TE[t];double x=a[E3[0]],y=a[E3[1]],z=a[E3[2]],d=1+2*x*y*z-x*x-y*y-z*z;double s=H>>t&1?-1:1,l=s*d,h=.02-l;if(h>0){if(h>.012)ok=false;s*=min(h*4+.05,1.);g[E3[0]]+=s*(y*z-x);g[E3[1]]+=s*(x*z-y);g[E3[2]]+=s*(x*y-z);}}
   for(int k=0;k<n4;k++){int*q=Q[f4[k]];double M[4][4];for(int i=0;i<4;i++)for(int j=0;j<4;j++)M[i][j]=i==j?1:a[EI[q[i]][q[j]]];
    double C[4][4],d=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++){if(i==j&&i)continue;if(j<i)continue;int r[3],c[3],m=0;for(int z=0;z<4;z++)if(z!=i)r[m++]=z;m=0;for(int z=0;z<4;z++)if(z!=j)c[m++]=z;
      C[i][j]=((i+j)&1?-1:1)*(M[r[0]][c[0]]*(M[r[1]][c[1]]*M[r[2]][c[2]]-M[r[1]][c[2]]*M[r[2]][c[1]])-M[r[0]][c[1]]*(M[r[1]][c[0]]*M[r[2]][c[2]]-M[r[1]][c[2]]*M[r[2]][c[0]])+M[r[0]][c[2]]*(M[r[1]][c[0]]*M[r[2]][c[1]]-M[r[1]][c[1]]*M[r[2]][c[0]]));}
    for(int j=0;j<4;j++)d+=M[0][j]*C[0][j];double h=.02+d;if(h>0){if(h>.012)ok=false;double s=min(h*4+.05,1.);for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)g[EI[q[i]][q[j]]]-=s*C[i][j];}}
   if(ok){int b[21];for(int e=0;e<21;e++)b[e]=lround(a[e]*1000);if(exact(b,H))return true;}
   double st=.25/(1+it*.004);for(int e=0;e<21;e++)a[e]+=st*g[e];}}
 return false;}
int main(int c,char**v){const char*lst=c>5?v[5]:nullptr;bool dump=getenv("DUMP");int k=0;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){E[k][0]=i;E[k][1]=j;EI[i][j]=EI[j][i]=k++;}k=0;
 // order triples so that those containing point 6 are the last 15
 for(int m=2;m<7;m++)for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){int p[3]={i,j,m};T[k][0]=i;T[k][1]=j;T[k][2]=m;sort(p,p+3);do TI[p[0]][p[1]][p[2]]=k;while(next_permutation(p,p+3));TE[k][0]=EI[i][j];TE[k][1]=EI[i][m];TE[k][2]=EI[j][m];k++;}
 k=0;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int d=b+1;d<7;d++)for(int e=d+1;e<7;e++){int q[4]={a,b,d,e};for(int i=0;i<4;i++){Q[k][i]=q[i];int r[3],m=0;for(int j=0;j<4;j++)if(j!=i)r[m++]=q[j];QT[k][i]=TI[r[0]][r[1]][r[2]];}k++;}
 int p[7]={0,1,2,3,4,5,6},n=0;vector<int>fix6;do{for(int b=0;b<4;b++)for(int x=0;x<512;x++){u r=0;for(int i=0;i<9;i++)if((x>>i&1)&&b*9+i<35){int*t=T[b*9+i];r|=1ull<<TI[p[t[0]]][p[t[1]]][p[t[2]]];}tab[n][b][x]=r;}if(p[6]==6)fix6.push_back(n);n++;}while(next_permutation(p,p+7));
 const char*fn="tri7.bin";vector<u>H;FILE*f=fopen(fn,"rb");int nt=atoi(v[1]);
 if(!f){ // canonical form: over the 7 choices of deleted vertex, (class of the 6-point part, least link graph under its stabilizer)
  // bits 0..19 = triples inside {0..5}; bits 20..34 = link of 6 (pairs i<j in TE order)
  vector<int>cls(1<<20,-1);vector<uint16_t>tr(1<<20);vector<u>rep;vector<vector<int>>st;int P=fix6.size();
  vector<uint16_t>ga((size_t)P<<15);for(int q=0;q<P;q++)for(int y=0;y<1<<15;y++){u r=0;u h=(u)y<<20;r=tab[fix6[q]][0][h&511]|tab[fix6[q]][1][h>>9&511]|tab[fix6[q]][2][h>>18&511]|tab[fix6[q]][3][h>>27];ga[((size_t)q<<15)+y]=r>>20;}
  auto act=[&](int q,u x){return tab[q][0][x&511]|tab[q][1][x>>9&511]|tab[q][2][x>>18&511]|tab[q][3][x>>27];};
  map<vector<int>,int>dummy;vector<int>inv(P);{ // inverse perms within S6
   for(int q=0;q<P;q++)for(int w=0;w<P;w++){bool ok=true;for(int t=0;t<20&&ok;t++)if(act(fix6[w],act(fix6[q],1ull<<t))!=1ull<<t)ok=false;if(ok){inv[q]=w;break;}}}
  for(u x=0;x<1<<20;x++)if(cls[x]<0){int id=rep.size();rep.push_back(x);st.push_back({});for(int q=0;q<P;q++){u r=act(fix6[q],x);if(r==x)st[id].push_back(q);if(cls[r]<0){cls[r]=id;tr[r]=inv[q];}}}
  int mv[7];for(int z=0;z<7;z++){int w=0;iota(p,p+7,0);do{if(p[z]==6){mv[z]=w;break;}w++;}while(next_permutation(p,p+7));}
  fprintf(stderr,"6-point classes %zu\n",rep.size());size_t R=rep.size();vector<vector<u>>o(nt);vector<thread>th;
  for(int w=0;w<nt;w++)th.emplace_back([&,w]{for(size_t i=w;i<R;i+=nt)for(u y=0;y<1<<15;y++){bool mn=true;for(int q:st[i])if(ga[((size_t)q<<15)+y]<y){mn=false;break;}if(!mn)continue;u h=rep[i]|y<<20;u key=(u)i<<15|y;
    for(int z=0;z<6&&mn;z++){u g=act(mv[z],h);u x=g&0xfffff;u c2=cls[x];if(c2>i)continue;if(c2<i){mn=false;break;}int l=ga[((size_t)tr[x]<<15)+(g>>20)];for(int q:st[c2])if(ga[((size_t)q<<15)+l]<y){mn=false;break;}}
    if(mn)o[w].push_back(h);}});for(auto&t:th)t.join();for(auto&x:o)H.insert(H.end(),x.begin(),x.end());sort(H.begin(),H.end());f=fopen(fn,"wb");fwrite(H.data(),8,H.size(),f);fclose(f);fprintf(stderr,"classes %zu\n",H.size());if(c<3)return 0;}
 else{fclose(f);ifstream g(fn,ios::binary|ios::ate);H.resize(g.tellg()/8);g.seekg(0);g.read((char*)H.data(),H.size()*8);}
 int TR=lst?20000:40;if(lst){H.clear();ifstream g(lst);u x;while(g>>x)H.push_back(x);}
 ll lo=atoll(v[2]),hi=min<ll>(atoll(v[3]),H.size());int step=c>4?atoi(v[4]):1;vector<vector<u>>bad(nt);vector<thread>th;atomic<ll>done{0};for(int w=0;w<nt;w++)th.emplace_back([&,w]{Rng R{88172645463325252ull+w*7919};double a[21];bool warm=false;for(ll i=lo+w*step;i<hi;i+=nt*step){bool y=solve(H[i],R,a,TR,warm);warm=y;if(!y)bad[w].push_back(H[i]);else if(dump){string q=to_string(H[i]);for(int e=0;e<21;e++)q+=" "+to_string(lround(a[e]*1000));q+="\n";fputs(q.c_str(),stdout);}done++;}});for(auto&t:th)t.join();
 ll nb=0;for(auto&b:bad)for(u x:b){printf("%llu\n",(unsigned long long)x);nb++;}fprintf(stderr,"range %lld-%lld done %lld unsolved %lld\n",lo,hi,(ll)done,nb);}
