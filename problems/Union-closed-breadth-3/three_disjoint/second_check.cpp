// A second checker for the 30 certificates, written separately from check.cpp.   usage: second_check file
// It uses the conditions of three_disjoint.md in another form: (1) C hits every nonempty trace; (2) no nonempty member lies properly inside a V_j;
// (3) breadth <= 3 with any three known members (this contains Facts 1 and 2); (4) closure under unions with known members;
// (5), (6) and the choice of Y, with the types a, b, c, d computed from their definition in section 5 and not read from the file.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef long long ll; typedef unsigned long long ull;
int main(int c,char**v){ if(c<2)return 2; ifstream in(v[1]); int m; ll L; in>>m>>L; vector<int> co(m),me(m),pt(m); for(int i=0;i<m;i++)in>>co[i]>>me[i]>>pt[i];
 vector<u> KM(6,0); u P=0,ALL=(1u<<m)-1; for(int i=0;i<m;i++){KM[co[i]]|=1u<<i; for(int b=0;b<3;b++)if(me[i]>>b&1)KM[3+b]|=1u<<i; if(pt[i])P|=1u<<i;}
 if(!KM[5])KM.pop_back(); int nk=KM.size(); u V[3]={KM[0],KM[1],KM[2]},Z=KM[3],W=KM[4],Y=nk==6?KM[5]:0;
 set<u> Us; for(int s=1;s<1<<nk;s++){u x=0;for(int k=0;k<nk;k++)if(s>>k&1)x|=KM[k];Us.insert(x);} vector<u> U(Us.begin(),Us.end());
 int q;in>>q; struct O{ll w;u D;vector<int>a;};vector<O> op(q); ll mass=0;
 for(auto&o:op){int k,x;in>>o.w>>k;o.D=0;while(k--){in>>x;o.D|=1u<<x;}in>>k;while(k--){in>>x;o.a.push_back(x);} mass+=o.w; assert(o.w>0&&o.D);
   assert(!(o.D&~V[0])||!(o.D&~V[1])||!(o.D&~V[2])); assert(o.a.size()<=2);
   if(o.a.size()){bool g=false; for(u A:U)for(u B:U)if(!((A|B)&o.D)){u a=1u<<o.a[0],b=1u<<o.a.back(); if(o.a.size()==1)g|=!!(A&a); else g|=(A&a)&&!(B&a)&&(B&b)&&!(A&b);} assert(g);}}
 assert(mass==3*L); int nf;in>>nf; vector<array<string,2>> fs(nf); vector<ll> fw(nf); for(int i=0;i<nf;i++)in>>fs[i][0]>>fs[i][1]>>fw[i]; assert(in); 
 string nm=v[1]; nm=nm.substr(nm.find_last_of('/')+1); nm=nm.substr(0,nm.size()-4); bool mode=nm=="sss3"||nm=="sss4"||nm=="t4"||nm=="root3"||nm.size()==1;
 // types a-d of section 5 by set conditions
 u N=0;for(int i=0;i<m;i++)if(co[i]==0&&!(me[i]&3))N|=1u<<i; u Np=N&P,R=N&~P,S2=Z&W&V[1],S3=Z&W&V[2],zo=Z&~W,wo=W&~Z;
 auto part=[](u s,u E,u F){return (E&s)&&(s&~F);};
 auto typ=[&](u E,u F)->char{ if(!part(S2,E,F)||!part(S3,E,F)||(E&Np))return 0;
   if(!(wo&~F)&&!(E&zo)){ if(part(R,E,F))return 'a'; if(!(R&~F))return 'c'; return 0;}
   if(!(zo&~F)&&!(E&wo)&&part(R,E,F))return 'b';
   if(!(E&V[0])&&!(E&zo)&&!((wo&(V[1]|V[2]))&~F))return 'd'; return 0;};
 string exc="",cls=""; if(nm=="root3")exc="abcd"; if(nm=="a"||nm=="c")cls="ac"; if(nm=="b"){exc="ac";cls="b";} if(nm=="d"){exc="abc";cls="d";}
 if(nk==6)assert(typ(Y,Y)==nm[0]);
 vector<array<u,4>> T; for(int a=0;a<nk;a++)for(int b=a+1;b<nk;b++)for(int d=b+1;d<nk;d++){u A=KM[a],B=KM[b],D=KM[d]; array<u,4> t={A&~(B|D),B&~(A|D),D&~(A|B),ALL&~(A|B|D)}; if(t[0]&&t[1]&&t[2])T.push_back(t);}
 vector<pair<u,u>> tr[3]; for(int j=0;j<3;j++){vector<int> at;for(int i=0;i<m;i++)if(co[i]==j)at.push_back(i); int n=1;for(size_t i=0;i<at.size();i++)n*=3; for(int s=0;s<n;s++){u E=0,F=0;int r=s;bool ok=true;for(int i:at){int d=r%3;r/=3;if(d)E|=1u<<i;if(d==2)F|=1u<<i;if(d==1&&pt[i])ok=false;} if(ok&&(!E||(E&P)))tr[j].push_back({E,F});}}
 vector<ull> st; auto bad=[&](u E,u F){for(auto&t:T)if((E&t[3])&&(t[0]&~F)&&(t[1]&~F)&&(t[2]&~F))return true;return false;};
 auto conflict=[&](u E,u F,u K,int&unc){ // X (three traces) and K: conflict pair? unc = mask of V_j with an uncovered C point
   unc=0; for(int j=0;j<3;j++){if(!(E&V[j])||!(K&V[j]&P))return false; if(V[j]&P&~K&~F)unc|=1<<j;} return !(E&K&P)&&unc;};
 for(auto&a:tr[0])for(auto&b:tr[1])for(auto&d:tr[2]){u E=a.first|b.first|d.first,F=a.second|b.second|d.second; if(!E)continue;
   bool k0=true;for(u x:V)if(!(x&~F))k0=false; if(k0&&(!!a.first+!!b.first+!!d.first)<2)continue; if(bad(E,F))continue;
   if(k0&&mode){ char t=typ(E,F); if(t&&exc.find(t)!=string::npos)continue;
     if(t&&nk==6&&cls.find(t)!=string::npos){u S=S2|S3; if(!(E&S&~Y)&&(Y&S&~F))continue; if(t==nm[0]&&!(E&~Y)&&(Y&~F))continue;}
     bool dead=false; for(int k=3;k<nk;k++){int un; if(!conflict(E,F,KM[k],un))continue; if(__builtin_popcount(un)!=1){dead=true;break;} for(int j=0;j<3;j++)if(!(un>>j&1)&&!(E&KM[k]&V[j]))dead=true;
        if(k<5&&un==1){u o=k==3?W:Z; if(!(E&V[0]&~o)){ if(o&V[0]&~F)dead=true; else if(!(E&~o)&&(o&~F))dead=true;}} }
     if(dead)continue; }
   st.push_back((ull)E<<32|F);}
 sort(st.begin(),st.end()); auto find=[&](u E,u F)->ll{ull k=(ull)E<<32|F;auto i=lower_bound(st.begin(),st.end(),k);return i!=st.end()&&*i==k?i-st.begin():-1;};
 vector<char> al(st.size(),1); for(bool ch=true;ch;){ch=false;for(size_t i=0;i<st.size();i++)if(al[i]){u E=st[i]>>32,F=st[i];for(u x:U)if(!(x&E&~F)){ll k=find(E|x,F|x);if(k<0||!al[k]){al[i]=0;ch=true;break;}}}}
 vector<ll> bal(st.size()); size_t n=0; for(size_t i=0;i<st.size();i++){n+=al[i];u E=st[i]>>32,F=st[i];ll s=-18*L;for(auto&o:op){int h=0;if(!(o.D&~F))h=6;else if(E&o.D){bool cl=true;for(int x:o.a)if(E>>x&1)cl=false;if(cl)h=o.a.empty()?2:o.a.size()==1?3:6;}s+=2*h*o.w;}bal[i]=s;}
 bool good=true; for(int i=0;i<nf;i++){u e[2]={0,0},f[2]={0,0};for(int s=0;s<2;s++)for(int k=0;k<m;k++){char ch=fs[i][s][k];if(ch!='0')e[s]|=1u<<k;if(ch=='2')f[s]|=1u<<k;}
   bool ok=fw[i]>0;bool w=false;for(u x:U)if(!(x&e[0]&~f[0])&&(x&~f[0])&&(e[0]|x)==e[1]&&(f[0]|x)==f[1])w=true; ll a=find(e[0],f[0]),b=find(e[1],f[1]); if(!ok||!w){good=false;break;} if(a>=0)bal[a]+=fw[i]; if(b>=0)bal[b]-=fw[i];}
 ll mn=1LL<<60;for(size_t i=0;i<st.size();i++)if(al[i])mn=min(mn,bal[i]); ll top=find(ALL,ALL); good&=mn>=0&&top>=0&&bal[top]>0;
 printf("%s states %zu min balance %lld balance of V1|V2|V3 %lld -> %s\n",v[1],n,mn,bal[top],good?"OK":"FAILED");
 return !good;}
