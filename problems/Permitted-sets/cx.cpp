// enumerate simplicial complexes on n vertices (all vertices present) up to isomorphism, realize each, print integer matrix (diag Q)
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u; int n; vector<vector<int>> P; vector<array<u,8>> dummy;
vector<vector<unsigned char>> pf;
u canon(u c){u b=~0ull;for(auto&p:pf){u r=0;for(u t=c;t;t&=t-1)r|=1ull<<p[__builtin_ctzll(t)];b=min(b,r);}return b;}
mt19937_64 R(7);
double me(const double*A,int s,double*v){ // min eig by jacobi
 int id[6],k=0;for(int i=0;i<n;i++)if(s>>i&1)id[k++]=i;double M[6][6],V[6][6];
 for(int i=0;i<k;i++)for(int j=0;j<k;j++)M[i][j]=A[id[i]*6+id[j]],V[i][j]=i==j;
 for(int sw=0;sw<12;sw++){double o=0;for(int i=0;i<k;i++)for(int j=0;j<i;j++)o+=M[i][j]*M[i][j];if(o<1e-22)break;
  for(int p=0;p<k;p++)for(int q=p+1;q<k;q++){if(fabs(M[p][q])<1e-15)continue;double th=(M[q][q]-M[p][p])/(2*M[p][q]);double t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1));double c=1/sqrt(t*t+1),s1=t*c;
   for(int i=0;i<k;i++){double a=M[i][p],b=M[i][q];M[i][p]=c*a-s1*b;M[i][q]=s1*a+c*b;}
   for(int i=0;i<k;i++){double a=M[p][i],b=M[q][i];M[p][i]=c*a-s1*b;M[q][i]=s1*a+c*b;}
   for(int i=0;i<k;i++){double a=V[i][p],b=V[i][q];V[i][p]=c*a-s1*b;V[i][q]=s1*a+c*b;}}}
 int m=0;for(int i=1;i<k;i++)if(M[i][i]<M[m][m])m=i;for(int i=0;i<6;i++)v[i]=0;for(int i=0;i<k;i++)v[id[i]]=V[i][m];return M[m][m];}
bool pdx(const long long*B,int s){int id[6],k=0;for(int i=0;i<n;i++)if(s>>i&1)id[k++]=i;__int128 M[6][6],pr=1;for(int i=0;i<k;i++)for(int j=0;j<k;j++)M[i][j]=B[id[i]*6+id[j]];
 for(int a=0;a<k;a++){if(M[a][a]<=0)return false;for(int i=a+1;i<k;i++)for(int j=a+1;j<k;j++)M[i][j]=(M[i][j]*M[a][a]-M[i][a]*M[a][j])/pr;pr=M[a][a];}return true;}
bool realize(u c,long long*B,int&tries){vector<int>F,N;for(int s=1;s<1<<n;s++){if(c>>s&1){bool mx=true;for(int i=0;i<n;i++)if(!(s>>i&1)&&(c>>(s|1<<i)&1))mx=false;if(mx)F.push_back(s);}else{bool mn=true;for(int i=0;i<n;i++)if((s>>i&1)&&!(c>>(s^(1<<i))&1))mn=false;if(mn)N.push_back(s);}}
 normal_distribution<double>g;for(tries=1;tries<=3000;tries++){double A[36]={0};for(int i=0;i<n;i++){A[7*i]=1;for(int j=0;j<i;j++)A[i*6+j]=A[j*6+i]=.5*g(R);}double d=.02,v[6];
  for(int it=0;it<1500;it++){double G[36]={0};bool ok=true;for(int s:F){double l=me(A,s,v);if(l<d){if(l<d/2)ok=false;double w=min(1.,(d-l)*5+.1);for(int i=0;i<n;i++)for(int j=0;j<n;j++)G[i*6+j]+=w*v[i]*v[j];}}
   for(int s:N){double l=me(A,s,v);if(l>-d){if(l>-d/2)ok=false;double w=min(1.,(l+d)*5+.1);for(int i=0;i<n;i++)for(int j=0;j<n;j++)G[i*6+j]-=w*v[i]*v[j];}}
   if(ok){for(long long Q:{20,50,200,1000}){for(int i=0;i<n;i++)for(int j=0;j<n;j++)B[i*6+j]=llround(A[i*6+j]*Q);bool y=true;for(int s=1;s<1<<n&&y;s++)if(pdx(B,s)!=(bool)(c>>s&1))y=false;if(y)return true;}}
   double st=.1/(1+it*.004);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)A[i*6+j]+=st*G[i*6+j];}}
 return false;}
int main(int c,char**a){n=atoi(a[1]);vector<int>p(n);iota(p.begin(),p.end(),0);do{vector<unsigned char>q(1<<n);for(int s=0;s<1<<n;s++){int r=0;for(int i=0;i<n;i++)if(s>>i&1)r|=1<<p[i];q[s]=r;}pf.push_back(q);}while(next_permutation(p.begin(),p.end()));
 u st=0;for(int i=0;i<n;i++)st|=1ull<<(1<<i);set<u>S{canon(st)};vector<u>fr(S.begin(),S.end());while(fr.size()){vector<u>nf;for(u x:fr)for(int s=1;s<1<<n;s++)if(!(x>>s&1)){bool mn=true;for(int i=0;i<n;i++)if((s>>i&1)&&!(x>>(s^(1<<i))&1)){mn=false;break;}if(!mn)continue;u y=canon(x|1ull<<s);if(S.insert(y).second)nf.push_back(y);}fr=nf;}
 fprintf(stderr,"n=%d complexes %zu\n",n,S.size());int bad=0,mx=0;for(u x:S){long long B[36];int t;if(!realize(x,B,t)){bad++;printf("%llu FAIL\n",(unsigned long long)x);continue;}mx=max(mx,t);printf("%llu",(unsigned long long)x);for(int i=0;i<n;i++)for(int j=0;j<=i;j++)printf(" %lld",B[i*6+j]);puts("");}
 fprintf(stderr,"fail %d max restarts %d\n",bad,mx);}
