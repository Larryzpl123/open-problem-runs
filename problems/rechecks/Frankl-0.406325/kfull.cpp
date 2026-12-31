// For each y-law and each b interval: find a0,k0,l (l>=-om) with a0+k0*beta+l*(v-s) <= Phi on all grid columns
// and a0+k0*b_e >= rhs_e at both ends b_e, with room. Cutting planes on a small 3-variable LP.
#include <vector>
#include <cmath>
#include <algorithm>
using namespace std; typedef double D;
struct Con{D a,b,c;}; // t + a*k + b*l <= c
// maximize t over (t,k,l), |k|<=K, -om<=l<=Lmax ; Seidel style: small sets
static D solve3(const vector<Con>&C,D om,D&k,D&l){const D K=60,LM=60;int n=C.size();
  // fixed (k,l): t=min(c-a k-b l). incremental LP in 3 variables
  k=0;l=max(-om,0.);int m=n;D t=1e9;auto lim=[&](int i,D k,D l){return C[i].c-C[i].a*k-C[i].b*l;};
  // start with first constraint tight at a box corner
  auto two=[&](int i,int upto){ // on plane t=c_i-a_i k-b_i l maximize subject to constraints <upto: g_j: (a_j-a_i)k+(b_j-b_i)l<=c_j-c_i
    D ok=C[i].a>0?-K:K,ol=C[i].b>0?-om:LM;k=ok;l=ol;
    for(int j=0;j<upto;j++){D p=C[j].a-C[i].a,q=C[j].b-C[i].b,r=C[j].c-C[i].c;if(p*k+q*l<=r+1e-13)continue;
      D nn=p*p+q*q;if(nn<1e-26)return false;D x0=p*r/nn,y0=q*r/nn,dx=-q,dy=p,lo=-1e18,hi=1e18;
      auto cut=[&](D g,D h){if(fabs(g)<1e-15){if(h<-1e-11)hi=lo-1;return;}D v=h/g;if(g>0)hi=min(hi,v);else lo=max(lo,v);};
      cut(dx,K-x0);cut(-dx,K+x0);cut(dy,LM-y0);cut(-dy,om+y0);
      for(int e=0;e<j;e++){D P=C[e].a-C[i].a,Q=C[e].b-C[i].b,S=C[e].c-C[i].c;cut(P*dx+Q*dy,S-P*x0-Q*y0);}
      if(lo>hi+1e-9*(1+fabs(lo)))return false;D ob=-(C[i].a*dx+C[i].b*dy),w=ob>0?hi:lo;k=x0+w*dx;l=y0+w*dy;}
    return true;};
  two(0,0);t=lim(0,k,l);
  for(int i=1;i<m;i++)if(lim(i,k,l)<t-1e-13){if(!two(i,i))return -1e9;t=lim(i,k,l);}
  return t;}
extern "C" int run(int ny,int nc,int m,const D*Y,const D*u,const D*be,const D*v,const D*H,const D*Lq,const D*R,const D*nu,const D*b,const int*mix,D om,D s,D need,D*out){
  vector<D> f(nc);D low=1e9;long long cases=0,ev=0,laws=0;int bad=0;vector<D> K(m,0.),L(m,0.);vector<D> vs(nc);for(int i=0;i<nc;i++)vs[i]=v[i]-s;
  for(int q=0;q<ny;q++){if(Y[q]==0)continue;vector<pair<int,int>> P{{q,q}};if(mix[q])for(int a=0;a<q;a++)for(int c=q+1;c<ny;c++)P.push_back({a,c});
    for(auto&pr:P){laws++;int a=pr.first,c=pr.second;D w=a==c?0:(Y[q]-Y[a])/(Y[c]-Y[a]),U=(1-w)*u[a]+w*u[c];const D*Ha=H+(size_t)a*nc,*Hc=H+(size_t)c*nc,*l0=Lq+(size_t)q*nc;
      for(int i=0;i<nc;i++)f[i]=(1-w)*Ha[i]+w*Hc[i]+l0[i];
      for(int j=0;j<m;j++){D r0=R[q*2*m+2*j]+nu[2*j]*U,r1=R[q*2*m+2*j+1]+nu[2*j+1]*U,b0=b[2*j],b1=b[2*j+1];cases++;
        D k=K[j],l=max(L[j],-om);vector<Con> C;D g=-1e9;
        for(int it=0;it<60;it++){D mn=1e18;const D*F=f.data(),*B=be,*W=vs.data();
          #pragma GCC ivdep
          for(int i=0;i<nc;i++){D x=F[i]-k*B[i]-l*W[i];mn=x<mn?x:mn;}ev++;
          g=min(mn+k*b0-r0,mn+k*b1-r1);if(g>=need)break;
          int ix=0;for(int i=0;i<nc;i++)if(F[i]-k*B[i]-l*W[i]==mn){ix=i;break;}
          C.push_back({B[ix]-b0,W[ix],F[ix]-r0});C.push_back({B[ix]-b1,W[ix],F[ix]-r1});
          D t=solve3(C,om,k,l);if(t<need)break;}
        if(g<need){bad++;}else{K[j]=k;L[j]=l;}low=min(low,g);}}}
  out[0]=low;out[1]=cases;out[2]=ev;out[3]=laws;return bad;}
