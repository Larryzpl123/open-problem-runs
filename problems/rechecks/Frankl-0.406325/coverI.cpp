// Own cover for the label test of section 10. The search for prices is in double precision; every accepted cell is then
// re-verified in outward-rounded interval arithmetic (all inputs are the exact decimals of the data file).
// Assumption: IEEE double + - * / and libm exp, log correct to within 4 ulp. Build without -ffast-math.
// For every pair of (sub)triangles it finds prices satisfying the stated sufficient conditions for (10.1)
// and tests the label inequality at the nine vertex pairs. Slack is separately concave, so this covers the pair.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <vector>
#include <array>
using namespace std; typedef double D;
const D s=.593675,p=1-s,eta=.0565,EPS=1e-12,SL=1e-13;
D xl(D x){return x>0?x*log(x):0;} D h(D x){return -xl(x)-xl(1-x);}

// ---- interval arithmetic with outward widening
struct I{D a,b;I(){a=b=0;}I(D x){a=b=x;}I(D x,D y){a=x;b=y;}};
const D U1=2.3e-16,TN=1e-300;
inline I wd(D a,D b,D r=U1){return I(a-fabs(a)*r-TN,b+fabs(b)*r+TN);}
inline bool z0(const I&x){return x.a==0&&x.b==0;}
inline I operator+(const I&x,const I&y){if(z0(x))return y;if(z0(y))return x;return wd(x.a+y.a,x.b+y.b);}
inline I operator-(const I&x){return I(-x.b,-x.a);}
inline I operator-(const I&x,const I&y){return x+(-y);}
inline I operator*(const I&x,const I&y){if(z0(x)||z0(y))return I();D p1=x.a*y.a,p2=x.a*y.b,p3=x.b*y.a,p4=x.b*y.b;return wd(min(min(p1,p2),min(p3,p4)),max(max(p1,p2),max(p3,p4)));}
inline I operator/(const I&x,const I&y){if(!(y.a>0||y.b<0)){printf("DIV0\n");exit(1);}return x*wd(1/y.b,1/y.a);}
inline I lg(const I&x){if(!(x.a>0)){printf("LOG0\n");exit(1);}return wd(log(x.a),log(x.b),1e-15);}
inline I ex(const I&x){return wd(exp(x.a),exp(x.b),1e-15);}
inline I mx(const I&x,const I&y){return I(max(x.a,y.a),max(x.b,y.b));}
inline I mn(const I&x,const I&y){return I(min(x.a,y.a),min(x.b,y.b));}
inline I dec(D x){return wd(x,x);} // decimal literal
const I ONE(1.),Is=dec(.593675),Ip=dec(.406325),Ie=dec(.0565);
inline I hI(const I&t){if(z0(t))return I();return -(t*lg(t))-((ONE-t)*lg(ONE-t));}
inline I l1I(const I&x){return lg(ONE+ex(x));}
struct VI{I t,q,v,L,M,N,O,H;};
struct RI{I l,r,Al,Ar,tau,lo,hi,ex,z,K,C0,C1,a,L0,dst,chi,bud[2],lb[2],ub[2],pos[2];vector<array<I,3>> m;} Q;
long long nver,nrej;D minI;
struct V{D t,q,v,L,M,N,O,H;VI i;}; struct Tri{array<V,3> v;D c,t,q,size,ci;};
struct Tan{D y,d,e;};
struct Rec{D l,r,Al,Ar,tau,lo,hi,ex,z=1,K=0,C0=0,C1=0,a=0,L0=0,dst=0;vector<Tan> m;vector<Tri> g;D bud[2],lb[2],ub[2],pos[2],chi;};
Rec R; long long total,nstd,njoint,nsplit; int maxd; D minsl;
V mid(const V&a,const V&b){V c{(a.t+b.t)/2,(a.q+b.q)/2,(a.v+b.v)/2,(a.L+b.L)/2,(a.M+b.M)/2,(a.N+b.N)/2,(a.O+b.O)/2,0};c.H=h(c.t);const I f(.5);const VI&x=a.i,&y=b.i;c.i={(x.t+y.t)*f,(x.q+y.q)*f,(x.v+y.v)*f,(x.L+y.L)*f,(x.M+y.M)*f,(x.N+y.N)*f,(x.O+y.O)*f,I()};c.i.H=hI(c.i.t);return c;}
void init(Tri&T){D k=0;T.t=T.q=0;for(auto&x:T.v){k=max(k,p*x.t/(1-s*x.q));T.t+=x.t/3;T.q+=x.q/3;}
  T.c=(R.tau>0&&k>0)?max(0.,R.tau*(-log(k)+R.ex)-log(R.chi)-EPS):0;
  I m;for(auto&x:T.v)if(!z0(x.i.t))m=mx(m,Ip*x.i.t/(ONE-Is*x.i.q));T.ci=(R.tau>0&&m.b>0)?max(0.,(Q.tau*(Q.ex-lg(I(m.b)))-lg(Q.chi)).a):0;
  T.size=0;for(auto&x:T.v)T.size=max(T.size,fabs(sqrt(x.t)-sqrt(T.t))+.17*fabs(x.q-T.q));}
D l1(D x){return log1p(exp(x));}
// smallest Z allowed by the test T(Z,B1,B2) with loss rates c,d (section 10, "Local deductions" and (10.1))
D Zmin(D A,D B,D c,D d){
  if(R.tau==0)return log1p(exp(-A)+exp(-B))+EPS;
  D X=R.chi,ta=R.tau,l0=log(exp(-A)+exp(-B)),z=log1p(exp(-A-c)+exp(-B-d));
  auto fam=[&](D d0,D e0,D corr){
    D w=X*l1((l0+ta*d0)/X)-corr;
    D u=X*log(pow(1+exp(-A-c),1/X)+exp((-B+ta*d0)/X)),v=X*log(pow(1+exp(-B-d),1/X)+exp((-A+ta*d0)/X));
    return ta*e0+max(w,max(u,v));};
  if(R.a==0){D u=ta*(1-R.z)/2,t=1/(1+exp(-l0/X)),y=max(0.,.238-t);return max(z,fam(0,0,min(2*X*u*t*t/(2*X+u),2*X*ta*y*y)))+EPS;}
  D best=1e9;D y=exp(l0/X);y/=1+y; // choose the tangent with the smallest value among a few near y
  int n=R.m.size(),i=lower_bound(R.m.begin(),R.m.end(),y,[](const Tan&a,D b){return a.y<b;})-R.m.begin();
  for(int j=max(0,i-1);j<=min(n-1,i+1);j++)best=min(best,fam(R.m[j].d,R.m[j].e,0));
  // second pass around the tilted optimum
  int j0=min(max(i,0),n-1);D y2=exp((l0+ta*R.m[j0].d)/X);y2/=1+y2;i=lower_bound(R.m.begin(),R.m.end(),y2,[](const Tan&a,D b){return a.y<b;})-R.m.begin();
  for(int j=max(0,i-1);j<=min(n-1,i+1);j++)best=min(best,fam(R.m[j].d,R.m[j].e,0));
  return max(z,max(best,fam(R.L0,0,0)))+EPS;}
struct C{D z,a,b,u,v,k,R;};
D side(const V&a,const V&b,int j){return (a.L-R.tau*R.K+.023845)*(b.t-R.pos[j])+a.M*(s-b.q)+a.N*(R.lb[j]-b.v)+a.O*(b.v-R.ub[j]);}
bool okD(D U0,D V0,D Z,D A,D B,D be,D c,D d){D Q=3*Z+A+B+be-U0-V0,ta=R.tau;
  D q[3]={Q+c+d,Q+min(c,d)-ta*R.dst,Q-ta*(1.91+2*R.dst)};D W=log(exp(-U0)+exp(-V0));
  for(int j=0;j<3;j++){D e=1-j*ta;if(exp(W/e)+exp(-q[j]/e)>1-EPS)return false;}return true;}

// upper bound for the smallest Z allowed (same families as Zmin); j = tangent index, j<0: all candidates near the optimum
D ZI(const I&A,const I&B,D c,D d){
  I EA=ex(-A),EB=ex(-B),S=EA+EB;if(R.tau==0)return lg(ONE+S).b;
  I X=Q.chi,ta=Q.tau,l0=lg(S),z=lg(ONE+ex(-A-I(c))+ex(-B-I(d))),two(2.);
  I PA=ex(lg(ONE+ex(-A-I(c)))/X),PB=ex(lg(ONE+ex(-B-I(d)))/X);
  auto fam=[&](I d0,I e0,I corr){I w=X*l1I((l0+ta*d0)/X)-corr,u=X*lg(PA+ex((ta*d0-B)/X)),v=X*lg(PB+ex((ta*d0-A)/X));return (ta*e0+mx(w,mx(u,v))).b;};
  if(R.a==0){I u=ta*(ONE-Q.z)/two,t=ONE/(ONE+ex(-l0/X)),y=mx(I(),dec(.238)-t);
    I c1=two*X*u*t*t/(two*X+u),c2=two*X*ta*y*y,co=mn(c1,c2);if(co.a<0)co.a=0;return max(z.b,fam(I(),I(),I(co.a,co.b)));}
  int n=R.m.size();auto loc=[&](D y){return int(lower_bound(R.m.begin(),R.m.end(),y,[](const Tan&a,D b){return a.y<b;})-R.m.begin());};
  D y=exp(l0.a/R.chi);y/=1+y;int i=loc(y),j0=min(i,n-1);D y2=exp((l0.a+R.tau*R.m[j0].d)/R.chi);y2/=1+y2;int i2=loc(y2);
  D best=fam(Q.L0,I(),I());for(int c0:{i,i2})for(int j=max(0,c0-1);j<=min(n-1,c0+1);j++)best=min(best,fam(Q.m[j][1],Q.m[j][2],I()));
  return max(z.b,best);}
I sideI(const VI&a,const VI&b,int j){return (a.L-Q.tau*Q.K+dec(.023845))*(b.t-Q.pos[j])+a.M*(Is-b.q)+a.N*(Q.lb[j]-b.v)+a.O*(b.v-Q.ub[j]);}
bool okI(D U0,D V0,D Z,D A,D B,D be,D c,D d){I q0=I(3.)*I(Z)+I(A)+I(B)+I(be)-I(U0)-I(V0),ta=Q.tau;
  I q[3]={q0+I(c)+I(d),q0+I(min(c,d))-ta*Q.dst,q0-ta*(dec(1.91)+I(2.)*Q.dst)},W=lg(ex(-I(U0))+ex(-I(V0)));
  for(int j=0;j<3;j++){I e=ONE-I(j)*ta;if(!((ex(W/e)+ex(-q[j]/e)).b<=1))return false;}return true;}
// full check of the prices (Z,A,B,U,V,be) on the pair of triangles; U0,V0,j,k as in the joint case
bool verify(const Tri&x,const Tri&y,bool joint,D Z,D A,D B,D U,D V_,D be,D U0,D V0,D j,D k){
  nver++;bool ok;
  if(!(Z>=0&&A>=-50&&B>=-50&&j>=0&&k>=0&&be>=0)){nrej++;return false;}
  D c=x.ci,d=y.ci;ok=Z>=ZI(I(A),I(B),c,d);
  if(ok){if(!joint)ok=(ex(I(Z)-I(U))+ex(I(Z)-I(V_))).b<=1;
    else{I b(be),J(j),K(k),a_(A),b_(B);ok=okI(U0,V0,Z,A,B,be,c,d)&&U>=U0&&V_>=V0&&(U>=Z||U>=ZI(a_+b+J,b_-J,c,d))&&(V_>=Z||V_>=ZI(a_-K,b_+b+K,c,d));}}
  if(ok)for(auto&p1:x.v){for(auto&p2:y.v){const VI&a=p1.i,&b=p2.i;I Ax=a.t*(b.q-b.t),Bx=b.t*(a.q-a.t);
    I lhs=(ONE-a.q*b.q-Ax-Bx)*I(Z)+a.t*(ONE-b.q)*I(A)+b.t*(ONE-a.q)*I(B)+Ax*I(U)+Bx*I(V_)+a.t*b.t*I(be);
    I e=(Ip+Ie)*(a.H+b.H)-lhs;D g=min((Q.bud[0]+sideI(a,b,0)+sideI(b,a,0)+e).a,(Q.bud[1]+sideI(a,b,1)+sideI(b,a,1)+e).a);
    if(!(g>0)){ok=false;break;}minI=min(minI,g);}if(!ok)break;}
  if(!ok)nrej++;return ok;}
bool pairT(const Tri&x,const Tri&y,int dx,int dy){
  total++;maxd=max(maxd,max(dx,dy));C k[9];int n=0;
  for(auto&a:x.v)for(auto&b:y.v){D A=a.t*(b.q-b.t),B=b.t*(a.q-a.t),M=1-a.q*b.q;
    k[n++]={M-A-B,a.t*(1-b.q),b.t*(1-a.q),A,B,a.t*b.t,min(R.bud[0]+side(a,b,0)+side(b,a,0),R.bud[1]+side(a,b,1)+side(b,a,1))+(p+eta)*(a.H+b.H)};}
  auto test=[&](D Z,D A,D B,D U,D V_,D be){D m=1e9;for(auto&c:k){D g=c.R-(c.z*Z+c.a*A+c.b*B+c.u*U+c.v*V_+c.k*be);if(g<SL)return false;m=min(m,g);}minsl=min(minsl,m);return true;};
  D t=x.t,q=x.q,u=y.t,w=y.q,A0=t*(w-u),B0=u*(q-t),M=1-q*w,v=t*(1-w),z=u*(1-q),X=R.chi,k0=min(1-1e-9,max(1e-9,A0/max(1e-20,A0+B0)));
  const D mu[8]={0,1,1,.7,.4,.15,.03,.001};
  for(int md=0;md<8;md++){
    D den=max(1e-12,M-v-z-((md==1||md>2)?A0+B0:0)),a=md?v/den:p*t/(1-s*q-p*t),b=md?z/den:p*u/(1-s*w-p*u);
    if(md>2){if(a<b)a*=mu[md];else b*=mu[md];}
    a=min(4.,max(1e-12,a));b=min(4.,max(1e-12,b));
    D inc=0;if(R.a>0){D y0=(a+b)/(1+a+b);int i=lower_bound(R.m.begin(),R.m.end(),y0,[](const Tan&m,D q){return m.y<q;})-R.m.begin();if(i==(int)R.m.size())i--;
      D dd=R.tau*R.m[i].d,e=R.tau*R.m[i].e,tp=R.tau*R.L0;if(e>=0)inc=dd;else if(dd<=tp||dd+e<=tp)inc=tp;else{D ra=expm1(-e/X)/(exp(dd/X)-exp((tp-e)/X));inc=min(dd,max(tp,X*log((a+b)/ra)));}}
    D A=inc-X*log(a)-R.tau*log(a/(a+b)),B=inc-X*log(b)-R.tau*log(b/(a+b)),Z=Zmin(A,B,x.c,y.c);
    D U=Z-log(k0)+EPS,W=Z-log1p(-k0)+EPS;
    if(test(Z,A,B,U,W,0)&&verify(x,y,false,Z,A,B,U,W,0,0,0,0,0)){nstd++;return true;}
    for(D be:{0.,2.,2.75,1.5,3.5}){
      if(be>0&&(min(A0,B0)>.05*max(A0,B0)||t==0||u==0))break;
      D j=max(0.,(B-A-be)/2),kk=max(0.,(A-B-be)/2),Z1=min(Z,Zmin(A+be+j,B-j,x.c,y.c)),Z2=min(Z,Zmin(A-kk,B+be+kk,x.c,y.c));
      D H=3*Z+A+B+be,h0=H+x.c+y.c,h1=H+min(x.c,y.c)-R.tau*R.dst,h2=H-1.91*R.tau-2*R.tau*R.dst,a0=min(.49,exp(-.5*min(h0,min(h1/X,h2/(2*X-1)))));
      for(D sh:{0.,1.2,.7,2.}){D kq=min(1-1e-9,max(1e-9,k0+(1-2*k0)*a0*sh)),K=log(kq*(1-kq)),e=exp(-min(h0+K,min((h1+K)/X,(h2+K)/(2*X-1))));
        if(e>.147)continue;D b0=e;for(int i=0;i<7;i++)b0+=(e-b0*(1-b0)*(1-b0))/((1-b0)*(1-3*b0));b0+=2e-8;
        D U0=-log(kq*(1-b0)),V0=-log((1-kq)*(1-b0));if(!okD(U0,V0,Z,A,B,be,x.c,y.c))continue;
        if(test(Z,A,B,max(U0,Z1),max(V0,Z2),be)&&verify(x,y,true,Z,A,B,max(U0,Z1),max(V0,Z2),be,U0,V0,j,kk)){njoint++;return true;}}}
  }
  if(max(dx,dy)>=18){printf("FAIL t=%.10g q=%.10g t'=%.10g q'=%.10g\n",t,q,u,w);return false;}
  nsplit++;bool xf=x.size>=y.size;const Tri&T=xf?x:y;V e=mid(T.v[0],T.v[1]),f=mid(T.v[1],T.v[2]),g=mid(T.v[0],T.v[2]);
  Tri S[4];S[0].v={T.v[0],e,g};S[1].v={e,T.v[1],f};S[2].v={g,f,T.v[2]};S[3].v={e,f,g};
  for(auto&d:S){init(d);if(!(xf?pairT(d,y,dx+1,dy):pairT(x,d,dx,dy+1)))return false;}return true;}
int main(int c,char**av){ifstream f(av[1]);int part=atoi(av[2]),of=atoi(av[3]);D cut=c>4?atof(av[4]):1;int n,m,id=0,bad=0;const D G=1e10;auto rd=[&]{long long x;f>>x;if(!f||llabs(x)>(1LL<<53)){printf("BADINPUT\n");exit(1);}return (D)x/G;};const I IG(1e10);auto iv=[&](D x){return I((D)llround(x*G))/IG;};
  while(f>>n>>m){R=Rec();R.l=rd();R.r=rd();R.Al=rd()*cut;R.Ar=rd()*cut;R.tau=rd();R.lo=rd();R.hi=rd();rd();rd();rd();R.ex=rd();R.chi=1-R.tau;
    if(n<0){R.z=rd();R.K=rd();rd();rd();rd();R.C0=rd();R.C1=rd();R.a=rd();R.L0=rd();rd();R.dst=rd();int k;f>>k;R.m.resize(k);for(auto&x:R.m){x.y=rd();x.d=rd();x.e=rd();}n=-n;}
    vector<D> ts(n),ww(m);for(auto&x:ts)x=rd();for(auto&x:ww)x=rd();vector<V> z(n*m);
    bool good=ts[0]==0&&ts[n-1]==.5&&ww[0]==0&&ww[m-1]==1&&is_sorted(ts.begin(),ts.end())&&is_sorted(ww.begin(),ww.end());
    for(int i=0;i<n;i++)for(int j=0;j<m;j++){V&a=z[i*m+j];a.t=ts[i];{D qi=llround(ts[i]*G)+round((1-2*a.t)*ww[j]*G);a.q=qi/G;}a.H=h(a.t);a.v=rd();}
    for(auto&a:z)a.L=rd();for(auto&a:z)a.M=rd();for(auto&a:z)a.N=rd();for(auto&a:z)a.O=rd();
    for(auto&a:z)good=good&&a.L>=0&&a.M>=0&&a.N>=0&&a.O>=0&&(R.lo>=0||a.N==0)&&(R.hi>=0||a.O==0);
    if(!good){printf("record %d malformed\n",id);bad++;}
    if(id++%of!=part)continue;
    if(id-1<0)return 1;
    Q=RI();Q.l=iv(R.l);Q.r=iv(R.r);Q.Al=iv(R.Al);Q.Ar=iv(R.Ar);if(cut!=1){Q.Al=dec(R.Al);Q.Ar=dec(R.Ar);}Q.tau=iv(R.tau);Q.lo=iv(R.lo);Q.hi=iv(R.hi);Q.ex=iv(R.ex);Q.z=iv(R.z);Q.K=iv(R.K);Q.C0=iv(R.C0);Q.C1=iv(R.C1);Q.a=iv(R.a);Q.L0=iv(R.L0);Q.dst=iv(R.dst);Q.chi=ONE-Q.tau;
    for(auto&x:R.m)Q.m.push_back({iv(x.y),iv(x.d),iv(x.e)});
    for(auto&a:z){a.i={iv(a.t),iv(a.q),iv(a.v),iv(a.L),iv(a.M),iv(a.N),iv(a.O),I()};a.i.H=hI(a.i.t);}
    {I A2[2]={Q.Al,Q.Ar},C2[2]={Q.C0,Q.C1};Q.pos[0]=Q.l;Q.pos[1]=Q.r;for(int j=0;j<2;j++){I b=Q.pos[j];Q.lb[j]=R.lo<0?I():Q.lo*b;Q.ub[j]=R.hi<0?I():Q.hi*b;Q.bud[j]=I(2.)*(b*A2[j]-C2[j])-mx(I(),Q.Ar-Q.Al)*(Q.r-Q.l)/I(2.);}}
    R.pos[0]=R.l;R.pos[1]=R.r;D A[2]={R.Al,R.Ar},CC[2]={R.C0,R.C1};
    for(int j=0;j<2;j++){D b=R.pos[j];R.lb[j]=R.lo<0?0:R.lo*b;R.ub[j]=R.hi<0?0:R.hi*b;R.bud[j]=2*(b*A[j]-CC[j])-max(0.,R.Ar-R.Al)*(R.r-R.l)/2;}
    for(int i=1;i<n;i++)for(int j=1;j<m;j++){int a=(i-1)*m+j-1,b=a+1,cc=a+m,d=cc+1;Tri T;T.v={z[a],z[b],z[d]};init(T);R.g.push_back(T);T.v={z[a],z[cc],z[d]};init(T);R.g.push_back(T);}
    nver=nrej=0;minI=1e9;total=nstd=njoint=nsplit=0;maxd=0;minsl=1e9;bool ok=true;
    for(size_t i=0;i<R.g.size()&&ok;i++)for(size_t j=i;j<R.g.size()&&ok;j++)ok=pairT(R.g[i],R.g[j],0,0);
    if(!ok)bad++;printf("%s %d b=[%.5f,%.5f] tau=%.4f a=%.3f pairs %zu nodes %lld std %lld joint %lld depth %d minslack %.2e IV verified %lld rejected %lld minslack %.2e\n",ok?"ok":"BAD",id-1,R.l,R.r,R.tau,R.a,R.g.size()*(R.g.size()+1)/2,total,nstd,njoint,maxd,minsl,nver,nrej,minI);fflush(stdout);}
  printf("END part %d bad %d records %d\n",part,bad,id);}
