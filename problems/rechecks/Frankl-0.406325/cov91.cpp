// (9.1) for all (r,j) in the triangle: adaptive boxes, outward-rounded intervals, mean-value forms.
// For each box the free parameters of the lower bounds for P (section 9) are chosen in double precision; every choice is a valid bound.
// Assumption: IEEE double arithmetic, libm exp and log within 4 ulp. usage: ./cov91 labelsT.txt part nparts [factor on J0,J1]
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <vector>
using namespace std; typedef double D;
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

const D BIG=1e150;
struct J{I v,x,y;};
inline J operator+(const J&a,const J&b){return {a.v+b.v,a.x+b.x,a.y+b.y};}
inline J operator-(const J&a,const J&b){return {a.v-b.v,a.x-b.x,a.y-b.y};}
inline J operator*(const J&a,const J&b){return {a.v*b.v,a.v*b.x+a.x*b.v,a.v*b.y+a.y*b.v};}
inline J operator*(const I&c,const J&a){return {c*a.v,c*a.x,c*a.y};}
inline J K_(const I&c){return {c,I(),I()};}
inline J sq(const J&a){D l=fabs(a.v.a),h=fabs(a.v.b);I s=(a.v.a<=0&&a.v.b>=0)?wd(0,max(l,h)*max(l,h)):wd(min(l,h)*min(l,h),max(l,h)*max(l,h));I t=I(2.)*a.v;return {s,t*a.x,t*a.y};}
inline J chain(const I&v,const I&d,const J&a){return {v,z0(a.x)?I():d*a.x,z0(a.y)?I():d*a.y};}
inline D lgu(D x){D l=log(x);return l+fabs(l)*1e-15+TN;}inline D lgd(D x){D l=log(x);return l-fabs(l)*1e-15-TN;}
// x^p for x>=0, p>0
J pw(J a,const I&p){D lo=max(0.,a.v.a),hi=max(0.,a.v.b);I v;v.a=lo>0?ex(p*lg(I(lo))).a:0;v.b=hi>0?ex(p*lg(I(hi))).b:0;v.a=max(0.,v.a);
  I d(0,BIG);I q=p-ONE;if(lo>0)d=p*ex(q*lg(I(lo,hi)));else if(q.a>0)d=I(0,hi>0?(p*ex(q*lg(I(hi)))).b:0);return chain(v,d,a);}
I xlI(I x){D lo=max(0.,x.a),hi=max(0.,x.b);if(hi==0)return I();if(lo>0){I m=I(lo,hi);if(hi<=.36)return I((I(hi)*lg(I(hi))).a,(I(lo)*lg(I(lo))).b);if(lo>=.37)return I((I(lo)*lg(I(lo))).a,(I(hi)*lg(I(hi))).b);return m*lg(m);}
  if(hi<=.36)return I((I(hi)*lg(I(hi))).a,0);return I(-.36787944118,max(0.,(I(hi)*lg(I(hi))).b));}
J Ff(const I&z,const I&lz,J a){D lo=max(0.,a.v.a),hi=max(0.,a.v.b);auto f=[&](const I&x){I q=z*x;return -(xlI(q)+xlI(ONE-q))/z+x*lz;};
  I v;I d(-1,BIG);if(lo>0){I q=z*I(lo,hi);d=lg((ONE-q)/q)+lz;}else if(hi>0){I q=z*I(hi);d.a=(lg((ONE-q)/q)+lz).a;}
  if(d.a>=0){v=I(lo>0?f(I(lo)).a:0,hi>0?f(I(hi)).b:0);}else v=f(I(lo,hi));return chain(v,d,a);}
const I w_=dec(.172),r2_=dec(.1444),e0_=dec(.0242),P5=I(500.)/I(293.),c86=dec(.861),TWO(2.),HALF(.5);
struct S{I J0,J1,ell,z,lz,a,d,k,w0,lm;D dJ0,dJ1,dell,dz,da,dd,dk,dw,dlm;} X;
extern bool gV2;
struct Par{int fam,L;D s,xi,x,a1,t;bool sw;};
struct T3{J r,j,y;};
T3 mk(int mode,const I&p,const I&q){J u{p,ONE,I()},v{q,I(),ONE},w{ONE-p-q,I(-1.),I(-1.)};w.v.a=max(0.,w.v.a);return mode==0?T3{u,v,w}:mode==1?T3{u,w,v}:T3{w,u,v};}
J Ub(const J&x,const J&y,D a1){I a(a1),b=w_*w_/a;b.a=b.b;return pw(x,ONE/(ONE+a))*pw(y,ONE/(ONE+b));}
// lower bound of the gap J - (F - ell r - P)
J gapI(const T3&t,const Par&q){const J&r=t.r,&j=t.j,&y=t.y;J mj=r+y; // 1-j
  J g=X.J0*mj+X.J1*j+X.ell*r-Ff(X.z,X.lz,(ONE-X.a)*r+X.a*mj);
  if(!z0(X.w0))g=g+X.w0*sq(r-X.lm*mj);
  if(q.fam==0){ // second bound on P
    J u=q.L==0?y:(q.L==1?r:Ub(r,y,q.a1));g=g+X.k*r-(X.k-HALF*X.d)*pw(r,P5)-X.k*u;return g;}
  J rj=r*j;g=g+(HALF*X.d)*sq(r)+X.k*rj;
  J Ls=K_(I());if(q.L==1){I a(q.a1),b=w_*w_/a;b.a=b.b;Ls=pw(r,ONE/(ONE-a))*pw(j,ONE/(ONE-b));}
  else if(q.L==2)Ls=r-Ub(r,mj,q.a1);else if(q.L==3){J m1=j+y;Ls=j-Ub(j,m1,q.a1);}
  else if(q.L==5)Ls=r-mj; else if(q.L==4){I tt(q.t);J o=K_(ONE)-tt*j;if(!(o.v.a>0))return K_(I(-BIG,BIG));I lt=-lg(ONE-tt);J lo=chain(lg(o.v),ONE/o.v,o);
    // r[-ln(1-tj)+eta0 ln r]/lt
    I rl=xlI(r.v),dl=r.v.a>0?lg(r.v)+ONE:I(-BIG,BIG);Ls=(ONE/lt)*(e0_*chain(rl,dl,r)-r*lo);}
  J u=q.sw?mj:j;
  I s(q.s);g=g-s*(rj-Ls);
  if(q.fam==1){I x(q.x);if(q.x>0){I c=x*x/(TWO*X.d);J V2=r2_*(j*mj),V3=c86*(pw(u,P5)-sq(u));g=g-c*(gV2?V2:V3);}return g;}
  // joint bound
  I x(q.x),D0=HALF*X.d+X.w0/r2_,A0=X.w0*X.lm*X.lm/r2_;
  I h0=I(q.xi)*(I(q.xi)/(I(4.)*X.w0)-X.lm);D h0p=max(0.,h0.b);
  I h1=r2_*(x*x/(I(4.)*D0)-A0);D hh=max(0.,(h1-I(h0p)).b);
  g=g-I(q.xi)*rj-I(h0p)*(j*mj);if(hh>0){J V2=r2_*(j*mj),V3=c86*(pw(u,P5)-sq(u));g=g-(I(hh)/r2_)*(gV2?V2:V3);}
  return g;}
D Sq(D x){return x>0?sqrt(max(0.,-log(x))):40;}
D dF(D z,D x){D q=z*x;return (-(q>0?q*log(q):0)-(1-q)*log1p(-q))/z+x*log(z);}
D aU(D x,D y,int&f){D A=Sq(x),B=Sq(y),w=.172;f=2;if(!(B>w*A)){f=1;return 0;}if(!(A>w*B)){f=0;return 0;}return (B*w-A*w*w)/(A-B*w);}
D vU(D x,D y,D a){return pow(x,1/(1+a))*pow(y,1/(1+.172*.172/a));}
struct Cand{D val;Par p;};
// choose parameters at the point (r,j,y)
Cand choose(D r,D j,D y){D mj=r+y,w=.172,r2=.1444;Cand best{-1e300,{}};auto off=[&](D v,Par p){if(v>best.val)best={v,p};};
  D base=X.dJ0*mj+X.dJ1*j+X.dell*r-dF(X.dz,(1-X.da)*r+X.da*mj)+X.dw*(r-X.dlm*mj)*(r-X.dlm*mj);
  int f;D a=aU(r,y,f);D u=f==2?vU(r,y,a):f==0?y:r;off(base+X.dk*r-(X.dk-X.dd/2)*pow(r,500./293)-X.dk*u,Par{0,f,0,0,0,a,0,false});
  // L* candidates
  D L=0,A=Sq(r),B=Sq(j);Par lp{};auto lo=[&](D v,int l,D a1,D t){if(v>L){L=v;lp.L=l;lp.a1=a1;lp.t=t;}};
  if(r>0&&j>0&&A>1e-9&&B>1e-9){D a1=(B*w+A*w*w)/(A+B*w),b1=w*w/a1;if(a1<1&&b1<1)lo(pow(r,1/(1-a1))*pow(j,1/(1-b1)),1,a1,0);}
  {int f2;D a2=aU(r,mj,f2);if(f2==2)lo(r-vU(r,mj,a2),2,a2,0);else if(f2==0)lo(r-mj,5,0,0);D a3=aU(j,1-r,f2);if(f2==2)lo(j-vU(j,1-r,a3),3,a3,0);}
  if(r>0&&j>0&&j<1){D Bq=-.0242*log(r),q0=0,q1=j;auto kl=[&](D q){return (q>0?q*log(q/j):0)+(1-q)*log((1-q)/(1-j));};if(kl(1e-12)>Bq){for(int i=0;i<45;i++){D q=(q0+q1)/2;(kl(q)>Bq?q0:q1)=q;}
    D q=q0;if(q>1e-11&&q<j){D t=1-q*(1-j)/(j*(1-q));if(t>1e-9&&t<1-1e-12)lo(r*(-log(1-t*j)-Bq)/(-log(1-t)),4,0,t);}}}
  D rj=r*j,H=rj-L,V2=r2*j*mj,uu=min(j,mj),V3=.861*(pow(uu,500./293)-uu*uu);bool two=V2<V3;D V=max(0.,min(V2,V3));bool sw=mj<j;
  D g0=base+X.dd*r*r/2+X.dk*rj,k=X.dk,d=X.dd;
  for(D x:{V>0?min(k,max(0.,d*H/V)):k,0.,k}){Par p=lp;p.fam=1;p.s=(k-x)*(1+1e-15)+1e-300;p.x=x;p.xi=two;p.sw=sw;if(x==k)p.s=0;off(g0-(k-x)*H-x*x*V/(2*d),p);}
  if(X.dw>0){D d1=d/2+X.dw/r2,k1=k+2*X.dw*X.dlm/r2,A0=X.dw*X.dlm*X.dlm/r2;
    for(D x:{min(k1,2*sqrt(d1*A0)),V>0?min(k1,max(0.,2*d1*H/V)):k1,k1}){if(x<k1-k)x=k1-k;D s=max(0.,k1-x);Par p=lp;p.fam=2;p.s=s;p.x=x;p.xi=0;p.sw=sw;off(g0-s*H-max(0.,x*x/(4*d1)-A0)*V,p);}
    for(int i=0;i<=60;i++){D xi=i?pow(10.,-3+3.*(i-1)/59)*12*X.dw*X.dlm:0;D x=k1-xi/r2,h0=max(0.,xi*xi/(4*X.dw)-X.dlm*xi),h1=r2*(x*x/(4*d1)-A0);
      Par p{};p.fam=2;p.s=0;p.x=x;p.xi=xi;p.sw=sw;p.a1=0;off(g0-xi*rj-h0*j*mj-max(0.,h1-h0)*V/r2,p);}}
  best.p.sw=sw;return best;}
bool useV2(D j,D mj){D u=min(j,mj);return .1444*j*mj<.861*(pow(u,500./293)-u*u);}
long long nb;D mnv;int md;
// joint family: x must be an upper enclosure of K0 = k - s + 2 w0 lm/sigma - xi/sigma
bool box(int mode,D a,D b,D c,D e,int dep){
  if(a+c>=1)return true;nb++;md=max(md,dep);D p=(a+b)/2,q=(c+e)/2;
  D r=mode==0?p:mode==1?p:1-p-q,j=mode==0?q:mode==1?1-p-q:p,y=mode==0?1-p-q:q;r=max(r,0.);j=max(j,0.);y=max(y,0.);
  Cand C=choose(r,j,y);bool ok=false;D g1=0,g2=0;
  if(C.val>0){Par P=C.p;
    if(P.fam==2){I K0=X.k-I(P.s)+TWO*X.w0*X.lm/r2_-I(P.xi)/r2_;D up=max(fabs(K0.a),fabs(K0.b));P.x=up; if(P.s>X.k.a)P.s=X.k.a; K0=X.k-I(P.s)+TWO*X.w0*X.lm/r2_-I(P.xi)/r2_;P.x=max(fabs(K0.a),fabs(K0.b));
}
    if(P.fam==1){ // b' = x, need s >= k - x
      if(P.x>X.k.a)P.x=X.k.a;P.s=max(0.,(X.k-I(P.x)).b);}
    gV2=useV2(j,r+y);
    J G=gapI(mk(mode,I(a,b),I(c,e)),P);D low=G.v.a;I dx=I(a-p,b-p)*I(1-1e-15,1+1e-15),dy=I(c-q,e-q)*I(1-1e-15,1+1e-15);
    bool fx=fabs(G.x.a)<1e100&&fabs(G.x.b)<1e100,fy=fabs(G.y.a)<1e100&&fabs(G.y.b)<1e100;
    g1=fx?max(fabs(G.x.a),fabs(G.x.b))*(b-a):BIG;g2=fy?max(fabs(G.y.a),fabs(G.y.b))*(e-c):BIG;
    if(!(low>0)&&fx&&fy)low=max(low,(gapI(mk(mode,I(p),I(q)),P).v+dx*G.x+dy*G.y).a);
    if(!(low>0)&&fx)low=max(low,(gapI(mk(mode,I(p),I(c,e)),P).v+dx*G.x).a);
    if(!(low>0)&&fy)low=max(low,(gapI(mk(mode,I(a,b),I(q)),P).v+dy*G.y).a);
    if(low>0){mnv=min(mnv,low);return true;}
    {I u=gapI(mk(mode,I(a,b),I(q)),P).v,v=gapI(mk(mode,I(p),I(c,e)),P).v;g1=u.b-u.a;g2=v.b-v.a;if(fx)g1=min(g1,max(fabs(G.x.a),fabs(G.x.b))*(b-a));if(fy)g2=min(g2,max(fabs(G.y.a),fabs(G.y.b))*(e-c));
     if(fx&&fy){g1=(G.x.b-G.x.a)*(b-a);g2=(G.y.b-G.y.a)*(e-c);}}
  }else{g1=b-a;g2=e-c;}
  if(dep>90||nb>40000000){printf("FAIL mode %d x[%.12g,%.12g] y[%.12g,%.12g] r=%.6g j=%.6g val=%.3e fam %d L %d\n",mode,a,b,c,e,r,j,C.val,C.p.fam,C.p.L);return false;}
  if(g1>=g2)return box(mode,a,p,c,e,dep+1)&&box(mode,p,b,c,e,dep+1);
  return box(mode,a,b,c,q,dep+1)&&box(mode,a,b,q,e,dep+1);}
bool gV2;
int main(int n_,char**av){ifstream f(av[1]);int part=atoi(av[2]),of=atoi(av[3]);D cut=n_>4?atof(av[4]):1;vector<long long>a;long long x;while(f>>x)a.push_back(x);
  const int cuts[]={500,750,1000,1500,2000,2500,3000,3250,3500,3750,4000,4250,4500,5000,5500,6000,7000,8000,9000,10000,11000,12000,13500,15000,16500,18000,20000,22500,25000,27500,30000,35000,40000,45000,50000,55000,60000,65000,70000,75000,81000,87000};
  const I G(1e10);auto iv=[&](long long v){return I((D)v)/G;};size_t i=0;int id=0,bad=0;const I al=dec(.18),ga=dec(.267);
  while(i<a.size()){long long n=a[i],m=a[i+1];i+=2;auto h=&a[i];i+=11;if(n<0){auto z=&a[i];i+=11;long long cnt=a[i];i+=1+3*cnt;
      int bd=-1;for(int q=0;q<41;q++)if(cuts[q]*10000LL<=h[0]&&h[1]<=cuts[q+1]*10000LL)bd=q;if(bd<0){printf("band?\n");return 1;}
      for(int md_=0;md_<2;md_++){bool sg=bd>=6&&bd<=33;if(md_==1&&!(bd>=6&&bd<=25))continue;if(id++%of!=part)continue;
        I tau=iv(h[4]);X.J0=iv(z[3]);X.J1=iv(z[4]);X.ell=iv(z[2]);X.z=iv(z[0]);X.lz=lg(X.z);X.a=iv(z[7]);
        long long num=cuts[bd]+cuts[bd+1],den=406325+num;long long lam=(2*num*100000000LL+den)/(2*den);
        bool be=sg&&md_==0;X.lm=be?I((D)lam)/I(1e8):I();X.w0=be?(ONE-al)*dec(.18)/(ga*tau):I();X.d=al*dec(1.935)/(TWO*ga*tau);X.k=al*dec(1.372)/(TWO*ga*tau);
        if(md_==1){I s=dec(.593675),inc=TWO*dec(.015)*iv(cuts[bd]*10000LL)/((ONE-s*s)*tau);X.J0=X.J0+inc;X.J1=X.J1+inc;}
        if(cut!=1){X.J0=I(cut)*X.J0;X.J1=I(cut)*X.J1;}
        auto c=[](const I&v){return (v.a+v.b)/2;};X.dJ0=c(X.J0);X.dJ1=c(X.J1);X.dell=c(X.ell);X.dz=c(X.z);X.da=c(X.a);X.dd=c(X.d);X.dk=c(X.k);X.dw=c(X.w0);X.dlm=c(X.lm);
        if(!((X.d-TWO*X.k).b<=0)){printf("d>2k\n");return 1;}
        nb=0;mnv=1e9;md=0;bool ok=true;for(int mode=0;mode<3&&ok;mode++)ok=box(mode,0,.5,0,.5,0);
        if(!ok)bad++;printf("%s strip b=[%.5f,%.5f] band %d tau %.4f mode %s a %.5f boxes %lld depth %d\n",ok?"ok":"BAD",h[0]/1e10,h[1]/1e10,bd,c(tau),md_?"Q":be?"T signed":"T",X.da,nb,md);fflush(stdout);}}
    n=llabs(n);i+=n+m+5*n*m;}
  printf("END part %d combos %d bad %d\n",part,id,bad);}
