// Interval branch and bound for proof.md, section 5d.   usage: psi_min mode end M q0 q1
// mode 0: |tau| <= 24 q^2, |chi| <= 55 q, in the variables q, m, eta = chi/q, xi = tau/q^2;   mode 1: |tau| >= 0.1, in q, m, chi, sg.
// end = 1 - delta, one of the two ends 0 and 1 of the affine range.  Prints PROVED if Psi' >= M q^4 on the whole region.
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <algorithm>
#include <vector>
using namespace std;
const double U=1e-15;
struct I{double a,b;I(double x=0):a(x),b(x){}I(double x,double y):a(x),b(y){}};
inline I wd(double a,double b){return I(a-fabs(a)*U-1e-300,b+fabs(b)*U+1e-300);}
inline I operator+(I x,I y){return wd(x.a+y.a,x.b+y.b);} inline I operator-(I x,I y){return wd(x.a-y.b,x.b-y.a);} inline I operator-(I x){return I(-x.b,-x.a);}
inline I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return wd(min(min(p,q),min(r,s)),max(max(p,q),max(r,s)));}
inline I sq(I x){double p=x.a*x.a,q=x.b*x.b;return wd((x.a<=0&&x.b>=0)?0:min(p,q),max(p,q));}
inline I inv(I x){return wd(1/x.b,1/x.a);} // x>0
inline I Sqrt(I x){return wd(sqrt(max(0.,x.a)),sqrt(max(0.,x.b)));}
I Sin(I x){double w=x.b-x.a;if(w>=6.3)return I(-1,1);double sa=sin(x.a),sb=sin(x.b),lo=min(sa,sb),hi=max(sa,sb);const double P=M_PI;
  if(floor((x.b-P/2)/(2*P)+1e-14)>=ceil((x.a-P/2)/(2*P)-1e-14))hi=1; if(floor((x.b+P/2)/(2*P)+1e-14)>=ceil((x.a+P/2)/(2*P)-1e-14))lo=-1;
  return I(max(-1.,lo-4e-15),min(1.,hi+4e-15));}
I Cos(I x){return Sin(x+I(M_PI/2-1e-15,M_PI/2+1e-15));}
struct D{I v,d[4];D(double c=0):v(c){}D(I c):v(c){}};
inline D operator+(const D&x,const D&y){D r;r.v=x.v+y.v;for(int i=0;i<4;i++)r.d[i]=x.d[i]+y.d[i];return r;}
inline D operator-(const D&x,const D&y){D r;r.v=x.v-y.v;for(int i=0;i<4;i++)r.d[i]=x.d[i]-y.d[i];return r;}
inline D operator*(const D&x,const D&y){D r;r.v=x.v*y.v;for(int i=0;i<4;i++)r.d[i]=x.d[i]*y.v+x.v*y.d[i];return r;}
inline D ch(const D&x,I v,I g){D r;r.v=v;for(int i=0;i<4;i++)r.d[i]=g*x.d[i];return r;}
inline D sq(const D&x){return ch(x,sq(x.v),I(2)*x.v);} inline D Sin(const D&x){return ch(x,Sin(x.v),Cos(x.v));} inline D Cos(const D&x){return ch(x,Cos(x.v),-Sin(x.v));}
inline D Inv(const D&x){I i=inv(x.v);return ch(x,i,-(i*i));} inline D Sqrt(const D&x){I s=Sqrt(x.v);return ch(x,s,inv(I(2)*s));}
// (sin t/t)^2 for |t|<=~2: Taylor-free enclosure: value via 1-t^2/3+2t^4/45 -+; derivative g'(t^2) in [-1/3, -0.2]
D sinc2(const D&t2){ // argument is t^2 in [0,~3.8]
  auto f=[](double w)->I{double t=sqrt(max(w,0.));double v=t<1e-4?1-w/3:pow(sin(t)/t,2);return I(v-1e-12,v+1e-12);};
  I v(f(t2.v.b).a,f(max(0.,t2.v.a)).b);return ch(t2,v,I(-1./3-1e-12,-0.02)); }
int AL;double M;
D near_(const D*z){ // q,m,eta,xi
  const D&q=z[0],&m=z[1],&et=z[2],&xi=z[3];D sm=Sin(m),x=D(-2.)*sm+q*xi,s=sq(q*x),g=Sqrt(D(1.)-s),chi=q*et,phi=D(3.)*m-chi;
  D x2=sq(x),x3=x2*x,r=D(.9)*sq(xi)-sq(x2)+D(6.)*x2*Cos(D(2.)*m)-D(4.)*sm*x3;
  D cd=Cos(m-phi);
  if(AL)r=r+D(8.)*Sin(m-chi)*x3*g-D(6.)*x2*g*cd;else r=r+D(2.)*x2*g*cd;
  D c3=g*(D(1.)-D(4.)*s);
  r=r+D(4.)*x2*(D(4.)*g+Inv(D(1.)+g))+D(.8)*c3*D(.5)*sq(et)*sinc2(D(.25)*sq(chi));
  return r+g*(D(12.)*cd+D(6.)*Cos(m+phi));}
D far_(const D*z){ // q,m,chi,sg ; value Psi - M q^4  (c3 may be negative)
  const D&q=z[0],&m=z[1],&chi=z[2],&sg=z[3];D sm=Sin(m),s=sq(sg),t=sg+D(2.)*q*sm,g=Sqrt(D(1.)-s),phi=D(3.)*m-chi,q2=sq(q),s3=s*sg,cd=Cos(m-phi);
  double rho=max(fabs(t.v.a),fabs(t.v.b))<=.4?.9:(min(fabs(t.v.a),fabs(t.v.b))>.4&&t.v.a*t.v.b>0?1.23:.9);
  D c3=g*(D(1.)-D(4.)*s),k=c3;I kk(c3.v.a>0?.2:(c3.v.b<0?1:.2),c3.v.b<0?1:(c3.v.a>0?.2:1)); // factor on c3(1-cos chi)
  D r=D(rho)*sq(t)-sq(s)+D(6.)*q2*s*Cos(D(2.)*m)-D(4.)*q*sm*s3+D(4.)*q2*(D(1.)-c3)+D(4.)*q2*D(kk)*c3*(D(1.)-Cos(chi));
  if(AL)r=r+D(8.)*q*Sin(m-chi)*s3*g-D(6.)*q2*s*g*cd;else r=r+D(2.)*q2*s*g*cd;
  return r+sq(q2)*g*(D(12.)*cd+D(6.)*Cos(m+phi))-D(M)*sq(q2);}
long cnt=0;bool fail=false;
int main(int ac,char**av){int mode=atoi(av[1]);AL=atoi(av[2]);M=atof(av[3]);double q0=atof(av[4]),q1=atof(av[5]);
  struct Bx{double l[4],h[4];};vector<Bx>st;
  if(mode==0)st.push_back({{q0,0,-55,-24},{q1,2*M_PI+1e-12,55,24}});else st.push_back({{q0,0,-M_PI-1e-12,-1},{q1,2*M_PI+1e-12,M_PI+1e-12,1}});
  double worst=1e9;
  while(!st.empty()){Bx b=st.back();st.pop_back();cnt++;
    if(mode==0){ double cl=min(fabs(b.l[2]),fabs(b.h[2]));if(b.l[2]*b.h[2]>0&&cl*b.l[0]>M_PI)continue;}  // |chi|<=pi suffices
    else{ double sl=b.l[3],sh=b.h[3];I sm=Sin(I(b.l[1],b.h[1]));I t=I(sl,sh)+I(2)*I(b.l[0],b.h[0])*sm;if(t.a>-.1&&t.b<.1)continue; if(max(fabs(sl),fabs(sh))>1)continue;}
    D z[4],zc[4];double r[4];for(int i=0;i<4;i++){z[i].v=I(b.l[i],b.h[i]);z[i].d[i]=I(1);double c=(b.l[i]+b.h[i])/2;zc[i].v=I(c);r[i]=max(b.h[i]-c,c-b.l[i])*(1+1e-14);}
    double lo;double w[4];
    if(mode==0&&max(fabs(b.l[2]),fabs(b.h[2]))*b.h[0]>4.0){for(int i=0;i<4;i++)w[i]=r[i];w[2]*=1e6;w[0]*=1e6;lo=-1e9;}
    else{D f=mode?far_(z):near_(z),fc=mode?far_(zc):near_(zc);double a=f.v.a,c=fc.v.a;
      for(int i=0;i<4;i++){w[i]=max(fabs(f.d[i].a),fabs(f.d[i].b))*r[i];c-=w[i]*(1+1e-12);}
      if(mode&&!(f.d[3].a>-1e6&&f.d[3].b<1e6))c=-1e9; lo=isnan(c)?a:max(a,c);if(mode==0)lo-=M;}
    if(lo>0||(mode&&lo>=0&&b.h[0]==0))continue;
    int k=0;for(int i=1;i<4;i++)if(!(w[i]<=w[k]))k=i;
    if(mode){bool nf=false;for(int i=0;i<4;i++)if(!isfinite(w[i])||w[i]>1e5)nf=true;if(nf){double sc[4]={30,.3,.3,1};k=0;for(int i=1;i<4;i++)if(r[i]*sc[i]>r[k]*sc[k])k=i;}} if(r[k]<1e-7||cnt>600000000){printf("FAIL q%.5f m%.4f %.4f %.4f lo %g\n",b.l[0],b.l[1],b.l[2],b.l[3],lo);fail=true;break;}
    double c=(b.l[k]+b.h[k])/2;Bx p=b,q=b;p.h[k]=c;q.l[k]=c;st.push_back(p);st.push_back(q);}
  printf("mode %d end %d M %g q[%g,%g]: %s boxes %ld\n",mode,AL,M,q0,q1,fail?"FAIL":"PROVED",cnt);}
