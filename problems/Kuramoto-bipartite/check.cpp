// Independent check of branch-and-bound leaves.  Input (binary doubles): per leaf lo[5],hi[5],v[17]; v[15],v[16] = c in |Sigma|^2/2 >= Re(Sigma conj c)-|c|^2/2.
// Shows Phi-lower-bound > 0 at all box vertices: second-order Taylor bound on torus cells, rounding slack 1e-10.
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;
static const double EPS=1e-10;
struct Fn{ // kappa*pair + const: function and gradient at (X,Y) for one vertex
  double A,B1,B2;const double*v;bool pair;
  void eval(double X,double Y,double&f,double&fx,double&fy)const{
    double cx=cos(X),sx=sin(X),cy=cos(Y),sy=sin(Y),c2x=cos(2*X),s2x=sin(2*X),c2y=cos(2*Y),s2y=sin(2*Y);
    double l=v[0]*cx+v[1]*sx+v[2]*cy+v[3]*sy+v[4]*(c2x-c2y)/2+v[5]*(s2x-s2y)/2-v[15]*(c2x+c2y)/2-v[16]*(s2x+s2y)/2;
    double lx=-v[0]*sx+v[1]*cx-v[4]*s2x+v[5]*c2x+v[15]*s2x-v[16]*c2x, ly=-v[2]*sy+v[3]*cy+v[4]*s2y-v[5]*c2y+v[15]*s2y-v[16]*c2y;
    double F=v[6]+v[7]*cx+v[8]*sx+v[9]*c2x+v[10]*s2x, Fp=-v[7]*sx+v[8]*cx-2*v[9]*s2x+2*v[10]*c2x;
    double G=v[11]*cy+v[12]*sy+v[13]*c2y+v[14]*s2y, Gp=-v[11]*sy+v[12]*cy-2*v[13]*s2y+2*v[14]*c2y;
    // 4 Im(e^{iX} conj B) , 4 Im(A e^{-iY})
    double tx=4*(sx*B1-cx*B2),txp=4*(cx*B1+sx*B2),ty=-4*A*sy,typ=-4*A*cy;
    if(pair){double D=X-Y,c=cos(D),s=sin(D);
      f=(1-c)*(2+c)/4-l-s*(F+G)+tx*F+ty*G; double kp=s*(1+2*c)/4;
      fx=kp-lx-c*(F+G)-s*Fp+txp*F+tx*Fp; fy=-kp-ly+c*(F+G)-s*Gp+typ*G+ty*Gp;
    }else{f=.5-l+tx*F+ty*G;fx=-lx+txp*F+tx*Fp;fy=-ly+typ*G+ty*Gp;}
  }};
static bool cell(const Fn&f,double need,double H,double X,double Y,double h,int dep,long&n){
  double a,b,c;n++;f.eval(X,Y,a,b,c);
  if(a-need-h*(fabs(b)+fabs(c))-H*h*h-EPS>0)return true;
  if(dep==0||a-need<=EPS)return false;
  double k=h/2;
  return cell(f,need,H,X-k,Y-k,k,dep-1,n)&&cell(f,need,H,X-k,Y+k,k,dep-1,n)&&cell(f,need,H,X+k,Y-k,k,dep-1,n)&&cell(f,need,H,X+k,Y+k,k,dep-1,n);
}
extern "C" int checkleaf(double*r){const int N=24;const double PI=3.14159265358979323846;long n=0;
    double*lo=r,*hi=r+5,*v=r+10;bool ok=true;
    double bb=hypot(max(fabs(lo[1]),fabs(hi[1])),max(fabs(lo[2]),fabs(hi[2]))),ab=hi[0];
    double f0=fabs(v[6]),f1=hypot(v[7],v[8]),f2=hypot(v[9],v[10]),g1=hypot(v[11],v[12]),g2=hypot(v[13],v[14]);
    double L=hypot(v[0],v[1])+hypot(v[2],v[3])+4*hypot(v[4],v[5])+2*hypot(v[15],v[16])+4*bb*(f0+2*f1+5*f2)+4*ab*(2*g1+5*g2);
    double Hp=L+2*f0+3*(f1+g1)+6*(f2+g2)+1.5;
    double Rm=-(v[15]*v[15]+v[16]*v[16])/2;for(int i=0;i<2;i++)Rm+=min(v[4+i]*lo[3+i]-lo[3+i]*lo[3+i]/2,v[4+i]*hi[3+i]-hi[3+i]*hi[3+i]/2);
    for(int k=0;k<8&&ok;k++){double A=k&1?hi[0]:lo[0],B1=k&2?hi[1]:lo[1],B2=k&4?hi[2]:lo[2];
      double need=-(v[0]*A+v[2]*B1+v[3]*B2+A*B1+Rm);
      for(int t=0;t<2&&ok;t++){Fn f{A,B1,B2,v,t==0};double H=t?L:Hp,h=PI/N*(1+1e-12);
        // Taylor remainder: |second directional derivative| <= H per unit length^2, displacement^2 <= 2h^2  => remainder <= H h^2
        for(int i=0;i<N&&ok;i++)for(int j=0;j<N&&ok;j++)ok=cell(f,need,H*(1+1e-9),(2*i+1)*PI/N,(2*j+1)*PI/N,h,12,n);}}
    return ok;}
#ifndef LIB
int main(int ac,char**av){ // usage: check boxes_*.bin
  int rc=0;for(int i=1;i<ac;i++){FILE*fp=fopen(av[i],"rb");double r[27];long n=0,bad=0;while(fread(r,8,27,fp)==27){n++;if(!checkleaf(r))bad++;}
    printf("%s boxes %ld failed %ld\n",av[i],n,bad);rc|=bad!=0;fclose(fp);}
  return rc;}
#endif
