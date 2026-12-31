// A391791 two-basket coin game: exact optimal value and the value of every opening move.
// OEIS conjecture: for n > 9 the best first coin is floor((n+3)/2).
// W(S,d) = 2^{|S|} * (expected final max) with remaining coin set S and basket difference d >= 0.
// W(empty,d) = (placed+d)/2,  W(S,d) = max_c W(S-c, d+c) + max_c W(S-c, |d-c|),  a(n) = max_c W(all\{c}, c).
// Build: clang++ -O3 -mcpu=native -std=c++17 -fopenmp coin.cpp -o coin   (or without -fopenmp: single thread)
// Test:  ./coin test      Run: ./coin 26
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#ifdef __APPLE__
#include <sys/sysctl.h>
#else
#include <unistd.h>
#endif
typedef long long ll; typedef uint64_t u64; typedef uint32_t u32;
static ll Cb[64][64];
static inline ll rnk(u64 S){ ll r=0; int i=0; while(S){int p=__builtin_ctzll(S); S&=S-1; i++; r+=Cb[p][i];} return r; }
static inline ll sumS(u64 S){ ll s=0; while(S){ s+=__builtin_ctzll(S)+1; S&=S-1; } return s; }
struct Layer { std::vector<ll> off; std::vector<u32> w32; std::vector<u64> w64; bool wide=false;
  inline u64 get(ll i) const { return wide ? w64[i] : (u64)w32[i]; } };
static std::vector<u64> solve(int n, bool quiet) {
  for(int a=0;a<64;a++){ Cb[a][0]=1; for(int b=1;b<=a;b++) Cb[a][b]=Cb[a-1][b-1]+(b<=a-1?Cb[a-1][b]:0); for(int b=a+1;b<64;b++) Cb[a][b]=0; }
  ll T=(ll)n*(n+1)/2; Layer prev, cur;
  prev.off={0,T/2+1}; prev.wide=true; prev.w64.assign(T/2+1,0); for(ll d=T&1,i=0;d<=T;d+=2,i++) prev.w64[i]=(u64)((T+d)/2);
  for(int m=1;m<=n-1;m++){
    ll cnt=Cb[n][m]; std::vector<u64> subs; subs.reserve(cnt);
    u64 S=(1ULL<<m)-1; while(S < (1ULL<<n)){ subs.push_back(S); u64 c=S&-S, r=S+c; S=(((r^S)>>2)/c)|r; }
    cur.off.assign(cnt+1,0); for(ll i=0;i<cnt;i++) cur.off[i+1]=cur.off[i]+(T-sumS(subs[i]))/2+1;
    cur.wide = ((long double)T*(long double)(1ULL<<m) >= 4.0e9L);
    if(!quiet){ double gb=(double)cur.off[cnt]*(cur.wide?8:4)/1e9; fprintf(stderr,"\rlayer %d/%d  (%.2f GB)      ",m,n-1,gb); }
    if(cur.wide){ cur.w64.assign(cur.off[cnt],0); cur.w32.clear(); cur.w32.shrink_to_fit(); } else { cur.w32.assign(cur.off[cnt],0); cur.w64.clear(); cur.w64.shrink_to_fit(); }
    #pragma omp parallel for schedule(dynamic,256)
    for(ll i=0;i<cnt;i++){ u64 S=subs[i]; ll placed=T-sumS(S), pp=placed&1; int cs[64]; ll ro[64]; int k=0;
      for(u64 R=S;R;R&=R-1){ int p=__builtin_ctzll(R); cs[k]=p+1; ro[k]=prev.off[rnk(S&~(1ULL<<p))]; k++; }
      for(ll d=pp;d<=placed;d+=2){ u64 b1=0,b2=0;
        for(int j=0;j<k;j++){ ll c=cs[j], q=(placed+c)&1; u64 v1=prev.get(ro[j]+(d+c-q)/2); ll e=d>c?d-c:c-d; u64 v2=prev.get(ro[j]+(e-q)/2); if(v1>b1)b1=v1; if(v2>b2)b2=v2; }
        ll idx=cur.off[i]+(d-pp)/2; if(cur.wide) cur.w64[idx]=b1+b2; else cur.w32[idx]=(u32)(b1+b2); } }
    std::swap(prev,cur); }
  if(!quiet) fprintf(stderr,"\n");
  std::vector<u64> sc(n+1,0); u64 full=(1ULL<<n)-1;
  for(int c=1;c<=n;c++){ u64 S=full&~(1ULL<<(c-1)); ll pl=T-sumS(S); sc[c]=prev.get(prev.off[rnk(S)]+(c-(pl&1))/2); }
  return sc; }
static double physGB(){
#ifdef __APPLE__
  uint64_t m=0; size_t len=sizeof(m); if(sysctlbyname("hw.memsize",&m,&len,NULL,0)==0) return m/1e9; return 0;
#else
  return (double)sysconf(_SC_PHYS_PAGES)*sysconf(_SC_PAGE_SIZE)/1e9;
#endif
}
static double peakGB(int n){ ll T=(ll)n*(n+1)/2; std::vector<std::vector<double>> cnt(n+1,std::vector<double>(T+1,0)); cnt[0][0]=1;
  for(int v=1;v<=n;v++) for(int m=v;m>=1;m--) for(ll s=T;s>=v;s--) cnt[m][s]+=cnt[m-1][s-v];
  std::vector<double> e(n+1,0); for(int m=0;m<=n;m++) for(ll s=0;s<=T;s++) e[m]+=cnt[m][s]*((T-s)/2+1);
  double pk=0; for(int m=1;m<n;m++){ double b=((long double)T*(long double)(1ULL<<m)>=4.0e9L)?8:4; double bp=(m-1==0||(long double)T*(long double)(1ULL<<(m-1))>=4.0e9L)?8:4; pk=std::max(pk,(e[m]*b+e[m-1]*bp)/1e9 + Cb[n][m]*24/1e9); } return pk; }
int main(int argc,char**argv){
  for(int a=0;a<64;a++){ Cb[a][0]=1; for(int b=1;b<=a;b++) Cb[a][b]=Cb[a-1][b-1]+(b<=a-1?Cb[a-1][b]:0); for(int b=a+1;b<64;b++) Cb[a][b]=0; }
  if(argc==2 && !strcmp(argv[1],"test")){ // OEIS A391791 terms 1..22
    const u64 want[]={0,1,5,20,65,190,530,1407,3585,8942,21819,52204,123190,287044,661329,1509949,3420580,7688444,17173896,38143782,84262365,185278522,405700861};
    int bad=0; for(int n=1;n<=22;n++){ auto sc=solve(n,true); u64 a=*std::max_element(sc.begin(),sc.end()); if(a!=want[n]){bad++; printf("n=%d got %llu want %llu\n",n,(unsigned long long)a,(unsigned long long)want[n]);} }
    printf("a(1..22) vs OEIS: %d mismatches\n%s\n",bad,bad?"TEST FAILED":"ALL TESTS PASSED"); return bad!=0; }
  if(argc<2){ puts("usage: ./coin test | ./coin n"); return 1; }
  int n=atoi(argv[1]); if(n<2||n>40){ puts("n out of range"); return 1; }
  double need=peakGB(n), have=physGB(); printf("n=%d needs about %.1f GB of RAM at peak; this machine has %.1f GB\n",n,need,have); fflush(stdout);
  if(have>0 && need>0.7*have){ puts("REFUSING: would use more than 70% of RAM. Try a smaller n."); return 1; }
  auto sc=solve(n,false); u64 best=*std::max_element(sc.begin(),sc.end()); int conj=(n+3)/2;
  printf("n=%d  a(n)=%llu  conjectured best opening %d\n",n,(unsigned long long)best,conj);
  for(int c=1;c<=n;c++) printf("  open %2d: %llu%s\n",c,(unsigned long long)sc[c],sc[c]==best?"   <== best":"");
  bool ok = sc[conj]==best; int others=0; for(int c=1;c<=n;c++) if(c!=conj && sc[c]==best) others++;
  printf("%s\n", !ok ? "*** CONJECTURE FAILS: the conjectured opening is not optimal ***" : others ? "conjectured opening is optimal but TIED with another" : "conjecture holds (unique best opening)");
}
