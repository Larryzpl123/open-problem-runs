#include <stdio.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int powerful(u128 n){ if(n==0) return 1; for(uint64_t p=2;(u128)p*p*p<=n||p<2000000;p++){ if((u128)p*p>n) break; if(n%p==0){ n/=p; if(n%p) return 0; while(n%p==0) n/=p; } }
  if(n==1) return 1; return 0; /* leftover prime > sqrt => exponent 1 */ }
int main(){ for(long long z=-300000;z<=300000;z++){ __int128 v=(__int128)z*z*z+1; u128 a=v<0?-v:v; if(powerful(a)) printf("%lld\n",z);} }
