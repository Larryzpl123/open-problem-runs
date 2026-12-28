#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10);
  uint16_t *s=calloc(N+1,2);
  for(uint64_t p=2;p*p<=N;p++) if(!s[p]) for(uint64_t q=p*p;q<=N;q+=p) if(!s[q]) s[q]=p;
  uint64_t cnt=0;
  for(uint64_t n=2;n<=N;n++){
    uint64_t x=n; u128 enc=0; int ok=1;
    while(x>1){
      uint64_t p=s[x]?s[x]:x; int e=0; while(x%p==0){x/=p;e++;}
      // append p then e
      uint64_t parts[2]={p,(uint64_t)e};
      for(int i=0;i<2;i++){uint64_t v=parts[i],t=v,m=1;do{m*=10;t/=10;}while(t);enc=enc*m+v;}
      if(enc>(u128)n){ok=0;break;}
    }
    if(ok && enc==n){printf("FIXED %llu\n",(unsigned long long)n);fflush(stdout);}
    if(n==2||n==6||n==12||n==223||n==31||n==177147){ /* test print */ 
      x=n;enc=0; while(x>1){uint64_t p=s[x]?s[x]:x;int e=0;while(x%p==0){x/=p;e++;}uint64_t parts[2]={p,(uint64_t)e};for(int i=0;i<2;i++){uint64_t v=parts[i],t=v,m=1;do{m*=10;t/=10;}while(t);enc=enc*m+v;}}
      printf("enc(%llu)=%llu\n",(unsigned long long)n,(unsigned long long)enc);}
  }
  printf("done %llu\n",(unsigned long long)N);
}
