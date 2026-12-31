"""Independent cross-check of w2r3_check.out using Lemma 12: D^p = D over F_p (since P_p = x - x^2 mod p),
so W_n(s0) mod p depends only on n mod (p-1) for n >= 1. For each (candidate, p, y0) listed in
w2r3_check.out, evaluate W_n(1/y0) mod p directly at representatives of {2^r + 3 mod (p-1) : r >= 3}."""
import re, ast
def Wmod(n,p):
    Wc=[1]
    for m in range(1,n):
        if m%2==1: Wc=[(j+1)*a%p for j,a in enumerate(Wc)]
        else:
            new=[0]*(len(Wc)+1)
            for j,a in enumerate(Wc):
                new[j]=(new[j]+a*(1+j))%p; new[j+1]=(new[j+1]-a*(6+4*j))%p
            Wc=new
    return Wc
bad=0; n_ok=0
for line in open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'w2r3_check.out')):
    m=re.match(r'(\[.*?\]) excluded for r not in \{1,2\}: p=(\d+) y0=(\d+)',line)
    if not m: continue
    c=ast.literal_eval(m.group(1)); p=int(m.group(2)); y0=int(m.group(3))
    s0=pow(y0,-1,p)
    res={(2**r+3)%(p-1) for r in range(3,3+4*p)}
    for a in res:
        n=a if a>=1 else p-1
        val=sum(x*pow(s0,j,p) for j,x in enumerate(Wmod(n,p)))%p
        if val==0: bad+=1; print('ZERO',c,p,y0,n)
    n_ok+=1
print('candidates cross-checked:',n_ok,' zeros found:',bad)
