import gzip,sys
from sympy import factorint, primerange
pp={}
for q in primerange(2,600):
    j=2
    while q**j<=300000:
        pp[q**j]=(q,j); j+=1
res={}
for line in gzip.open(sys.argv[1],'rt'):
    if line.startswith('#'): continue
    f=line.split()
    if not f: continue
    k=f[0]
    if k.isdigit() and int(k) in pp: res[int(k)]=f[1:]
blank=[]
for n in sorted(pp):
    f=res.get(n)
    st='MISSING' if f is None else ('factor known' if len(f)>=2 else ('BLANK '+f[0][:6] if f[0][0]=='c' else 'SINGLE '+f[0][:12]))
    if not st.startswith('factor'): print(n,pp[n],st)
    if f and len(f)==1: blank.append(n)
print('total prime powers j>=2 <=300000:',len(pp))
print('blank:',blank)
