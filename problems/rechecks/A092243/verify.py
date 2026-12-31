# Independent check, literal Lean definition: p(i) = Nat.nth Nat.Prime i (0-indexed), primeGap n = p(n)-p(n-1)
from sympy import primerange, prime
N=261160
ps=list(primerange(2, 3700000))  # ps[i] = p(i), 0-indexed
assert ps[0]==2 and len(ps)>N+1
def gap(n): return ps[n]-ps[n-1]
def sgn(x): return (x>0)-(x<0)
a=0; vals={}
for k in range(2,N+1):
    a+=sgn(gap(k)-gap(k-1)); vals[k]=a
oeis=[0,1,1,2,1,2,1,2,3,2,3,2,1,2,3,3,2,3,2,1,2,1,2,3,2,1,2,1,2,3,2,3,2,3,2,3,3,2,3,3,2,3,2,3,2,3,3,2,1,2,3,2,3,2,2,2,1,2,1,0,1,2,1,0,1,2,1,2,1,2,3,4,3,3,2,3,4,3,4,5,4,5,4,5,4,5,6,5,4,5,6,5,4,5,4,5,6,5,6,5,6,5,5,4,5]
# OEIS offset 1: a_OEIS(1)=0 ; compare with Lean a(n) for n=1..len
lean=[0]+[vals[k] for k in range(2,len(oeis)+1)]
print("initial terms match OEIS:", lean==oeis)
print("a(41252),a(41253),a(250000):",vals[41252],vals[41253],vals[250000])
for n in range(261140,261160): print(n, vals[n], "gap n-1,n:", gap(n-1), gap(n), "p(n-2),p(n-1),p(n)=",ps[n-2],ps[n-1],ps[n])
print("sympy prime(261150) [1-indexed] =", prime(261150), " prime(261151)=",prime(261151))
print("max a over 250001..261149:", max(vals[n] for n in range(250001,261150)))
