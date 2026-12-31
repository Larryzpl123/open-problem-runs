import gmpy2
def a(n,R=400):
    d=len(str(n)); M=10**d; v=0
    for r in range(1,R+1):
        v=v*M+n; c=v*10+1
        if gmpy2.is_prime(c,25): return r
    return None
oeis=[1,3,1,1,11,1,1,2,2,1,9,3,1,5,1,3,15,1,1,2,1,60,3,1,1,2,1,1,5,5,1,2,1,6,12,3,12,3,5,1,2,1,1,5,3,1,0,2,1,9,2,1,6,1,6,18,1,3,45,1,6,3,1,1,2,1,0,3,1,1,2,3,4,8,1,1,6,2,36,96,1,1,5,304,6,2,6,1,2,2,1,2,5,1,6,5,1,2,1,0]
bad=[]
for n,e in enumerate(oeis,1):
    g=a(n)
    if (g or 0)!=e and not (e==0 and g is None): bad.append((n,e,g))
print('mismatches',bad)
# closed form check for n=10^m
for m in range(1,6):
    x=10**(m+1)
    for r in range(1,6):
        v=int(str(10**m)*r)*10+1
        assert v==(x**(r+1)-1)//(x-1)
print('closed form ok')
