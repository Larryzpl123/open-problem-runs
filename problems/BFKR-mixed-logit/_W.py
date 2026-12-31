def W(n):
    """Coefficients (in s, low to high) of W_n: W_1 = 1, W_{n+1} = d/ds(s W_n) (n odd), (1-6s)W_n + s(1-4s)W_n' (n even)."""
    Wc=[1]
    for m in range(1,n):
        if m%2==1: Wc=[(j+1)*a for j,a in enumerate(Wc)]
        else:
            new=[0]*(len(Wc)+1)
            for j,a in enumerate(Wc):
                new[j]+=a*(1+j); new[j+1]+=-a*(6+4*j)
            Wc=new
            while Wc[-1]==0: Wc.pop()
    return Wc
def v(a,p):
    if a==0: return None
    c=0
    while a%p==0: a//=p; c+=1
    return c
