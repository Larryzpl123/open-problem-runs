"""PARI/GP (via cypari2): W_n is irreducible over Q for 3 <= n <= 800, and for odd n up to 1201."""
import cypari2
pari=cypari2.Pari(); pari.allocatemem(8*10**9)
def W(n):
    Wc=[1]
    for m in range(1,n):
        if m%2==1: Wc=[(j+1)*a for j,a in enumerate(Wc)]
        else:
            new=[0]*(len(Wc)+1)
            for j,a in enumerate(Wc):
                new[j]+=a*(1+j); new[j+1]+=-a*(6+4*j)
            Wc=new
    return Wc
bad=[n for n in range(3,801) if not pari.polisirreducible(pari('Pol(%s)'%str(W(n)[::-1])))]
print('reducible W_n, 3 <= n <= 800:',bad)
# odd n only, 801..1201 (about 4 min more); used for Theorem 14
bad_odd=[n for n in range(801,1202,2) if not pari.polisirreducible(pari('Pol(%s)'%str(W(n)[::-1])))]
print('reducible W_n, odd 801 <= n <= 1201:',bad_odd)
