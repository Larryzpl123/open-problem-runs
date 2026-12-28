import gmpy2, sys, time
N0,N1,W,K=map(int,sys.argv[1:5]); log=open(f"a116_{K}.log","a"); t=time.time(); cnt=0
s=gmpy2.mpz(0); p3=gmpy2.mpz(1); p2=gmpy2.mpz(1)
for n in range(1,N1+1):
    p3*=3; p2*=-2; s+=p3+p2
    if n<N0: continue
    if n in (11,17,71,91,431) or n<N0: pass
    if n%250==0 and K==0: log.write(f'..n={n} t={time.time()-t:.0f}\n'); log.flush()
    if gmpy2.gcd(s, 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47)!=1: continue
    cnt+=1
    if cnt%W!=K: continue
    log.write(f'n={n} t={time.time()-t:.0f}\n'); log.flush()
    r=gmpy2.is_fermat_prp(s,2)
    if r:
        b=gmpy2.is_strong_bpsw_prp(s); log.write(f"PRP n={n} digits={len(gmpy2.digits(s))} bpsw={int(b)} t={time.time()-t:.0f}\n"); log.flush()
