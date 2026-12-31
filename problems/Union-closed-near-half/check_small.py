"""Finite checks for README.md.
1. Union-closed families on 4 points with 8 members and all frequencies 1/2: block families only.
2. n=3, exhaustive: H union-closed, every upward link of measure >= 1/3, D union-closed, D v H in D  =>  score(D) >= 0.
3. n=4, random: same statement."""
import itertools, random
def uc(F): return all(a|b in F for a in F for b in F)
def score(F,n): return sum(2*bin(a).count('1')-n for a in F)
def links_ok(H,n):
    for j in range(n):
        ys=[y for y in H if y>>j&1]
        c=sum(1 for x in range(2**n) if x>>j&1 and any(y&~x==0 for y in ys))
        if 3*c<2**(n-1): return False
    return True
def is_block(F,n):
    cols={}
    for j in range(n):
        c=frozenset(a for a in F if a>>j&1)
        if c: cols[c]=1
    return len(F)==2**len(cols)
cnt=0
for F in itertools.combinations(range(16),8):
    S=set(F)
    if all(2*sum(a>>j&1 for a in F) in (8,0) for j in range(4)) and uc(S):
        cnt+=1; assert is_block(S,4),F
print("1. families found:",cnt,"all block")
fam=[set(i for i in range(8) if m>>i&1) for m in range(1,256)]
fam=[F for F in fam if uc(F)]
good=[H for H in fam if links_ok(H,3)]
t=0
for H in good:
    for X in fam:
        if all(a|b in X for a in X for b in H):
            t+=1; assert score(X,3)>=0,(H,X)
print("2. pairs checked:",t,"H:",len(good))
random.seed(1); t=0
def close(G,H):
    X=set(G)
    while True:
        Y=X|{a|b for a in X for b in X|H}
        if Y==X: return X
        X=Y
for _ in range(60000):
    H=close(random.sample(range(16),random.randint(2,8)),set())
    if not links_ok(H,4): continue
    X=close(random.sample(range(16),random.randint(1,5)),H)
    t+=1; assert score(X,4)>=0,(H,X)
print("3. random pairs checked:",t)
