# Which step differences d = a(n) are compatible with 3/4 < 6^j / 2^d < 4/3 for some integer j?
# (Strict window, as used by the cited bound.) Also lists |d| <= 27 not of the form 5x + 8y.
from fractions import Fraction as F
def rep(v): return any(v - 8*y >= 0 and (v - 8*y) % 5 == 0 for y in range(v // 8 + 1))
adm = []
for d in range(-60, 61):
    ok = False
    for j in range(-40, 41):
        w = F(6)**j / F(2)**d
        if F(3, 4) < w < F(4, 3): ok = True; break
    if ok: adm.append(d)
print("admissible d in [-60, 60]:", adm)
print("admissible d with |d| not of the form 5x+8y:", [d for d in adm if not rep(abs(d))])
print("|d| <= 27 not of the form 5x+8y:", [v for v in range(1, 28) if not rep(v)])
print("boundary case: d = 3, j = 1 gives exactly", F(6) / F(8))
