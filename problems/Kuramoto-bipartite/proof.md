# A bipartite Kuramoto network synchronizes when every vertex sees more than 3/4 of the other side

[← README](README.md) · Written by Claude (Anthropic), working under the direction of Peilin Larry Zhong. Computer-assisted.

**Theorem.** Let G be a finite bipartite graph with parts U, V in which every vertex is adjacent to more than 3/4 of the other part. Then the only local minima of E(x, y) = - sum over edges of cos(x_i - y_j) are the synchronous states. The constant 3/4 cannot be lowered.

Labels: PAPER = written proof. COMPUTER = the step rests on a program; the last section says exactly on what.

## 0. Sharpness (PAPER)
Put U in clusters at 0, 120, 240 degrees and V at 60, 180, 300. Join neighbouring clusters completely and opposite clusters by a k-regular pattern of density kappa < 1/4. The degree fraction is 2/3 + kappa/3 < 3/4. The Hessian splits. Inside clusters its eigenvalues are at least 1/3 - 2 kappa/3 > 0. On cluster averages they are (in units of 1/3) (1 - cos(pi k/3)) - kappa(1 - (-1)^k), k = 1..5, that is 1/2 - 2 kappa, 3/2, 2 - 2 kappa: all positive exactly when kappa < 1/4. So the state is a strict local minimum up to rotation.

## 1. Set-up
L = 1 - K (non-edges), averages over the uniform measures on U and V. Every row and column average of L is below 1/4. A = mean e^{ix}, B0 = mean e^{iy}.
At a local minimum: row by row, mean of K sin(x - y) = 0 and mean of K cos(x - y) >= 0; and, testing the Hessian with cos and sin of the phases, mean of K c(1 - c) >= 0, c = cos(x - y).

**Lemma 1 (PAPER).** If |A| or |B0| exceeds sin 15 deg, the state is synchronous.

Proof. Fix a row i, put w = e^{i x_i} conj B0 and r = mean over j of L e^{i(x_i - y_j)}, so |r| < 1/4. The two row conditions say Im w = Im r and Re r <= Re w. If Re w < 0, then |r| >= |w| = |B0|, so |B0| < 1/4. Hence, if |B0| >= 1/4, every x_i has cos(x_i - arg B0) >= 0 and |sin(x_i - arg B0)| <= 1/(4|B0|), and averaging gives |A|^2 >= 1 - 1/(16|B0|^2), that is |B0|^2(1 - |A|^2) <= 1/16. The same holds with A and B0 exchanged.
Let |B0| > sin 15 deg > 1/4 (the other case is symmetric). Then |A|^2 >= 1 - 1/(16|B0|^2) > 1 - cos^2 15 deg = sin^2 15 deg, because sin 15 deg cos 15 deg = 1/4. So both inequalities hold. If b is the smaller modulus, b^2(1 - b^2) <= 1/16, and b > sin 15 deg forces b >= cos 15 deg. Now |sin(x_i - arg B0)| <= 1/(4 cos 15 deg) = sin 15 deg for all i, and likewise for y_j and arg A. As arg A lies within 15 deg of arg B0, all |x_i - y_j| <= 45 deg. Take the vertex with the largest phase: force balance makes all its neighbours equal to it, and the graph is connected (two vertices of the same part have a common neighbour). So all phases are equal.

Turn V by 180 degrees: y now denotes the turned phase, B = -B0, S = mean e^{2ix}, T = mean e^{2iy}. 4L is a sub-coupling of the two phase measures: pairs (x, y) of total mass 1 - mu, and unpaired mass mu > 0. Write d = x - y in (-pi, pi], h = d/2, m = x - h, z = e^{im}, s = sin^2 h, sg = sin h, g = cos h, E for the integral over pairs.
- Torque (T): for all test functions f, E sin d f(x) = 4 mean of Im(e^{ix} conj B) f(x); E sin d f(y) = 4 mean of Im(A e^{-iy}) f(y).
- Second order (H): Phi <= 0, where Phi = Re(S conj T)/2 + Re(A conj B) + e/2, e = E s(3 - 2s) + mu.

With P = (A+B)/2, Q = (A-B)/2, Sigma = (S+T)/2, R = (S-T)/2: Phi = |P|^2 - |Q|^2 + |Sigma|^2/2 - |R|^2/2 + e/2.
Put A3 = mean e^{3ix}, B3 = mean e^{3iy}, W = -(A3 conj B - B3 conj A)/2. Testing (T) with e^{2ix}, e^{2iy} and adding gives E sin d (1 - 2s) z^2 = 2iW. Since R = i E sin d z^2 + (unpaired part of modulus <= mu), for every real lambda

(1)  R + 2 lambda W = i E sin d (1 - lambda(1 - 2s)) z^2 + (unpaired part of modulus <= mu).

## 2. A = B = 0 (PAPER)
Then W = 0. With lambda = 1/4 and 3 - 2s - 4(1-s)(3/4 + s/2)^2 = (2s-1)^2 (s+3)/4 >= 0, Cauchy-Schwarz gives |R|^2 <= e, so Phi >= |Sigma|^2/2 >= 0. Equality with mu > 0 forces s = 1/2 on all pairs and |R| = 1: the square state, treated in 6.

## 3. Large |R| (PAPER, one-variable maxima by COMPUTER)
For kappa >= 1/2 let tau(kappa) = max over s in [0,1] of 2 sqrt(s(1-s)) (kappa - 1/2 + s) - s(3 - 2s). At s = 1/2 this is kappa - 1, so the unpaired mass is covered too. By (1) with lambda = 1/(2 kappa): e >= kappa |R + W/kappa| - tau.
Rotate so that R = r >= 0. Then 1 - r = (E|e^{2ix} - 1|^2 + E|e^{2iy} + 1|^2)/4 (means over all of U, V), and
A3 = A + 2i Im A + eps1, |eps1| <= mean |e^{2ix} - 1|^2;  B3 = -B - 2 Re B + eps2, |eps2| <= mean |e^{2iy} + 1|^2.
Hence Re W = -2 Re(A conj B) + (error of modulus <= 2 t (1 - r)), t = max(|A|, |B|), and

(2)  Phi >= (kappa r - tau(kappa) - r^2)/2 - t(1 - r)  for every kappa >= 1/2.

For kappa = 5/4 one has tau = 1/4 exactly (because (1/4 + 3s - 2s^2)^2 - 4s(1-s)(3/4 + s)^2 = (2s-1)^2 (32s^2 - 8s + 1)/16 >= 0), so Phi >= (1 - r)((r - 1/4)/2 - t), which settles r >= 0.99. For smaller r and t <= sin 15 deg the best kappa makes (2) positive for r*(t) <= r < 1, e.g. r*(0.035) = 0.132, r*(0.1) = 0.341, r*(0.2) = 0.601, r*(sin 15 deg) = 0.726. (2) is concave in r for fixed kappa, so section3.py checks it at the two ends of each r-cell, with an upper bound for tau(kappa), for 261 values of t. The right side of (2) decreases in t, so the result for t holds for every smaller t; the search always rounds t up to the next of these values.

## 4. Small |R|, 0.018 <= t <= sin 15 deg (COMPUTER)
Swapping U and V and rotating, assume A > 0 and |B| <= A = t; reflecting, Im B >= 0. For real multipliers v0..v14 and complex c, (T) with harmonics 0, 1, 2 and the moment equations for A, B, R give, for each box of (A, B, R),
Phi >= E k_pair(x, y) + E_unpaired k_miss(x, y) + (concave function of A, B, R separately in each coordinate),
where |Sigma|^2/2 is replaced by Re(Sigma conj c) - |c|^2/2. The bound is therefore smallest at a vertex of the box, and it is enough that two trigonometric polynomials are positive on the torus at each vertex. Written out: with F(x) = v6 + v7 cos x + v8 sin x + v9 cos 2x + v10 sin 2x, G(y) = v11 cos y + v12 sin y + v13 cos 2y + v14 sin 2y and
C(x, y) = 4 Im(e^{ix} conj B) F(x) + 4 Im(A e^{-iy}) G(y) - Re(e^{ix} conj a + e^{iy} conj b + (e^{2ix} - e^{2iy}) conj r/2) + Re((e^{2ix} + e^{2iy}) conj c)/2, a = v0 + i v1, b = v2 + i v3, r = v4 + i v5, c = v15 + i v16, one has
k_pair = (1 - cos d)(2 + cos d)/4 - sin d (F + G) + C, k_miss = 1/2 + C,
and the remaining function is Re(A conj a + B conj b + R conj r) + A Re B - |R|^2/2 - |c|^2/2.

The multipliers come from a linear program that maximises the bound over all vertices of the box at once (search.py). A box is accepted only when check.cpp certifies both polynomials at all 8 vertices (exact gradient, second-order Taylor bound on cells of the torus, slack 1e-10 for rounding); otherwise it is bisected. recheck.py is a second check in a different form: it computes Fourier coefficients of the polynomials, bounds the second derivatives from them, and replays the bisection to confirm that the boxes cover the region.

| t | boxes | failed check.cpp | failed recheck.py |
|---|---|---|---|
| 0.2 to 0.2589 | 1808 | 0 | 0 |
| 0.15 to 0.2 | 1859 | 0 | 0 |
| 0.11 to 0.15 | 1989 | 0 | 0 |
| 0.08 to 0.11 | 2232 | 0 | 0 |
| 0.06 to 0.08 | 2693 | 0 | 0 |
| 0.045 to 0.06 | 3440 | 0 | 0 |
| 0.035 to 0.045 | 4571 | 0 | 0 |
| 0.025 to 0.035 | 8438 | 0 | 0 |
| 0.018 to 0.025 | 14011 | 0 | 0 |
| total | 41041 | 0 | 0 |

End-to-end test (test_boxes.py): for 2516 random couplings that satisfy force balance, a box containing (A, B, R) was always found, and Phi equals the certified expression plus |Sigma - c|^2/2 up to 3e-14. The smallest Phi seen was 0.0073.

## 5. Small |R|, 0 < t <= 0.018: near the hexagon
Assume Phi <= 0, 0 < t = max(|A|,|B|) <= 0.018 and |R| < r*(0.018). Most estimates below hold in the larger range t <= 0.035, |R| < 0.133; only errors.py is used with q <= 0.018. Goal: contradiction.

### 5a. A priori sizes
q = |Q|, p = |P|; p^2 + q^2 = (|A|^2+|B|^2)/2 <= t^2. From Phi <= 0: e <= 2q^2 - 2p^2 + |R|^2 - |Sigma|^2, |Sigma|^2 <= 2q^2 + |R|^2.
(1) with lambda = 1 and 4 s^{3/2} (1-s)^{1/2} <= (2/sqrt 3) s(3-2s): r0 := R + 2W has |r0| <= (2/sqrt 3) e. Also |W| <= (|A|+|B|)/2 <= sqrt(p^2+q^2).
So e <= 2t^2 + (2t + 1.1548 e)^2, and since e <= 2t^2 + 0.133^2 this puts e below the small root, e <= 7.26 t^2.
If q = 0 then |W| <= |V| p <= (3 sqrt e + mu) p, and e <= |R|^2 - 2p^2 forces e = p = 0. So q > 0. Rotate so that Q = q.

### 5b. Exact relations from force balance
U = (A3+B3)/2, V = (A3-B3)/2, W = U q - V conj P. Subscript m: contribution of unpaired mass (modulus <= mu).
- E g sg = -4 q Im P
- E sg z = -i(q - Q_m)
- E s g z = P - Sigma conj P + R q
- E sg^3 z = i(Q_m + R conj P - Sigma q)
- r0 = 4i E sg^3 g z^2 + r_m
Write E z^3 cos 3h = (1 - delta) u with |u| = 1, zeta = z^3 conj u = e^{i chi}, u = e^{i phi}. Then delta = mu + E(1 - cos 3h cos chi), and W = (1-delta) u q + w, |w| <= mu q + |V| p.

### 5c. Main inequality
sg0 = -2 q sin m, tau = sg - sg0, k = 6 - 8 delta. Use |P|^2 >= 2q^2 Re(conj u P) - q^4 and |Sigma|^2/2 + 3q^2 Re Sigma >= 4q^2 Re Sigma - q^4/2, then replace P and Sigma by 5b. Result:

Phi >= E Psi - 13.5 q^4 - Err + (unpaired terms >= (1/2 - 4q) mu),

Psi = 1.5 tau^2 - s^2 + 6 q^2 s cos 2m + 8 q (1-delta) sin(m - chi) sg^3 g - k q^2 s g cos(m - phi) - 4 q sin m sg^3 + 4 q^2 (1 - cos 3h cos chi) + q^4 g (12 cos(m - phi) + 6 cos(m + phi)).

Derivation, step by step (k = 6 - 8 delta):
1. R = r0 - 2W and W = (1-delta)uq + w give -|R|^2/2 = -2(1-delta)^2 q^2 + 2 Re(r0 conj W) - (terms of Err). Here -2(1-delta)^2 q^2 = -2q^2 + 4 delta q^2 - 2 delta^2 q^2, and 4 q^2 delta = 4q^2 mu + E 4q^2(1 - cos 3h cos chi).
2. 2 Re(r0 conj W) = 2q(1-delta) Re(4i conj u E sg^3 g z^2) + (terms of Err) = 8q(1-delta) E sin(m - chi) sg^3 g + (terms of Err), since conj u z^2 = e^{i(chi - m)}.
3. e/2 = E(1.5 s - s^2) + mu/2 and 1.5 s = 1.5 tau^2 + 3 sg sg0 - 1.5 sg0^2. By 5b, E 3 sg sg0 = 6q^2 (up to mu q). Also 1.5 sg0^2 = 3q^2 - 3q^2 cos 2m, and E cos 2m = Re Sigma + 2 E s cos 2m (up to mu). With the -q^2 of -|Q|^2 and the -2q^2 of step 1, all constants q^2 cancel. What stays is 3q^2 Re Sigma + 6q^2 E s cos 2m.
4. |P|^2 >= 2q^2 Re(conj u P) - q^4, and |Sigma|^2/2 + 3q^2 Re Sigma >= 4q^2 Re Sigma - q^4/2 (from |Sigma - q^2|^2 >= 0).
5. 4q^2 Re Sigma = 4q Re(R conj P) - 4q E sg^3 sin m + (mu), and 4q Re(R conj P) = -8(1-delta) q^2 Re(conj u P) + (terms of Err). So Re(conj u P) has total coefficient -k q^2.
6. P = E s g z + Sigma conj P - Rq gives -k q^2 Re(conj u P) = -k q^2 E s g cos(m - phi) - 2k(1-delta) q^4 + (terms of Err), and 2k(1-delta) <= 12. The constant is q^4 + q^4/2 + 12 q^4 = 13.5 q^4.
The last term has expectation at most 18 q^4 (p + mu) in modulus and is included to level Psi. Err collects 18q^4(p+2mu), |r0|^2/2, |k| q^2 (|Sigma| p + 2|w| q + |r0| q), 8q|w|p, 4q|r0|p, 4q|w|, 2|w|^2, 2|w||r0|, 2q^2 delta^2.

### 5d. Lower bound for Psi (COMPUTER, interval arithmetic: psi_min.cpp)
Reserve 0.6 tau^2 for |tau| <= 0.4, 0.27 tau^2 for |tau| > 0.4, and 4 q^2 * 0.8 * max(cos 3h, 0)(1 - cos chi). Call the rest Psi'. It is affine in delta, so delta = 0 and delta = 1 suffice.
Claim: Psi' >= 17 q^4 for 0 < q <= 0.035.
- |tau| >= 0.1: branch and bound in (q, m, chi, sg), q from 0.
- |tau| <= 24 q^2 and |chi| <= 55 q: branch and bound for Psi'/q^4 in (q, m, eta = chi/q, xi = tau/q^2). In these variables the function is smooth up to q = 0, so the limit is included.
- What is left, by hand. Put x = sg/q, |x| <= 2 + q|xi|. The term 4(1 - cos 3h)/q^2 is at least 12 x^2 here and absorbs both quadratic terms, so Psi'/q^4 >= 0.9 xi^2 + 0.8 cos 3h (1 - cos chi)/q^2 - (x^4 + 12|x|^3 + 18).
  If |tau| < 0.1 and |xi| > 24: 0.9 xi^2 wins (q^2|xi| = |tau| <= 0.1, so x^4 + 12|x|^3 <= 0.2 xi^2 + 176 q|xi| + 112).
  If |xi| <= 24 and |chi| > 55 q: |x| <= 2.84, the bracket is at most 358, and 0.8 cos 3h (1 - cos chi)/q^2 >= 0.154 * 55^2 = 466 > 358 + 17.

### 5e. Error budget (errors.py, and by hand for q <= 0.001)
Let w = 0.6/0.27 for |tau| <= 0.4 and w = 1 otherwise, N = E w tau^2 (so the tau reserve is 0.27 N), v = E max(cos 3h, 0)(1 - cos chi), s0 = E sg0^2, X = E|sg0 tau|, Es = E s, s3 = E |sg|^3.
Bounds used (the pointwise inequalities behind them are proved below):
- s0 = 2q^2 E(1 - cos 2m) <= 2q^2 (1 + |Sigma| + 2 Es + mu), because Sigma = E z^2 (1 - 2s) + unpaired. X <= sqrt(0.45 s0 N) + 5qN.
- Es <= e, Es <= s0 + 2X + N, 0.93 Es <= e/3 + 0.83 N.
- s3 <= 2q s0 + 6qX + 6qN + (1+2q)N; E |sg|^3 g <= 2q s0 + 6qX + (6q + 1/2)N; |r0| <= min(1.1548 e, 4 E|sg|^3 g + mu).
- |E sg| <= 4qp + E|sg|(1-g) and |3 sg(1-g) - 4 sg^3| <= 2.5|sg|^3, so |V| <= 12qp + 5.56 s3 + 3 sqrt(2.5 v Es) + 120N + mu. Here pairs with cos 3h < 0.8 are paid for by 120 N; also |V| <= 3 sqrt(Es) + mu.
- |E zeta - 1| <= sqrt(2.5 v) + 200N; delta <= mu + 4.5 Es + v.
- P - Sigma conj P + Rq = E s g z and R = r0 - 2Uq + 2V conj P. Replace s g by sg0^2 = 2q^2(1 - cos 2m), at a cost 2X + N + 2q s3. The term -q^2 E z^3 and 2q^2 U add up to q^2 u, which bounds p.
- |Sigma| q <= |R|p + mu + s3.

Proofs of the pointwise inequalities (0 < q <= 0.035, |sg0| <= 2q, tau = sg - sg0, |tau| <= 1 + 2q); pointwise.py only double-checks them:
- (2/3)s^2 <= 0.07 s + 0.83 w tau^2. If s <= 0.105 the first term is enough. Otherwise |sg| >= 0.324, so |sg| <= |tau| + 0.07 <= 1.28|tau|. If |tau| <= 0.4 then s <= 0.221 and (2/3)s^2 <= 0.148 * 1.64 tau^2. If |tau| > 0.4 then s <= 1.39 tau^2 and (2s/3 - 0.07)s <= 0.597 * 1.39 tau^2 <= 0.83 tau^2.
- |sg|^3 <= |sg0|^3 + 3 sg0^2|tau| + 3|sg0|tau^2 + |tau|^3, with |sg0| <= 2q and |tau| <= 1 + 2q.
- For |sg|^3 g the last two terms must be at most (6q + 1/2) w tau^2. If |tau| <= 0.4, |tau| <= w/2. If |tau| > 0.4, |tau| <= |sg| + 2q, so it is enough that |sg|g + 8qg <= 1/2 + 6q. This is clear for g <= 3/4; for g = cos b > 3/4 it says 1/2 - (1/2) sin 2b >= q(8 cos b - 6), which holds for q <= 0.035 (left side 0.0039 and right side 0 at b = 41.4 deg, and the left side grows faster as b decreases).
- |s g - sg0^2| <= 2|sg0 tau| + tau^2 + 2q|sg|^3. If s g >= sg0^2, use s - sg0^2 <= 2|sg0 tau| + tau^2. Now let s g < sg0^2. Since sg0^2 - s <= 2|sg0 tau| - tau^2, it is enough that s(1-g) <= 2q|sg|^3 + 2 tau^2.
  If |sg| <= 4q <= 0.14, then s(1-g) = s^2/(1+g) <= 0.503 (2q + |tau|)|sg|^3. For |tau| <= 1.9q this is at most 2q|sg|^3. For |tau| > 1.9q, |sg|^3 <= 0.08q <= 0.043|tau|, so the tau part is below 2 tau^2.
  If |sg| > 4q, then s g < sg0^2 <= 4q^2 < s/4 forces g < 1/4, so |tau| > 0.89 and tau^2 >= 4q^2 >= sg0^2.
- cos 3h < 0.8 forces |sg| >= 0.212, so |tau| >= 0.142 and 120 w tau^2 >= 2.
- 1 - cos 3h = 2 sin^2(1.5h) and sin 1.5h <= 1.5 sin h on [0, pi/2].
- 3 sg(1-g) - 4 sg^3 = sg^3 (3/(1+g) - 4), and 3/(1+g) is in [1.5, 3].

errors.py iterates these (each is monotone in all quantities) on q-intervals and checks cells: upper bounds at the upper corner, reserves at the lower corner. Result: reserves - Err >= -0.3 q^4 for 0.001 <= q <= 0.018.

**q <= 0.001 (PAPER).** From 5a, e <= 2q^2 - 2p^2 + (2q + 2(3 sqrt e + e)p + 1.1548 e)^2 with e < 0.0091; the p-terms are absorbed by -2p^2, first giving e <= 7q^2 and then e <= 6.3q^2. Hence p <= 1.8q, |V| <= 7.6q, |R| <= 2.1q, |Sigma| <= 2.6q, p <= (|R|q + Es)/(1 - |Sigma|) <= 13q^2, |r0| <= 7.3q^2, E tau^2 <= 22q^2 and so N <= 2.23 * 22q^2 <= 50q^2. The list then gives |r0| <= 17q^3 + 24q^2 sqrt N + 2.2N + mu and s3 <= 4.1q^3 + 6q^2 sqrt N + 1.01N. Terms of Err, over q^4, beyond a small fraction of the reserves:
2q^2 delta^2 <= 2.01 q^2 v + 0.003 q^4 (the reserve is 3.2 q^2 v); 18q^4 p: < 0.001; |r0|^2/2: 0.07 + 0.63; 6q^2|Sigma|p: 0.21; 6q^3|r0|: 0.05; 4q|r0|p: 0.02; 4q|V|p: 619 q^4 sqrt v - 1.19 q^2 v <= 0.09 q^4, rest < 0.01; 2(|V|p)^2 and the products with |V|p: < 0.04. The total is below 2.

So Phi >= (17 - 13.5 - 2) q^4 > 0. Contradiction.

## 6. The square state, r = 1 (PAPER)
Then x is in {0, pi} and y in {pi/2, -pi/2} up to rotation, every edge has cos(x - y) = 0, and the Hessian is zero. Move only x_i by a and y_j by b for one edge ij. By force balance the energy change is, up to sign, sin(a - b) - sin a + sin b = ab(a - b)/2 + higher order, which takes both signs. So this is not a local minimum.

## 7. What rests on computation
| step | program | arithmetic |
|---|---|---|
| 3, one-variable maxima | section3.py | floating point, grid with a second-derivative bound |
| 4, multipliers | search.py | any; the multipliers are only proposals |
| 4, positivity for every box | check.cpp and recheck.py | floating point with rigorous derivative bounds and slack 1e-10 |
| 4, boxes cover the region | recheck.py | exact comparison of box corners |
| 5d | psi_min.cpp | interval arithmetic (outward widening; sin and cos of the C library assumed accurate to 4e-15) |
| 5e, 0.001 <= q <= 0.018 | errors.py | floating point, monotone bounds on cells; margin 3.2 q^4 |
