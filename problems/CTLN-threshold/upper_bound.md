# An explicit upper bound for the CTLN threshold: q\*(n) ≤ n/(ln ln n)^(1/69)

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 31 December 2026. A second run of Claude re-derived it; its corrections are included. It is not in Lean, and no mathematician has read it. The proof works for all large n, and no explicit starting point is computed.**

**Theorem.** There is n₁ such that q\*(n) ≤ n/(ln ln n)^(1/69) for all n ≥ n₁.

q\*(n) = o(n) was proved first by bigdog69-lab (Left to Solve PR 387934, in Lean), without a stated rate. The facts of Section 1 and the determinant idea of Section 2 come from there. The rest is new here as far as we know. With `nlogn_bound.md`, for large n,

n/(214·log₂ n) ≤ q\*(n) ≤ n/(ln ln n)^(1/69).

The definition of q\*(n) is in `nlogn_bound.md`. J is the all-ones matrix and 1 the all-ones vector. C, c > 0 are absolute constants that may change from line to line. "n large" is assumed throughout.

## 1. Setup

Put U = (ln ln n)^(1/69). Suppose a non-clique network on n neurons has a stable fixed point with all neurons active and q ≥ n/U. We derive a contradiction.

Write its matrix as A = (δ+ε)(N + rI + sJ), with r = ε/(δ+ε) < 1 and s = (1−ε)/(δ+ε), so q = δ(1−ε)/ε. Let B = N + sJ, D = ns, and M the number of ones of N. If row v of N is zero, so is column v: if N_uv = 1, comparing equations u and v of Ax = 1 gives r x_v ≥ r x_u + x_v, which is impossible as r < 1. So N lives on h vertices with nonzero rows, and M ≥ h.

Let l be the Perron root of B, and let z_1, …, z_m be its other nonzero eigenvalues with |z_1| ≥ |z_2| ≥ …, a_i = Re z_i. Stability gives a_i > −r. Let

G(w) = det(1−wB) = (1−lw)·∏(1−z_i w) = Σ_{j≤k} e_j w^j, k = m+1.

Its degree is at most h+1, so m ≤ h ≤ M.

- (1a) nr(D+nr) = n²ε/(δ+ε)² ≤ UD. So r ≤ U/n.
- (1b) The trace gives Σa_i = D−l, and l ≥ D. So l−D ≤ mr, and Σ|a_i| ≤ 2mr ≤ 2U. Hence l ≤ D+nr, and rl/s ≤ U by (1a).
- (1c) Every nonzero row of N has a one in a column whose row is nonzero, so N has a cycle and l ≥ 1. Also l ≤ 4UD: if nr ≤ D then l ≤ 2D; if not, 1 ≤ l ≤ 2nr, so nr ≥ 1/2, and (1a) gives nr ≤ 2UD. So s ≥ l/(4Un).
- (1d) Let y > 0 be the Perron vector. Then y ≥ s(1ᵀy)/l, so (l−D)1ᵀy = 1ᵀNy ≥ sM(1ᵀy)/l. Hence l−D ≥ sM/l, and M ≤ (l/s)mr ≤ Um. Also −Σa_i = l−D ≥ sm/l ≥ rm/U.

## 2. A determinant bound

Let deg(i) be the row sum plus the column sum of N at i, and band(K,V) the sum of deg(i) over K < deg(i) ≤ V.

**Lemma 1.** Let v ∈ {0, 1/n}, K ≥ 1, 0 < η < 1, x > 0, x²K² ≤ η and V ≥ ln(1/η)/(2ηx²). Then ln|det(1−xN+vJ)| ≤ 21 + 2x²·band(K,V) + 12ηx²M.

*Proof.* Put a = ηx², w_i = exp(−a·deg(i)) if deg(i) > V and w_i = 1 otherwise, W = diag(w), T = WNW. Then det(1−xN+vJ) = det(W)^(−2)·det(W² − xT + v ww'), and det(W)^(−2) ≤ exp(4aM). Let N₀ be N restricted to vertices of degree ≤ K, with strictly lower and upper parts L and R₀. The product (1+xL)(1+xR₀) = 1 + xN₀ + x²LR₀ has determinant 1. Multiplying by it from the left gives W² + R with

R = −x(T−N₀) − x²(N₀T − LR₀) − x³LR₀T + v(1+xN₀+x²LR₀)ww'.

Entrywise 0 ≤ N₀ ≤ T and LR₀ ≤ N₀² ≤ N₀T, so the first three terms have diagonal ≤ 0. The trace of W² times the last term is at most 1+xK+x²K² ≤ 3. The norms of N₀ and LR₀ are at most K and K², the squares of the entries of T add up to at most M, and x²K² ≤ η. So ‖R‖² ≤ 4(x²β + 2ηx²M + 9), where ‖·‖ is the Frobenius norm and β = ‖T−N₀‖². Arcs that touch a vertex of degree > V contribute at most 2M·exp(−2aV) ≤ 2ηM to β, the others at most band(K,V). By Hadamard and AM–GM, ln|det(W²+R)| ≤ (‖W²+R‖²−n)/2 ≤ (6+‖R‖²)/2. Adding 4aM gives the claim. ∎

F(v) = det(1−xN+vJ) is affine in v, so G(x) = F(−xs) = (1+xD)F(0) − xD·F(1/n). Hence |G(x)| ≤ (1+2xD)·exp(bound of Lemma 1).

## 3. Few arcs, and m is large

**Lemma 2.** If M < n^(1/10), then |z_i| ≤ n^(−1/4) for all i.

*Proof.* Σ|z_i|² = 2Σa_i² − (tr B² − l²), and tr B² = tr N² + 2sM + D² ≥ 2sM + D². So Σ|z_i|² ≤ 8m²r² + (l−D)(l+D) − 2sM. The first term is tiny. If l < 2M, then (l−D)(l+D) ≤ 4mrM is tiny. If l ≥ 2M, then 1/s = 1ᵀ(l−N)^(−1)1 gives l−D = s(M/l+Q) with Q = Σ_{j≥2} 1ᵀN^j1/l^j ≤ 2M²/l², since 1ᵀN^j1 ≤ M^j. So (l−D)(l+D) − 2sM ≤ 2slQ ≤ 4sM²/l ≤ 4M²/n, as D ≤ l. In all cases Σ|z_i|² ≤ n^(−1/2). ∎

**Lemma 3.** m ≥ U⁶.

*Proof.* Suppose m < U⁶. Then h ≤ M ≤ U⁷ < n^(1/10), and all |z_i| ≤ n^(−1/4). Let p(w) = det(1−wN), of degree g ≥ 1 because N has a cycle. Then 1ᵀadj(1−wN)1 = (n−h)p(w) + u(w), where the coefficients of u are at most h·h!. So the coefficient of w^(g+1) in G = p − sw·1ᵀadj(1−wN)1 has size at least s(n−h) − s·h·h!. But G = (1−lw)T(w), and the coefficients of T of index ≥ 1 are at most 2^m n^(−1/4), so that coefficient is at most 2^m n^(−1/4)(1+l). As sn = D ≥ l−mr ≥ l/2 and s ≤ l/n, this gives (l/2)(1−h/n) ≤ l·h·h!/n + 2^(m+1) n^(−1/4) l. That is false for large n. ∎

Put κ = 1100 and J₀ = ⌈m/(κU)⌉. Two regimes: **regime S**, M < n^(1/10), where all |z_i| ≤ n^(−1/4); **regime L**, M ≥ n^(1/10), where m ≥ M/U ≥ n^(1/11).

**Lemma 4 (regime L).** Let Y = U^33 and i₀ = ⌊ε₁m⌋ with ε₁ = 1/(200κU). Then i₀ ≤ J₀/200, and |z_i| < 1/Y for i > i₀.

*Proof.* Put d = ε₁/(12Y²), η = d/(24U), ρ = 8η^(−3), K_0 = 1, K_(i+1) = ρK_i². The bands (K_i, K_(i+1)] are disjoint and have total at most 2M ≤ 2Um, so one of the first ⌈2U/d⌉ has mass at most dm. Take its K. Let ω = √η/K; put x = ω if ωl ≥ 2 and x = ω/4 otherwise. As D ≤ l, (1+2xD)/|1−xl| ≤ 5. V = ρK² is allowed in Lemma 1, since x ≥ ω/4. So ln|∏(1−xz_i)| ≤ ln 5 + 21 + 2.5dx²m.

As x ≤ √η ≤ 1/(8U), x|a_i| ≤ 1/4, so 1+x²|z_i|² ≤ |1−xz_i|²·exp(4x|a_i|), and Σ ln(1+x²|z_i|²) ≤ 47 + 5dx²m.

The number of bands is at most 2U/d + 1 ≤ C·U^68 ≤ (1/2)ln ln n. So K ≤ ρ^(2^((ln ln n)/2)) = n^(o(1)), while m ≥ n^(1/11). So dx²m ≥ 47, and the sum is at most 6dx²m. Each |z_i| ≥ 1/Y contributes at least x²/(2Y²). So there are at most 12dY²m = ε₁m of them. ∎

## 4. Coefficients

Write e_j = p_j − s·q_j with integers p_j, q_j.

**(4.1)** |p_j|, |q_j| ≤ E_j := n²(3Um/j)^(j/2) for 1 ≤ j ≤ k. Indeed, by Hadamard, on |w| = R ≤ 1 we have |det(1−wN)| ≤ exp(R²M/2) and |1ᵀadj(1−wN)1| = n|det(1−wN+J/n) − det(1−wN)| ≤ 2n·e^(2+U)·exp(R²M/2). Take R² = min(1, j/M) and use m ≤ M ≤ Um. For j ≤ m, E_j increases with j. All E_j are at most E := n²(3U)^m.

**(4.2)** If E_j|e_i| + E_i|e_j| < s, then p_j e_i − p_i e_j = s(p_i q_j − p_j q_i) shows that the integer p_i q_j − p_j q_i is 0. If also e_i, e_j ≠ 0, the integer vectors (p_i,q_i) and (p_j,q_j) are nonzero and parallel. Being parallel is transitive for nonzero vectors. If (p_j,q_j) is parallel to (p_i,q_i) and e_i ≠ 0, then |e_j| ≤ E_j|e_i|, because e_j/e_i equals p_j/p_i or q_j/q_i with a nonzero integer denominator.

**(4.3) Regime L.** The condition of (4.2) holds whenever J₀ < i < j ≤ 31i, i ≤ 62J₀, j ≤ k.

*Proof.* Up to sign, e_i = T_i + l·T_(i−1), where the T's are the elementary symmetric functions of the z's. Jensen's formula for G on |w| = R, R² = i₀/M, gives Σ_{i≤i₀} ln⁺|z_i| ≤ i₀/2 + U + 5 + (i₀/2)ln(M/i₀) ≤ i₀(ln U + C). Here the Perron root costs only a constant, since ln(1+2RD) − ln⁺(Rl) ≤ ln 3 by l ≥ D. A product of i or i−1 different z's has at least i−1−i₀ factors of index > i₀. As m/i ≤ κU, this gives |e_i| ≤ 2l(CU)^(1.005i)·Y^(−0.98i). The same bound holds for j, and it decreases with the index. Also E_j ≤ n²(3κU²)^(j/2) ≤ n²(CU)^(31i). So E_j|e_i| + E_i|e_j| ≤ 8l·n²·(CU)^(32.005i)·U^(−32.34i). This is less than l/(4Un) ≤ s, because i ≥ J₀ ≥ n^(1/12). ∎

**(4.4) Regime S.** The condition holds for i = k and every j with J₀ < j < k: |e_j| ≤ 2l·2^m·n^(−(j−1)/4), and 4E·l·2^(m+1)·n^(−J₀/4) < l/(4Un), because J₀ ≥ U⁵/κ and J₀·ln n/8 ≥ 2m·ln(6U).

**(4.5) Both regimes.** Let N₁ be the number of i with |z_i| > n^(−1/2), and J\* = N₁ + ⌈20Um/ln n⌉ + 20. The condition holds for i = k and every j with J\* < j < k: Jensen on |w| = 1 gives Σln⁺|z_i| ≤ Um, so |e_j| ≤ 2l·2^m·e^(Um)·n^(−(j−1−N₁)/2), and that power of n is at most n^(−9.5)·e^(−10Um). (If k ≤ J\* there is nothing to say; in Section 7, J\* < m/2.)

## 5. Growth

For X > 0 put t_i = X|z_i|, S = (1+Xl)·∏(1+t_i²)^(1/2), Φ(X) = Σ min(1, t_i²). Φ is continuous and increases from 0 to m.

**(5.1)** If Xr ≤ 1/4 then |G(−X)| ≥ S·exp(−2Xrm), because |1+Xz_i|² ≥ 1+t_i²−2Xr ≥ (1+t_i²)exp(−4Xr).

**(5.2)** For g > 0 and |w| = gX: |G(w)| ≤ (1+gXl)·exp(2gXrm + Σu_g(t_i)), where u_g(t) = g²t²/2 if gt ≤ 1 and u_g(t) = ln(1+gt) if gt > 1. Here ln|1−c| ≤ −Re c + |c|²/2 is used for the i with gt_i ≤ 1. This set is closed under conjugation, so its z_i have a real sum, of size at most Σ|a_i| ≤ 2mr.

With h(t) = ½ln(1+t²) and μ(t) = min(1,t²):

- u₂ − h ≤ 2.33μ, u₁ − h ≤ 0.35μ, h − u_(1/3) ≥ 0.29μ, h − ln⁺t ≤ 0.5μ;
- u_g(t) − ln⁺t ≤ g²/2 for g ≤ 1/2.

**Lemma 5 (gap lemma).** Let j₁ ≥ 12 be an integer, Φ(X) = 8j₁, Xrm ≤ 0.05Φ(X) and Xr ≤ 1/4. Then there is j with j₁ < j < 31j₁ and |e_j|X^j ≥ S·exp(−0.1Φ)/(62j₁).

*Proof.* Cauchy's estimate on |w| = X/3 and (5.2) give Σ_{j≤j₁}|e_j|X^j ≤ 1.5·3^(j₁)·S·exp(−0.29Φ+Φ/30). Cauchy's estimate on |w| = 2X gives Σ_{j≥31j₁}|e_j|X^j ≤ 4·2^(−31j₁)·S·exp(2.33Φ+0.2Φ). By (5.1), |G(−X)| ≥ S·exp(−0.1Φ). As Φ = 8j₁ and j₁ ≥ 12, each of the two sums is at most ¼S·exp(−0.1Φ): per j₁ the exponents leave a margin of more than 0.15 and 0.44, against ln 6 and ln 16 in total. So the terms with j₁ < j < 31j₁ add up to at least ½S·exp(−0.1Φ). ∎

Put R = 0.4J₀/(rm).

## 6. Case A: Φ(R) ≥ 500J₀

For X ≤ R we have Xrm ≤ 0.4J₀ and Xr < 1/4. So for every integer j₁ with J₀ ≤ j₁ < 62J₀, Lemma 5 applies at the X with Φ(X) = 8j₁: it satisfies X ≤ R because 8j₁ < 500J₀, and 0.4J₀ ≤ 0.05·8j₁.

Fix X with Φ(X) = 8J₀. Lemma 5 with j₁ = J₀ gives j in (J₀, 31J₀) with |e_j|X^j ≥ S·e^(−0.8J₀)/(62J₀).

**There is c with c−j ≥ 31J₀, e_c ≠ 0 and |e_j| ≤ E_j|e_c|.** In regime S take c = k, by (4.4); k − j ≥ 31J₀ because m ≥ 62J₀. In regime L start with c_1 = j. While c_i < 62J₀, let c_(i+1) be the next index with e ≠ 0. By Lemma 5 with j₁ = c_i (at its own X) it is less than 31c_i, and by (4.3) the vectors of c_i and c_(i+1) are parallel. Stop at the first c_i ≥ 62J₀ and take it as c.

By (5.2) with g = 1 and Cauchy's estimate, |e_c|X^c ≤ S·exp(0.35Φ+2Xrm) ≤ S·e^(3.6J₀). So X^(c−j) ≤ 62J₀·e^(4.4J₀)·E_j. As E_j ≤ n²(3κU²)^(31J₀/2) and c−j ≥ 31J₀, either X < 1 or X ≤ C·n^(2/(31J₀))·U. This is at most CU in regime L and at most CU·n^(1/100) in regime S.

On the other hand, in regime L 8J₀ = Φ(X) ≤ i₀ + mX²/Y², so X ≥ Y(7J₀/m)^(1/2) ≥ cU^32.5. In regime S the same holds with i₀ = 0 and Y = n^(1/4), so X ≥ c·n^(1/4)·U^(−1/2). Contradiction in both regimes.

## 7. Case B: Φ(R) < 500J₀

Take X = R. As r ≤ U/n and J₀/m ≥ 1/(κU), X ≥ cn/U². At most 500J₀ ≤ m/(2U) of the t_i exceed 1. Let T = ∏max(1,t_i).

**Lower bound.** For complex c, the mean of (1+cos φ)·ln|1−ce^(iφ)| over φ is −Re(c)/2 if |c| ≤ 1 and ln|c| − Re(c)/(2|c|²) if |c| > 1. Apply this to all factors of G. As a_i > −r, the maximum of ln|G| on |w| = X is at least

ln(1+Xl) − 2 + ln T − (X/2)Σa_i − (Xr/2)·m/(2U) ≥ ln(1+Xl) − 2 + ln T + g, where g := Xrm/(4U) ≥ m/(10κU²),

by (1d).

**Low terms, j ≤ J\*.** Use Cauchy's estimate on |w| = vX, v = U^(−3), and (5.2). For the N₁ indices with |z_i| > n^(−1/2), t_i ≥ n^(1/3), so u_v(t_i) ≤ ln t_i − ln(1/v) + n^(−1/4). For the others u_v(t_i) ≤ ln⁺t_i + v²/2. So the sum of these |e_j|X^j is at most

2(1+Xl)·T·exp( (J\*−N₁)·3ln U + 0.8J₀U^(−3) + m·n^(−1/4) + m·U^(−6) )

As (J\*−N₁)·3ln U ≤ 60U·ln U·m/ln n + 63ln U, all terms in the exponent are o(g). So the sum is at most (1+Xl)·T·e^(g/2).

**High terms, j ≥ m/2.** Cauchy's estimate on |w| = 2X gives at most 4·2^(−m/2)·(1+Xl)·T·exp(2.83Φ+CJ₀) ≤ (1+Xl)·T, as Φ < 500J₀ ≤ m/(2U).

What is left is shared by at most m terms, and g is much larger than ln m because m ≥ U⁶. So some j in (J\*, m/2) has |e_j|X^j ≥ (1+Xl)·T. By (4.5), |e_j| ≤ E|e_k|, and |e_k|X^k = Xl·∏t_i ≤ (1+Xl)·T. So X^(k−j) ≤ E, and X ≤ E^(2/m) ≤ 9U²n^(4/m) ≤ n^(1/2). This contradicts X ≥ cn/U². ∎

## Remarks

- The exponent 1/69 is not optimized. It comes from the ratio 31 in Lemma 5.
- The double logarithm comes from the bands K → ρK² in Lemma 4. This method cannot give n/log n without a new idea there.
- The true order of q\*(n) is open.
