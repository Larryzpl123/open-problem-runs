# An explicit upper bound for the CTLN threshold: q\*(n) ≤ n/(ln ln n)^β for every β < 1/2

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 1 January 2027. A second run of Claude re-derived it and found no gap. It is not in Lean, and no mathematician has read it. The proof works for all large n, and no explicit starting point is computed. Section 8 treats networks that stay stable under a tiny change of δ; there the order is exactly n/ln ln n. The file replaces earlier versions with the exponents 1/69 (31 December 2026) and 1/3.**

**Theorem.** Let β < 1/2. Then q\*(n) ≤ n/(ln ln n)^β for all n ≥ n₁(β).

q\*(n) = o(n) was proved first by bigdog69-lab (Left to Solve PR 387934, in Lean), without a stated rate. The facts of Section 1 and the determinant idea of Section 2 come from there. The rest is new here as far as we know. Compared with the version of 31 December 2026, the growth estimate (5.2) is sharper and gives a gap lemma with ratio 1+θ instead of 31. Compared with the version with the exponent 1/3, only the eigenvalues above n^(−1/100) are counted in (4.3).

The definition of q\*(n) is in `nlogn_bound.md`. J is the all-ones matrix and 1 the all-ones vector. C, c > 0 are constants that may change from line to line and depend only on θ (Section 1). "n large" is assumed throughout.

## 1. Setup

Fix θ ∈ (0,1/4] with β(2+6θ) < 1, and put U = (ln ln n)^β. Suppose a non-clique network on n neurons has a stable fixed point with all neurons active and q ≥ n/U. We derive a contradiction.

Write its matrix as A = (δ+ε)(N + rI + sJ), with r = ε/(δ+ε) < 1 and s = (1−ε)/(δ+ε), so q = δ(1−ε)/ε. Let B = N + sJ, D = ns, and M the number of ones of N. If row v of N is zero, so is column v: if N_uv = 1, comparing equations u and v of Ax = 1 gives r x_v ≥ r x_u + x_v, which is impossible as r < 1. So N lives on h vertices with nonzero rows, and M ≥ h.

Let l be the Perron root of B, and let z_1, …, z_m be its other nonzero eigenvalues with |z_1| ≥ |z_2| ≥ …, a_i = Re z_i. Stability gives a_i > −r. Let

G(w) = det(1−wB) = (1−lw)·∏(1−z_i w) = Σ_{j≤k} e_j w^j, k = m+1.

Its degree is at most h+1, so m ≤ h ≤ M.

- (1a) nr(D+nr) = n²ε/(δ+ε)² ≤ UD. So r ≤ U/n.
- (1b) The trace gives Σa_i = D−l, and l ≥ D. So l−D ≤ mr, and Σ|a_i| ≤ 2mr ≤ 2U. Hence l ≤ D+nr, and rl/s ≤ U by (1a).
- (1c) Every nonzero row of N has a one in a column whose row is nonzero, so N has a cycle and l ≥ 1. Also l ≤ 4UD: if nr ≤ D then l ≤ 2D; if not, 1 ≤ l ≤ 2nr, so nr ≥ 1/2, and (1a) gives nr ≤ 2UD. So s ≥ l/(4Un).
- (1d) Let y > 0 be the Perron vector. Then y ≥ s(1ᵀy)/l, so (l−D)1ᵀy = 1ᵀNy ≥ sM(1ᵀy)/l. Hence l−D ≥ sM/l, and M ≤ (l/s)mr ≤ Um. Also −Σa_i = l−D ≥ sM/l ≥ rM/U.

## 2. A determinant bound

Let deg(i) be the row sum plus the column sum of N at i, and band(K,V) the sum of deg(i) over K < deg(i) ≤ V.

**Lemma 1.** Let v ∈ {0, 1/n}, K ≥ 1, 0 < η < 1, x > 0, x²K² ≤ η and V ≥ ln(1/η)/(2ηx²). Then ln|det(1−xN+vJ)| ≤ 21 + 2x²·band(K,V) + 12ηx²M.

*Proof.* Put a = ηx², w_i = exp(−a·deg(i)) if deg(i) > V and w_i = 1 otherwise, W = diag(w), T = WNW. Then det(1−xN+vJ) = det(W)^(−2)·det(W² − xT + v ww'), and det(W)^(−2) ≤ exp(4aM). Let N₀ be N restricted to vertices of degree ≤ K, with strictly lower and upper parts L and R₀. The product (1+xL)(1+xR₀) = 1 + xN₀ + x²LR₀ has determinant 1. Multiplying by it from the left gives W² + R with

R = −x(T−N₀) − x²(N₀T − LR₀) − x³LR₀T + v(1+xN₀+x²LR₀)ww'.

Entrywise 0 ≤ N₀ ≤ T and LR₀ ≤ N₀² ≤ N₀T, so the first three terms have diagonal ≤ 0. The trace of W² times the last term is at most 1+xK+x²K² ≤ 3. The norms of N₀ and LR₀ are at most K and K², the squares of the entries of T add up to at most M, and x²K² ≤ η. So ‖R‖² ≤ 4(x²τ + 2ηx²M + 9), where ‖·‖ is the Frobenius norm and τ = ‖T−N₀‖². Arcs that touch a vertex of degree > V contribute at most 2M·exp(−2aV) ≤ 2ηM to τ, the others at most band(K,V). By Hadamard and AM–GM, ln|det(W²+R)| ≤ (‖W²+R‖²−n)/2 ≤ (6+‖R‖²)/2. Adding 4aM gives the claim. ∎

F(v) = det(1−xN+vJ) is affine in v, so G(x) = F(−xs) = (1+xD)F(0) − xD·F(1/n). Hence |G(x)| ≤ (1+2xD)·exp(bound of Lemma 1).

## 3. Few arcs, and m is large

**Lemma 2.** If M < n^(1/10), then |z_i| ≤ n^(−1/4) for all i.

*Proof.* Σ|z_i|² = 2Σa_i² − (tr B² − l²), and tr B² = tr N² + 2sM + D² ≥ 2sM + D². So Σ|z_i|² ≤ 8m²r² + (l−D)(l+D) − 2sM. The first term is tiny. If l < 2M, then (l−D)(l+D) ≤ 4mrM is tiny. If l ≥ 2M, then 1/s = 1ᵀ(l−N)^(−1)1 gives l−D = s(M/l+Q) with Q = Σ_{j≥2} 1ᵀN^j1/l^j ≤ 2M²/l², since 1ᵀN^j1 ≤ M^j. So (l−D)(l+D) − 2sM ≤ 2slQ ≤ 4sM²/l ≤ 4M²/n, as D ≤ l. In all cases Σ|z_i|² ≤ n^(−1/2). ∎

**Lemma 3.** m ≥ U⁶.

*Proof.* Suppose m < U⁶. Then h ≤ M ≤ U⁷ < n^(1/10), and all |z_i| ≤ n^(−1/4). Let p(w) = det(1−wN), of degree g ≥ 1 because N has a cycle. Then 1ᵀadj(1−wN)1 = (n−h)p(w) + u(w), where the coefficients of u are at most h·h!. So the coefficient of w^(g+1) in G = p − sw·1ᵀadj(1−wN)1 has size at least s(n−h) − s·h·h!. But G = (1−lw)T(w), and the coefficients of T of index ≥ 1 are at most 2^m n^(−1/4), so that coefficient is at most 2^m n^(−1/4)(1+l). As sn = D ≥ l−mr ≥ l/2 and s ≤ l/n, this gives (l/2)(1−h/n) ≤ l·h·h!/n + 2^(m+1) n^(−1/4) l. That is false for large n. ∎

Put ς = θ/3, and let κ and then κ₂ be large constants depending on θ. Let m′ be the number of i with |z_i| > n^(−1/100). Three regimes:

- **regime S:** M < n^(1/10). Here all |z_i| ≤ n^(−1/4). Put J₀ = ⌈M/(κU)⌉, i₀ = 0, Y = n^(1/4).
- **regime L1:** M ≥ n^(1/10) and m′ ≥ ςM/(κU). Put J₀ = ⌈m′/κ⌉, V = M/m′ and Y = κ₂V^(1/2+3θ), i₀ = ⌊ςJ₀⌋. Here 1 ≤ V ≤ κU/ς, since m′ ≤ m ≤ M.
- **regime L2:** M ≥ n^(1/10) and m′ < ςM/(κU). Put J₀ = ⌈M/(κU)⌉, Y = n^(1/100), i₀ = ⌊ςJ₀⌋.

In the regimes S and L2 we have m/(κU) ≤ J₀ ≤ m/κ+1, as m ≤ M ≤ Um. In L1 and L2 J₀ ≥ n^(1/12) and m/J₀ ≤ CU.

**Lemma 4.** In all regimes |z_i| ≤ 1/Y for i > i₀.

*Proof.* In S this is Lemma 2. In L2 the integer m′ is less than ςM/(κU) ≤ ςJ₀, so m′ ≤ i₀, and the claim is the definition of m′. Let L1 hold.

Put b = ςJ₀/(50Y²), η = min(b/(24M), 1/(64U²)), ρ = 8η^(−3), K_0 = 1, K_(i+1) = ρK_i². Here η ≥ U^(−C). The bands (K_i, K_(i+1)] are disjoint and have total at most 2M, so one of the first ⌈2M/b⌉ has mass at most b. Take its K. Let ω = √η/K; put x = ω if ωl ≥ 2 and x = ω/4 otherwise. As D ≤ l, (1+2xD)/|1−xl| ≤ 5. V′ = ρK² is allowed as V in Lemma 1, since x ≥ ω/4. So ln|∏(1−xz_i)| ≤ ln 5 + 21 + 2.5x²b.

As x ≤ √η ≤ 1/(8U), x|a_i| ≤ 1/4, so 1+x²|z_i|² ≤ |1−xz_i|²·exp(4x|a_i|), and Σ ln(1+x²|z_i|²) ≤ 47 + 5x²b.

The number of bands is at most 2M/b + 1 ≤ C·(M/J₀)·Y² ≤ C·V^(2+6θ) ≤ C·U^(2+6θ) ≤ (1/2)ln ln n. So K ≤ ρ^(2^((ln ln n)/2)) = n^(o(1)), while b ≥ n^(1/13). So x²b ≥ 47, and the sum is at most 6x²b. Each |z_i| ≥ 1/Y contributes at least x²/(2Y²). So there are at most 12Y²b < ςJ₀/2 of them. ∎

## 4. Coefficients

Write e_j = p_j − s·q_j with integers p_j, q_j.

**(4.1)** |p_j|, |q_j| ≤ E_j := n²(3M/j)^(j/2) for 1 ≤ j ≤ k. Indeed, by Hadamard, on |w| = R ≤ 1 we have |det(1−wN)| ≤ exp(R²M/2) and |1ᵀadj(1−wN)1| = n|det(1−wN+J/n) − det(1−wN)| ≤ 2n·e^(2+U)·exp(R²M/2). Take R² = min(1, j/M). All E_j are at most E := n²(3U)^m, as m ≤ M ≤ Um. For J₀ ≤ j we have E_j ≤ n²(3M/J₀)^(j/2).

**(4.2)** If E_j|e_i| + E_i|e_j| < s, then p_j e_i − p_i e_j = s(p_i q_j − p_j q_i) shows that the integer p_i q_j − p_j q_i is 0. If also e_i, e_j ≠ 0, the integer vectors (p_i,q_i) and (p_j,q_j) are nonzero and parallel. Being parallel is transitive for nonzero vectors. If (p_j,q_j) is parallel to (p_i,q_i) and e_i ≠ 0, then |e_j| ≤ E_j|e_i|, because e_j/e_i equals p_j/p_i or q_j/q_i with a nonzero integer denominator.

**(4.3) Regimes L1, L2.** The condition of (4.2) holds whenever J₀ ≤ i < j ≤ (1+4θ)i, i ≤ 22J₀, j ≤ k.

*Proof.* Jensen's formula for G on |w| = R₁, R₁² = i₀/M, gives Σ_{i≤i₀} ln⁺|z_i| ≤ i₀/2 + U + 5 + (i₀/2)ln(M/i₀). Here the Perron root costs only a constant, since ln(1+2R₁D) − ln⁺(R₁l) ≤ ln 3 by l ≥ D. Put m₁ := m′ in L1 and m₁ := m in L2. Let J₀ ≤ j ≤ 44J₀, and use Cauchy's estimate and (5.2) below on |w| = R := Y(j/m₁)^(1/2). As 44J₀ ≤ m₁ for κ large, R ≤ Y. As rm ≤ U, the factor exp(2Rrm) is at most exp(2YU). To Σ½ln(1+R²|z_i|²) the z_i with i > i₀ contribute at most m₁R²/(2Y²) = j/2, and in L1 in addition the z_i with |z_i| ≤ n^(−1/100) contribute at most mR²n^(−1/50)/2 = (m/m₁)·Y²n^(−1/50)·j/2 ≤ j/100, since m/m₁ and Y are at most U^C. The others contribute at most Σ_{i≤i₀}(ln⁺|z_i| + ½ln(1+R²)) ≤ U + 5 + i₀(½ln(M/i₀) + ln Y + 2), and i₀ ≤ ςj. With P := 2Y·e^(3YU+5),

|e_j| ≤ P·l·e^(3j)·((M/i₀)^(1/2)·Y)^(ςj)·(m₁/(jY²))^(j/2) ≤ P·l·Q^j, Q := e³·((M/i₀)^(1/2)·Y)^ς·(m₁/J₀)^(1/2)·Y^(−1).

*L1.* Here M/i₀ ≤ C_κV and m₁/J₀ ≤ κ. So Q ≤ C_κ·V^(ς/2)·Y^(ς−1), and Q < 1. Moreover E_i, E_j ≤ n²(3κV)^((1+4θ)i/2). So E_j|e_i| + E_i|e_j| ≤ 2n²·P·l·(C_κ·V^(1/2+2θ+ς/2)·Y^(ς−1))^i. With Y = κ₂V^(1/2+3θ) the exponent of V is −θ + ς(1+3θ) < 0, and the constant is C_κκ₂^(ς−1) ≤ 1/e. So the sum is at most 2n²·P·l·e^(−i).
*L2.* Here M/i₀, m₁/J₀, M/J₀ ≤ CU and Y = n^(1/100), so the sum is at most 2n²·P·l·(U^C·Y^(ς−1))^i ≤ 2n²·P·l·e^(−i).

In both cases i ≥ J₀ ≥ n^(1/12), while ln P ≤ 4YU+C ≤ n^(1/50). So the sum is less than l/(4Un) ≤ s. ∎

**(4.4) Regime S.** The condition holds for i = k and every j with J₀ < j < k: |e_j| ≤ 2l·2^m·n^(−(j−1)/4), and 4E·l·2^(m+1)·n^(−J₀/4) < l/(4Un), because J₀ ≥ U⁵/κ and J₀·ln n/8 ≥ 2m·ln(6U).

**(4.5) All regimes.** Let N₁ be the number of i with |z_i| > n^(−1/2), and J\* = N₁ + ⌈20Um/ln n⌉ + 20. The condition holds for i = k and every j with J\* < j < k: Jensen on |w| = 1 gives Σln⁺|z_i| ≤ Um, so |e_j| ≤ 2l·2^m·e^(Um)·n^(−(j−1−N₁)/2), and that power of n is at most n^(−9.5)·e^(−10Um). (If k ≤ J\* there is nothing to say; in Section 7, J\* < m/2.)

## 5. Growth

For X > 0 put t_i = X|z_i|, S = (1+Xl)·∏(1+t_i²)^(1/2), A(X) = Σ t_i²/(1+t_i²). A is continuous and increases from 0 to m, and A(e^v X) ≤ e^(2v)A(X) for v ≥ 0.

**(5.1)** If Xr ≤ 1/4 then |G(−X)| ≥ S·exp(−2Xrm), because |1+Xz_i|² ≥ 1+t_i²−2Xr ≥ (1+t_i²)exp(−4Xr).

**(5.2)** For g > 0 and |w| = gX: |G(w)| ≤ (1+gXl)·∏(1+g²t_i²)^(1/2)·exp(2gXrm). Indeed for a conjugate pair |1−2a_iw+|z_i|²w²| ≤ 1+g²t_i²+2gX|a_i| ≤ (1+g²t_i²)·exp(2gX|a_i|), for a real z_i |1−z_iw| ≤ exp(gX|a_i|), and Σ|a_i| ≤ 2mr.

**Lemma 5 (gap lemma).** There is A_θ such that the following holds. Let A = A(X) ≥ A_θ, Xrm ≤ θ²A/100 and Xr ≤ 1/4. Then there is an integer j with (1−θ)A < j < (1+θ)A and |e_j|X^j ≥ S·exp(−θ²A/50)/(4θA+2).

*Proof.* Let H(X) = ½Σln(1+t_i²), so dH/d ln X = A(X).

*Low terms.* Let u = θ/2. Then H(X)−H(e^(−u)X) = ∫₀^u A(e^(−v)X)dv ≥ A·∫₀^u e^(−2v)dv ≥ A(u−u²). Cauchy's estimate on |w| = e^(−u)X and (5.2) give

Σ_{j≤(1−θ)A} |e_j|X^j ≤ (C/θ)·S·exp(u(1−θ)A − A(u−u²) + θ²A/50) = (C/θ)·S·exp(−θ²A/4+θ²A/50).

*High terms.* Let u = θ/3 ≤ 1/12. Then H(e^uX)−H(X) ≤ A(e^(2u)−1)/2 ≤ A(u+1.1u²), and in the same way

Σ_{j≥(1+θ)A} |e_j|X^j ≤ (C/θ)·S·exp(A(u+1.1u²) − u(1+θ)A + 0.022θ²A) ≤ (C/θ)·S·exp(−0.18θ²A).

For A ≥ A_θ each sum is at most ¼S·exp(−θ²A/50). By (5.1) |G(−X)| ≥ S·exp(−θ²A/50). So the other terms, at most 2θA+1 of them, add up to at least half of this. ∎

Put R = θ²J₀/(100rm).

## 6. Case A: A(R) ≥ 22J₀

In regime L1 this case always holds: R = θ²J₀/(100rm) ≥ cn/U^C ≥ n^(1/100), and A(n^(1/100)) ≥ m′/2 ≥ 22J₀, as κ is large.

For X ≤ R we have Xrm ≤ θ²J₀/100 and Xr ≤ J₀/m ≤ 1/4. So for every A in [J₀, 22J₀] Lemma 5 applies at the X with A(X) = A.

Fix X with A(X) = 2J₀. Lemma 5 gives j in (J₀, 3J₀) with |e_j|X^j ≥ S·e^(−J₀).

**There is c with c ≥ 11J₀, e_c ≠ 0 and |e_j| ≤ E_j|e_c|.** In regime S take c = k, by (4.4); k ≥ m ≥ 11J₀. In regimes L1, L2 start with c_1 = j. While c_i < 11J₀, let c_(i+1) be the next index with e ≠ 0. Lemma 5 with A = (1+2θ)c_i (at its own X; A ≤ 22J₀) gives an index with e ≠ 0 between (1−θ)(1+2θ)c_i > c_i and (1+θ)(1+2θ)c_i ≤ (1+4θ)c_i. So c_(i+1) ≤ (1+4θ)c_i, and by (4.3) the vectors of c_i and c_(i+1) are parallel. Stop at the first c_i ≥ 11J₀ and take it as c.

By (5.2) with g = 1 and Cauchy's estimate, |e_c|X^c ≤ S·e^(J₀). So X^(c−j) ≤ e^(2J₀)·E_j ≤ n²·e^(2J₀)·(3M/J₀)^(3J₀/2). As c−j ≥ 8J₀, either X < 1 or X ≤ C·n^(1/(4J₀))·(M/J₀)^(3/16) with C absolute.

On the other hand let i₀, Y be as in Lemma 4.
*L1.* If X ≤ n^(1/200), then 2J₀ = A(X) ≤ i₀ + m′X²/Y² + mX²n^(−1/50) ≤ i₀ + m′X²/Y² + J₀/2, so X² ≥ Y²J₀/(2m′) ≥ Y²/(2κ), i.e. X ≥ κ₂V^(1/2)/(2κ)^(1/2). But X ≤ 2C(M/J₀)^(3/16) ≤ 2C(κV)^(3/16). This is a contradiction, as κ₂ is large. (If X > n^(1/200), it contradicts the last bound at once.)
*S and L2.* 2J₀ = A(X) ≤ i₀ + mX²/Y², so X ≥ Y(J₀/m)^(1/2) ≥ cYU^(−1/2). But X ≤ C·n^(1/(4J₀))·(CU)^(3/16). In L2 Y = n^(1/100) and J₀ ≥ n^(1/12); in S Y = n^(1/4) and J₀ ≥ U⁵/κ. Contradiction.

## 7. Case B: A(R) < 22J₀ (only regimes S and L2)

Take X = R. As r ≤ U/n and J₀/m ≥ 1/(κU), X ≥ cn/U². Each t_i > 1 contributes at least 1/2 to A, so at most 44J₀ of the t_i exceed 1, and 44J₀ ≤ min(M/(2U), m/10) for κ large. Let T = ∏max(1,t_i).

**Lower bound.** For complex c, the mean of (1+cos φ)·ln|1−ce^(iφ)| over φ is −Re(c)/2 if |c| ≤ 1 and ln|c| − Re(c)/(2|c|²) if |c| > 1. Apply this to all factors of G. As a_i > −r, the maximum of ln|G| on |w| = X is at least

ln(1+Xl) − 2 + ln T − (X/2)Σa_i − (Xr/2)·M/(2U) ≥ ln(1+Xl) − 2 + ln T + g, where g := XrM/(4U) ≥ cJ₀/U ≥ cm/U²,

by (1d).

**Low terms, j ≤ J\*.** Use Cauchy's estimate on |w| = vX, v = U^(−3), and (5.2). For the N₁ indices with |z_i| > n^(−1/2), t_i ≥ n^(1/3), so ½ln(1+v²t_i²) ≤ ln t_i − ln(1/v) + n^(−1/4). For the others ½ln(1+v²t_i²) ≤ ln⁺t_i + v²/2. So the sum of these |e_j|X^j is at most

2(1+Xl)·T·exp( (J\*−N₁)·3ln U + J₀U^(−3) + m·n^(−1/4) + m·U^(−6) ).

As (J\*−N₁)·3ln U ≤ 60U·ln U·m/ln n + 63ln U, all terms in the exponent are o(g) (for J₀U^(−3) use g ≥ cJ₀/U). So the sum is at most (1+Xl)·T·e^(g/2).

**High terms, j ≥ m/2.** ½ln(1+4t²) ≤ ln⁺t + 4t²/(1+t²). So Cauchy's estimate on |w| = 2X gives at most 4·2^(−m/2)·(1+Xl)·T·exp(4A(X)+J₀) ≤ (1+Xl)·T, as A(X) < 22J₀ and κ is large.

What is left is shared by at most m terms, and g is much larger than ln m because m ≥ U⁶. So some j in (J\*, m/2) has |e_j|X^j ≥ (1+Xl)·T. (N₁ ≤ 44J₀ ≤ m/10, so J\* < m/2.) By (4.5), |e_j| ≤ E|e_k|, and |e_k|X^k = Xl·∏t_i ≤ (1+Xl)·T. So X^(k−j) ≤ E, and X ≤ E^(2/m) ≤ 9U²n^(4/m) ≤ n^(1/2). This contradicts X ≥ cn/U². ∎

## 8. Robust networks: the order n/ln ln n

Put Δ_n := exp(−n^(1/100)). Call a stable fixed point with all neurons active, at the parameters (ε,δ), *robust* if the same network has such a fixed point at (ε,δ′) for every δ′ in [δ, δ+Δ_n]. This is a very weak demand: Δ_n is smaller than every power of 1/n. As in the definition of q\*(n), the network has to be nondegenerate at (ε,δ); at the other δ′ this is not required. Let q_rob(n) be the supremum of q over the robust fixed points of non-clique networks on n neurons. So q_rob(n) ≤ q\*(n).

**Theorem 2.** There are absolute constants C, n₁ with q_rob(n) ≤ C·n/ln ln n for all n ≥ n₁.

**Theorem 3.** There is a constant c > 0 with q_rob(n) ≥ c·n/ln ln n for all large n.

So q_rob(n) has exactly the order n/ln ln n. (An earlier version of Theorem 3 had n/(ln ln n)^(1+χ) for every χ > 0, with the networks of `lnln1_lower_bound.md`.) This does not settle q\*(n): a network with q > C·n/ln ln n is not excluded, but its fixed point would have to disappear or become unstable somewhere in [δ, δ+Δ_n].

*Proof of Theorem 2.* In this section U := c₀ ln ln n with c₀ = 1/60, in place of the U of Section 1. Suppose there is a robust fixed point with q ≥ n/U. For δ′ ≥ δ we have q′ = δ′(1−ε)/ε ≥ q, so Sections 1, 2, 5 and Lemmas 2, 3 hold at every δ′ in the interval, because they only use that U is less than every power of ln n.

*M < n^(1/10).* This is regime S. Its proof in Sections 4, 6, 7 uses no bands, only that U is less than every power of ln n (take θ = 1/4). So it gives a contradiction.

*M ≥ n^(1/10).* Let δ′ run through [δ+Δ_n/2, δ+Δ_n] and put s′ = (1−ε)/(δ′+ε). Then s′ ≤ 2/Δ_n, and s′ ≥ l′/(4Un) ≥ 1/n² by (1c). As |ds′/dδ′| = (1−ε)/(δ′+ε)² = s′²/(1−ε) ≥ n^(−4), s′ runs through an interval of length ≥ Δ_nn^(−4)/2. So there is a δ′ for which s′ = a/b is rational with b ≤ 4n⁴/Δ_n. Take this δ′ and write s, r, l, z_i, D for its data. The polynomial

b·det(λ−N−sJ) = b·det(λ−N) − a·1ᵀadj(λ−N)1

has integer coefficients and the leading coefficient b. Its nonzero roots are l, z_1, …, z_m. So l·∏|z_i| = |last nonzero coefficient|/b ≥ 1/b. As l ≤ 4UD = 4Uns ≤ n²/Δ_n, we get

(8.1) Σ_i ln|z_i| ≥ −ln b − ln l ≥ −3n^(1/100).

By (1d) m ≥ M/U ≥ n^(1/11). Repeat the proof of Lemma 4 with b₀ := m/7, η := min(b₀/(24M), 1/(64U²)), ρ = 8η^(−3), K_0 = 1, K_(i+1) = ρK_i². The bands (K_i, K_(i+1)] are disjoint with total mass ≤ 2M. So one of the first ⌈2M/b₀⌉ has mass ≤ b₀. Their number is at most 2M/b₀+1 ≤ 14U+1 ≤ (1/2) ln ln n. η ≥ c/U², so K ≤ ρ^(2^((1/2)ln ln n)) ≤ exp(C·ln U·√(ln n)) = n^(o(1)). With x as there, x ≥ n^(−o(1)) and

Σ_i ln(1+x²|z_i|²) ≤ 47+5x²b₀ ≤ 6x²b₀ = (6/7)·x²m.

On the other hand t ↦ ln(1+e^t) is convex and increasing, so by (8.1)

Σ_i ln(1+x²|z_i|²) ≥ m·ln(1+x²·exp(−6n^(1/100)/m)) ≥ 0.95·x²m,

as x → 0 and m ≥ n^(1/11). Contradiction. ∎

*Proof of Theorem 3.* Let N, t be as in `lnln_lower_bound.md`, L ≍ ln ln n. N is one fixed 0/1 matrix. The strengths in it have been rounded and repaired once (Lemma R there), and changing δ changes only the numbers r and s in N+rI+sJ, never N. So Lemma R is not needed again at other δ′. Put W := span{N^j1}, d := dim W = O(L) (see the remark after Theorem 4). (The repair cells are ordinary cells of the classes S_{f,m}: their neurons have the same numbers of arcs and the same numbers of two-step paths into each class as the others. So they do not make W larger.) On the quotient by W the matrix N+sJ acts as N for every s. In particular the eigenvalues of the repaired chains do not depend on s, r or δ. On W write det(λ−N−sJ) = p_W(λ)−s·q_W(λ), with q_W of degree d−1 and leading coefficient n. Condition (S) of the reduction says that the eigenvalues on the quotient and the roots of q_W have real part > −1/t, and by Section 10 of that file the margin is ≥ c/t.
Take s with ln s ≍ n^(1/200), and r with |r−1/t| ≤ Δ_n/t, both generic. Then the network is nondegenerate at (ε,δ): each determinant that must not vanish, also those with a column replaced by 1, is a nonzero polynomial in r and s, because its highest power of r has the coefficient 1. The shift of r from 1/t is absorbed by the margins below, like the change from r to r′. This gives parameters ε, δ with r = ε/(δ+ε), s = (1−ε)/(δ+ε), and δ ≥ 1/(2s) is much larger than Δ_n. For all δ′ in [δ, δ+Δ_n] s′ ≥ s/2 and r′ = (1/t)(1+O(sΔ_n)). One root of p_W−s′q_W is l ≍ ns′. Every other root λ has |λ| ≤ n^C and |q_W(λ)| = |p_W(λ)|/s′ ≤ n^(Cd)/s′. As |q_W(λ)| = n·∏|λ−λ_i|, λ is within (n^(Cd)/s′)^(1/(d−1)) of a root λ_i of q_W. This is smaller than every power of 1/n. So all eigenvalues other than l have real part > −r′, with margin ≥ c/(2t): the fixed point is stable if it is positive.

*Positivity.* With 1/t in place of r the fixed point is a positive multiple of the solution x of (N+1/t)x = 1, whatever s is. The matrix N+r′I+s′J on W has the eigenvalues λ+r′, all of absolute value ≥ c/t, so its determinant there is at least (c/t)^d in absolute value and its inverse is at most (n^C·s′)^(Cd) in norm. From 1/t to r′ the solution changes by a relative amount ≤ (n^C·s)^(Cd)·Δ_n, which is smaller than every power of 1/n, since d·ln(n^C·s) ≪ n^(1/100). The coordinates of x are ≥ n^(−C) times the largest one, by Section 9 of that file. So the fixed point stays positive. ∎

### A variant without robustness

For a network with matrix N (0/1, zero diagonal) let M be its number of ones and

d(N) := dim span{1, N1, N²1, …}.

If the vertices can be divided into p classes such that the number of ones of a row of N inside a class depends only on the class of the row, then d(N) ≤ p.

**Theorem 4.** There are absolute constants C, n₁ such that for n ≥ n₁: if a non-clique network on n neurons with d(N) ≤ M/(2 ln ln n) has a stable fixed point with all neurons active, then q ≤ C·n/ln ln n.

*Why this matters.* The networks of `lnln1_lower_bound.md` and `lnln_lower_bound.md` satisfy the condition: there d(N) = O(ln ln n) and M ≥ n/C. (M is the number of ones here, and the ring size there.) (Their neurons fall into O(L) classes, all neurons of a class have the same number of arcs to nodes and the same number of two-step paths into each class. So the span of the class-constant vectors c, the vectors Nc on the nodes, and the constant on the nodes is invariant under N and contains 1.) The same holds for the other constructions here whose neurons fall into few classes. So with Theorem 4 the largest q that such networks reach lies between c·n/ln ln n and C·n/ln ln n. To do better than C·n/ln ln n, a network would need d(N) > M/(2 ln ln n), that is, a large share of the eigenvalues of N+sJ would have to depend on s. Whether such networks can do better is open.

*Proof.* Again U := c₀ ln ln n with c₀ = 1/60. Suppose q ≥ n/U. Sections 1, 2, 5 hold for this U, and so do Lemmas 2 and 3, because they only use that U is less than every power of ln n.

*M < n^(1/10).* This is regime S. Its proof in Sections 4, 6, 7 uses no bands, only that U is less than every power of ln n. So it gives a contradiction. (Take θ = 1/4.)

*M ≥ n^(1/10).* Let W := span{N^j1}. It is invariant under N, and J maps everything into W. So in a basis adapted to W

det(λ−N−sJ) = P_W(λ)·H(λ), H := characteristic polynomial of N on the quotient space by W.

W is spanned by integer vectors, so the characteristic polynomials of N on W and on the quotient are monic with rational coefficients, and their product det(λ−N) has integer coefficients. By Gauss's lemma H has integer coefficients. H does not depend on s. Its nonzero roots, g in number (with multiplicity), have a product of absolute value ≥ 1, as this is the absolute value of the last nonzero coefficient of H. 

*The Perron root l of B is not a root of H.* All entries of B are positive, so the left eigenvector of l is unique up to a factor and positive. A root of H is an eigenvalue of Nᵀ with an eigenvector ξ that is orthogonal to W. Then ξᵀ1 = 0, so ξᵀB = λξᵀ, and ξ is not positive.

The m+1 nonzero eigenvalues of B are the nonzero roots of P_W and of H, and P_W has degree d(N). So the g nonzero roots of H are among z_1,…,z_m, and with M ≤ Um from (1d)

g ≥ m − d(N) ≥ M/U − M/(2 ln ln n) ≥ M/(2U).

Now repeat the proof of Lemma 4 with b := g/7, η := min(b/(24M), 1/(64U²)), ρ = 8η^(−3), K_0 = 1, K_(i+1) = ρK_i². The bands (K_i, K_(i+1)] are disjoint with total mass ≤ 2M. So one of the first ⌈2M/b⌉ has mass ≤ b. Their number is at most 2M/b+1 ≤ 28U+1 ≤ (1/2) ln ln n. η ≥ c/U², so K ≤ ρ^(2^((1/2)ln ln n)) = exp(O(ln U)·√(ln n)) = n^(o(1)). With x as there, Σ_i ln(1+x²|z_i|²) ≤ 47+5x²b ≤ 6x²b, because x ≥ n^(−o(1)) and b ≥ M/(14U) ≥ n^(1/11).

On the other hand t ↦ ln(1+e^t) is convex and increasing, and the sum of ln(x²|z|²) over the g roots of H is ≥ g ln x². So

Σ_i ln(1+x²|z_i|²) ≥ g·ln(1+x²) ≥ 0.99·g·x² = 6.93·x²b.

Contradiction. ∎

## Remarks

- Where 2 comes from: the number of bands in Lemma 4 is ≍ (M/m′)·Y², and (4.3) needs Y² > M/m′ up to small powers. In the worst case M/m′ ≍ U.
- The true order of q\*(n) is open. Section 8 settles the order for robust networks only.
