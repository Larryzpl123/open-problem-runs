# Networks with q above C·n/ln ln n would have to be tuned

**Status: proofs found and written by Claude (Anthropic) under Larry Zhong's direction, 1 and 2 January 2027. Hand proofs. A second run of Claude checked them and found no gap. Not in Lean. No mathematician has read them.**

`upper_bound.md` proves q\*(n) ≤ n/(ln ln n)^β for every β < 1/2 and large n, and, for networks whose fixed point survives a tiny increase of δ, q ≤ C·n/ln ln n. Here we look at all networks and ask when q ≥ C·n/ln ln n is possible at all. The parameters of a network N are (ε,δ), or equivalently r = ε/(δ+ε) and s = (1−ε)/(δ+ε). For large n:

- for fixed N and ε, δ would have to lie in an exponentially small set (Theorem 5);
- all high coefficients of the characteristic polynomial of N+sJ would have to be exponentially small at the same time (Theorem 6);
- for fixed N and any s, r would have to lie in a set of relative measure n^(−c/ln ln n) (Theorem 7), and for q ≥ n/(ln ln n)^β with β < 1 in a set of measure n^(−1/β+o(1)) (Theorem 9);
- the Perron root l of N+sJ would have to be large: q ≤ C_χ·n·l^(2+χ)/ln ln n for every χ > 0 (Theorem 8);
- if all top coefficients are small because s is near one rational number, then r would have to be much nearer to −ν, ν an eigenvalue of N, than any power of n (Theorem 10).

A consequence: for parameters ε, δ that are fractions with at most about 0.4·n^(1/13) digits in numerator and denominator the exact order is n/ln ln n (Theorem 11).

**This does not bound q\*(n).** Whether such tuned networks exist is open, and the power of ln ln n in q\*(n) is only known to lie between 1/2 and 1.

Notation, Sections 1–8, Theorem 2 and the formulas (1a)–(1d), (4.5) are those of `upper_bound.md`. The formula numbers (1), (2), (3) are local to each proof. In Sections 4–6 L := ln ln n.

## 1. δ has to be tuned

**Theorem 5.** There are absolute constants C, c > 0, n₁ such that for n ≥ n₁, every non-clique network N on n neurons and every ε ∈ (0,1): the set 𝓑 of all δ > 0 for which the network has, at (ε,δ), a stable fixed point with all neurons active and q = δ(1−ε)/ε ≥ C·n/ln ln n has Lebesgue measure at most exp(−c·n^(1/11)). If N has M ones, 𝓑 is empty for M < n^(1/10), and otherwise its measure is at most exp(−c·M/ln ln n).

So for a fixed network and fixed ε, parameters with q above C·n/ln ln n can only occur on an extremely small set of δ. This contains Theorem 2 of `upper_bound.md`, where the fixed point had to survive on a whole interval of length exp(−n^(1/100)). It does not bound q\*(n): the exceptional set may be non-empty, and it depends on N and ε.

*Proof.* Put U := c₀ ln ln n, c₀ = 1/60, C := 1/c₀. Let δ ∈ 𝓑. Then q ≥ n/U, and Sections 1, 2, 5 and Lemmas 2, 3 hold, as in Section 8. If M < n^(1/10), regime S gives a contradiction, so 𝓑 is empty. Let M ≥ n^(1/10). By (1d) m ≥ M/U ≥ n^(1/11).

*A lower bound for the product of the eigenvalues.* Let s = (1−ε)/(δ+ε), and let k = m+1 be the degree of G(w) = det(1−w(N+sJ)). Its highest coefficient is e_k = α_k+sβ_k with integers α_k, β_k that depend only on N, and |e_k| = l·∏|z_i| ≠ 0. Put f_k(δ) := (δ+ε)·e_k = α_k(δ+ε)+β_k(1−ε).
- If α_k = 0, then β_k ≠ 0 and |f_k(δ)| ≥ 1−ε.
- If α_k ≠ 0, then f_k is affine in δ with a slope of absolute value ≥ 1. So |f_k(δ)| > e^(−k/50) outside an interval I_k of length ≤ 2e^(−k/50).

Let δ ∉ I_k. By (1c) l ≤ 4UD = 4Un(1−ε)/(δ+ε). In both cases ∏|z_i| = |f_k(δ)|/((δ+ε)l) ≥ |f_k(δ)|/(4Un(1−ε)) ≥ e^(−k/50)/(4Un). Hence

(1) Σ_i ln|z_i| ≥ −k/50 − ln(4Un) ≥ −m/49.

*Contradiction.* As in the proof of Theorem 2, with b₀ = m/7 there is a light band among at most 2M/b₀+1 ≤ 14U+1 ≤ (1/2)ln ln n bands, so there is x = n^(−o(1)), x → 0, with Σ_i ln(1+x²|z_i|²) ≤ (6/7)x²m. By (1) and convexity of ln(1+e^t) the same sum is ≥ m·ln(1+x²e^(−2/49)) ≥ 0.95·x²m for large n. Contradiction.

So 𝓑 is contained in the union of the intervals I_k over the k with k ≥ M/U+1. Its measure is at most Σ_{k ≥ M/U} 2e^(−k/50) ≤ 200·e^(−M/(50U)) ≤ exp(−c·M/ln ln n). ∎

**Remarks.**
- For the other direction: the networks of `lnln_lower_bound.md` have q ≥ c·n/ln ln n for all δ in an interval (Theorem 3 of `upper_bound.md`).
- For fixed N and ε the intervals I_k are explicit: they are neighbourhoods of the zeros of f_k, δ+ε = −(1−ε)β_k/α_k, and there are at most n of them. So a δ with q > C·n/ln ln n has to be exponentially close to a zero of some f_k. If that zero has δ+ε > 0, it is a value at which the highest coefficient of G vanishes, so N+sJ loses a nonzero eigenvalue there. If it has δ+ε ≤ 0, it is not a parameter of the network.

## 2. All high coefficients have to be small

**Theorem 6.** For every η ∈ (0,1/2] there are c_η > 0 and n_η such that for n ≥ n_η: if a non-clique network on n neurons has, at (ε,δ), a stable fixed point with all neurons active and q ≥ n/(c_η ln ln n), then M ≥ n^(1/10) and **every** coefficient e_j = α_j+sβ_j of det(1−w(N+sJ)) with ηm+1 ≤ j ≤ m+1 satisfies |e_j| < l·e^(−j).

Hence, with l ≤ 4Un(1−ε)/(δ+ε): |α_j(δ+ε)+β_j(1−ε)| < 4Un(1−ε)·e^(−j) for all these j. Some of these forms may be identically zero (α_j = β_j = 0); then there is no condition. For large n α_j = 0 forces β_j = 0, because otherwise the form has absolute value ≥ 1−ε. So one number δ has to make every form in this range that is not identically zero exponentially small at the same time. Theorem 5 uses only the form with j = m+1.

*Proof.* Put U := c_η ln ln n. As in Section 8 the case M < n^(1/10) is impossible, and for M ≥ n^(1/10) we have m ≥ M/U ≥ n^(1/11). Suppose |e_j| ≥ l·e^(−j) for some j with ηm+1 ≤ j ≤ m+1. Let P_i := |z_1⋯z_i|, with |z_1| ≥ |z_2| ≥ … (and P_(m+1) := 0). e_j is up to sign the sum of all products of j of the numbers l, z_1, …, z_m. So |e_j| ≤ 2^(m+1)·max(l·P_(j−1), P_j). By Jensen (4.5) Σln⁺|z_i| ≤ Um, hence P_j ≤ P_(j−1)·|z_j| and |z_j| ≤ e^(Um/j) ≤ e^(U/η). As l ≥ 1, |e_j| ≤ 2^(m+1)e^(U/η)·l·P_(j−1). So

ln P_(j−1) ≥ −j−(m+1)ln 2−U/η ≥ −2m for large n, and as j−1 ≥ ηm, the mean of ln|z_i| over i ≤ j−1 is ≥ −2/η.

Put g := e^(−4/η), b₀ := ηmg/7. As in the proof of Theorem 2 one of the first 2M/b₀+1 ≤ 14U/(ηg)+1 bands has mass ≤ b₀. For c_η ≤ ηg/60 this number is ≤ (1/2)ln ln n. So there is x → 0, x ≥ n^(−o(1)), with Σ_i ln(1+x²|z_i|²) ≤ 6x²b₀ = (6/7)·ηm·g·x². By convexity of ln(1+e^t) the sum over i ≤ j−1 alone is ≥ (j−1)·ln(1+x²g) ≥ 0.95·ηm·g·x². Contradiction. ∎

## 3. r has to be tuned as well

**Theorem 7.** There are absolute constants C, c > 0, n₁ such that for n ≥ n₁ every non-clique network N on n neurons has a set R_N ⊂ (0, ln ln n/n] of measure at most n^(−1−c/ln ln n) with the following property. If N has, at some (ε,δ) with r ∉ R_N, a stable fixed point with all neurons active, then q < C·n/ln ln n.

R_N depends only on N, not on s. Its relative size in (0, ln ln n/n] tends to 0. It is described by the eigenvalues of N: it consists of r such that many eigenvalues of N are close to −r, or some are extremely close.

*Proof.* Put U := c₀ ln ln n, c₀ = 1/60, C = 1/c₀, and suppose q ≥ n/U. By (1a) r ≤ R := U/n. As in Section 8 we have M ≥ n^(1/10), m ≥ M/U ≥ n^(1/11).

**Step 1, positivity.** Let y > 0 be the fixed point, scaled so that (N+rI+sJ)y = 1, and a := 1−s·1ᵀy. Then (N+r)y = a·1. The left side is positive, so a > 0. Put x := y/a > 0. So (N+r)x = 1. Let T := 1ᵀx. Summing the rows gives Σ_v(c_v+r)x_v = n with column sums c_v ≤ n−1, so T ≥ 1 (as r < 1). By the matrix determinant lemma

(1) det(1+(N+sJ)/r) = det(1+N/r)·(1+sT), with 1+sT > max(1, s).

[If N+r is singular, then −r is an eigenvalue of N, and we put r into R_N.] Here the positivity of the fixed point is used. It says that the determinant of N+r+sJ is not smaller than that of N+r.

**Step 2, the top coefficient.** Let p(w) = det(1−wN) = ∏_{i≤K}(1−ν_iw), with ν_i the nonzero eigenvalues of N, |∏ν_i| = |α_K| ≥ 1. G has degree m+1 and the top coefficient e_(m+1) = α_(m+1)+sβ_(m+1).
- If α_(m+1) = 0, then β_(m+1) ≠ 0, and ∏|z_i| = s|β_(m+1)|/l ≥ 1/(4Un) by (1c). This gives the contradiction of Step 4 directly (with z_i in place of z_i+r).
- Otherwise K ≥ m+1. Multiply (1) by r^(m+1). As r < 1 and |∏ν_i| ≥ 1,

(l+r)·∏_{i≤m}|z_i+r| = r^(m+1)·(1+sT)·∏_{i≤K}|1+ν_i/r| ≥ r^(m+1−K)·(1+sT)·Π(r) ≥ (1+sT)·Π(r), Π(r) := ∏_{i≤K}|1+r/ν_i|.

As r < 1 ≤ l by (1c), l+r ≤ 2l ≤ 8Uns, and 1+sT ≥ s. So

(2) ∏_{i≤m}|z_i+r| ≥ Π(r)/(8Un).

**Step 3, Π(r) is not small for most r.** P(λ) := ∏_{i≤K}(λ−ν_i) has |P(0)| ≥ 1 and, by Hadamard for det(λ−N), |P(λ)| ≤ e^(M/2) on |λ| = 1. By Jensen the number of ν_i with |ν_i| ≤ ρ < 1 is at most (M/2)/ln(1/ρ). For ρ ≤ n^(−1/2) this is ≤ M/ln n.
- |ν_i| ≥ 2R: ln|1+r/ν_i| ≥ −2R/|ν_i|. Those with |ν_i| ≤ n^(−1/2) contribute, in dyadic blocks, at least −2·M/ln n. The others contribute at least −2KR·n^(1/2) ≥ −2Um·U·n^(−1/2), as K ≤ M ≤ Um by (1d). Together ≥ −o(m), because M/ln n ≤ Um/ln n.
- |ν_i| < 2R: their number is κ ≤ M/ln n (for large n). Here ln|1+r/ν_i| ≥ ln(|r+ν_i|/(2R)). By Cartan's lemma |∏(r+ν_i)| ≥ (ϑR)^κ for all real r outside a set of measure ≤ 4eϑR. So the contribution is ≥ −κ·ln(2/ϑ).

Choose ϑ := 2·n^(−1/(100U)). Then κ·ln(2/ϑ) ≤ (Um/ln n)·ln n/(100U) = m/100. Let R_N be the exceptional set in (0,R], together with the r for which N+r is singular. It depends only on N, because κ, ϑ and the ν_i do. Its measure is ≤ 8e·(U/n)·n^(−1/(100U)) ≤ n^(−1−c/ln ln n). For r ∉ R_N we have ln Π(r) ≥ −m/99, and with (2)

(3) Σ_{i≤m} ln|z_i+r| ≥ −m/98.

**Step 4, contradiction.** As in the proof of Theorem 2, with b₀ = m/7 there is x → 0, x ≥ n^(−o(1)), with Σ_i ln(1+x²|z_i|²) ≤ (6/7)x²m. For a, b ≥ 0 we have 1+(a+b)² ≤ (1+a²)(1+b)², so

Σ_i ln(1+x²|z_i+r|²) ≤ (6/7)x²m+2xrm ≤ (6/7)x²m+2xU ≤ 0.87·x²m,

as m ≤ n and xm ≥ n^(1/12). By (3) and convexity the left side is ≥ m·ln(1+x²e^(−1/49)) ≥ 0.95·x²m. Contradiction. ∎

## 4. The Perron root has to be large

**Theorem 8.** For every χ ∈ (0,1] there are C_χ, n_χ: for n ≥ n_χ, a stable fixed point with all neurons active of a non-clique network has q ≤ C_χ·n·l^(2+χ)/L, where l is the Perron root of N+sJ.

So if l is bounded, q ≤ C·n/L; and q ≥ n/L^β with β < 1 needs l ≥ c·L^((1−β)/(2+χ)).

*Proof.* Put θ := χ/8 (≤ 1/8) and U := c·L/l^(2+χ), c small, chosen last. If U ≤ L^(1/4) there is nothing to prove, since q ≤ n/L^(1/4) by the Theorem of `upper_bound.md`. Suppose q ≥ n/U, L^(1/4) ≤ U ≤ L. The regimes S and L2 use no bands, only U ≤ a power of ln n, so they are contradictory as in `upper_bound.md`. There remains L1 (with this θ, ς = θ/3, κ = κ(θ)): M ≥ n^(1/10), m′ ≥ ςM/(κU), J₀ = ⌈m′/κ⌉, V = M/m′ ≤ κU/ς. C below depends on θ, κ.

*(a) Light band.* Y² := c₁L/U with c₁ = c₁(θ,κ) small; so Y² = (c₁/c)·l^(2+χ). b := J₀/Y². In the proof of Lemma 4 the number of bands is ≤ 2M/b+1 ≤ C·V·Y²+1 ≤ C·U·Y²+1 ≤ L/2. So there is x → 0, x ≥ n^(−o(1)), with Σ ln(1+x²|z_i|²) ≤ 6x²b. Hence
 - Σ_{|z_i| ≤ 1/x} |z_i|² ≤ 9b;
 - the number of i with |z_i| > 1/x is ≤ 9x²b, and for 1 ≤ R ≤ L: Σ_{|z_i|>1/x} ½ln(1+R²|z_i|²) ≤ 3x²b + 9x²b·ln(2R/x) ≤ b.

*(b) The e_j.* For J₀ ≤ j ≤ 44J₀ use Cauchy and (5.2) on |w| = Y: |e_j|Y^j ≤ (1+Yl)·exp(½Y²·9b + b + 2Yrm) ≤ 2Y·l·exp(C·J₀+2YU), since Y²b = J₀. So |e_j| ≤ P·l·(C/Y)^j, ln P = o(J₀).

*(c) The p_j, q_j.* R_N(λ) = 1ᵀ(λ−N)^(−1)1 = Σ_{k≥0} 1ᵀN^k1·λ^(−k−1) has nonnegative coefficients, converges for |λ| > ρ(N), and l > ρ(N), R_N(l) = 1/s. So on |λ| = 2l: |R_N(λ)| ≤ R_N(2l) ≤ ½R_N(l) = 1/(2s). G(w) = p(w)(1−sR_N(1/w)), so on |w| = 1/(2l): |p(w)| ≤ 2|G(w)| ≤ 2·(3/2)·∏(1+|z_i|/(2l)). As l ≥ 1, the product is ≤ ∏(1+|z_i|/2). Here the i with |z_i| ≤ n^(−1/100) contribute ≤ exp(m·n^(−1/100)), those with n^(−1/100) < |z_i| ≤ 1 at most 2^(m′), those with 1 < |z_i| ≤ 1/x at most e^(9b), the rest at most e^b. As m ≤ CU·m′, the product is ≤ e^(C·J₀). So |p_j| ≤ C^j·l^j for j ≥ J₀, and |q_j| = |p_j−e_j|/s ≤ (4Un/l)(|p_j|+|e_j|). Hence |p_j|, |q_j| ≤ E′_j := n²·(C·l)^j for J₀ ≤ j ≤ 44J₀ (Y ≥ 1, l ≥ 1).

*(d) Parallel steps.* For J₀ ≤ i < j ≤ (1+4θ)i, i ≤ 22J₀: E′_j|e_i|+E′_i|e_j| ≤ 2n²·P·l·(C·l^(1+4θ)/Y)^i. Now l^(1+4θ)/Y = l^(1+χ/2)/Y = (c/c₁)^(1/2). For c small the bracket is ≤ 1/e, and the sum is < l/(4Un) ≤ s, as J₀ ≥ n^(1/12). So (4.2) applies to these pairs.

*(e) End.* As in Section 6 (case A holds in L1): X with A(X) = 2J₀, j ∈ (J₀,3J₀) with |e_j|X^j ≥ S·e^(−J₀), and a chain of parallel vectors to some c′ with 11J₀ ≤ c′ ≤ 22J₀·(1+4θ) ≤ 44J₀, e_(c′) ≠ 0, |e_j| ≤ E′_j|e_(c′)|. So X^(c′−j) ≤ e^(2J₀)·E′_j, with c′−j ≥ 8J₀ and j ≤ 3J₀: X ≤ C·l^(3/8) (or X < 1). But by (a) 2J₀ = A(X) ≤ 9bX² + 9x²b ≤ 9J₀X²/Y² + J₀, so X ≥ Y/3 = (c₁/c)^(1/2)·l^(1+χ/2)/3. Contradiction for c small. ∎

## 5. r has to be tuned to within a power of n

**Theorem 9.** (i) Let 1/2 ≤ β < 1 and χ > 0. For n ≥ n(β,χ) every non-clique network N on n neurons has a set R_N ⊂ (0, L^β/n] of measure ≤ n^(−1/β+χ) such that: if N has at some (ε,δ) with r ∉ R_N a stable fixed point with all neurons active, then q < n/L^β.
(ii) There are absolute C₀ and, for every C with ln C ≥ C₀+1, an n₀(C) such that for n ≥ n₀(C) the same holds with q < C·n/L and measure ≤ n^(−1−(ln C−C₀)/(2 ln L)).

(ii) improves Theorem 7 (there the exponent was −1−c/L). In (i), for β near 1/2, the exceptional set has measure about n^(−2), inside an interval of length about 1/n.

*Proof.* q ≥ n/U with U = L^β or U = L/C; R := U/n, so r ≤ R. Regimes as before: M ≥ n^(1/10), m ≥ M/U ≥ n^(1/11).

*Upper bound for ∏|z_i+r|.* b₀ := 5Um/L. The number of bands is ≤ 2M/b₀+1 ≤ 2L/5+1 ≤ L/2. So Σ ln(1+x²|z_i|²) ≤ 6x²b₀ with x → 0, x ≥ n^(−o(1)). As in Step 4 of Theorem 7, Σ ln(1+x²|z_i+r|²) ≤ 6x²b₀+2xU ≤ 7x²b₀. By convexity of ln(1+e^t), with u the mean of ln|z_i+r|²: ln(1+x²e^u) ≤ 7x²b₀/m, so e^u ≤ 8b₀/m = 40U/L and

(1) Σ ln|z_i+r| ≤ −(m/2)·ln(L/(40U)).

*Lower bound.* Steps 1, 2 of Theorem 7: if α_(m+1) = 0 then ∏|z_i| ≥ 1/(4Un), and (1) without r gives a contradiction. Otherwise K = m+1+a, a ≥ 0, and

(2) ∏|z_i+r| ≥ r^(−a)·Π(r)/(8Un) ≥ (n/U)^a·Π(r)/(8Un).

*Small eigenvalues of N.* By (4.1) |α_j| ≤ n²(3M/j)^(j/2), and this grows with j for j ≤ K ≤ M. So |P(λ)| ≤ 2Kn²(3M/K)^(K/2) on |λ| = 1, and as |P(0)| ≥ 1 Jensen gives Σ_{|ν_i|<1} ln(1/|ν_i|) ≤ Λ := 4ln n+(K/2)ln(3U), because M/K ≤ M/m ≤ U. Hence:
 - |ν_i| ≤ 2R for κ ≤ Λ/ln(n/(2U)) indices;
 - 2R < |ν_i| ≤ n^(−1/2): at most 2Λ/ln n indices, and they contribute ≥ −4Λ/ln n to ln Π(r) (each term is ≥ −2R/|ν_i| ≥ −1, no dyadic blocks needed);
 - |ν_i| > n^(−1/2): contribution ≥ −2K·R·n^(1/2) ≥ −2U²m·n^(−1/2) = o(m), as K ≤ M ≤ Um.
 - The first κ: outside a set of measure ≤ 4eϑR (Cartan) they contribute ≥ −κ·ln(2/ϑ).
Put ϑ := 2n^(−τ), τ ≤ 2 fixed below. Then, outside that set, ln Π(r) ≥ −τΛ(1+o(1)) − 4Λ/ln n − o(m), where the o(1) is O(ln U/ln n). In Λ the part (a/2)·ln(3U) is paid by the factor (n/U)^a in (2), and 4ln n = o(m). So

(3) Σ ln|z_i+r| ≥ −τ(m/2)·ln(3U) − o(m).

(1) and (3) contradict each other if τ·ln(3U) + o(1) < ln(L/(40U)).
(i) U = L^β: every τ < (1−β)/β is allowed for large n (τ ≤ 1). The measure is ≤ 8e·(U/n)·n^(−τ) ≤ n^(−1/β+χ).
(ii) U = L/C: τ = (ln C − C₀)/ln L works for C₀ := ln 40+1, because then ln(3U) ≤ ln L and ln(L/(40U)) = ln C − ln 40. The measure is ≤ 8e·(L/n)·n^(−τ) ≤ n^(−1−τ/2).
R_N is this set together with the r for which N+r is singular. It depends only on N, U and τ. ∎

## 6. One tuned s forces a tuned r

**Theorem 10.** Write e_j = p_j − s·q_j, k = m+1 = deg G, K = deg p, p(w) = det(1−wN). Suppose q ≥ n/U with 1 ≤ U ≤ L, M ≥ n^(1/10), and let 0 ≤ t < k be such that K ≤ k, p_k ≠ 0, and all vectors (p_j,q_j), t < j ≤ k, are multiples of (p_k,q_k). Put τ := e_k/p_k and suppose |τ| ≤ 1/2. Then

(1) ∏_{i≤k} |1+r/ν_i| ≤ (U/n)^(k−t)·(6U)^(3m) for the (nonzero) eigenvalues ν_i of N.

If k−t ≥ cm, then N has an eigenvalue ν with |r+ν| ≤ 2|ν|·exp(−c′·(ln n)²/ln L), and |ν| ≤ 2U/n.

*Meaning.* This is the case "one s₀": all top coefficients are small because s is near the one rational number s₀ = p_k/q_k. Then r cannot be chosen freely either: −r has to sit next to a small eigenvalue of N, much nearer than any power of n.

*Proof.* By (1d) m ≥ M/U ≥ n^(1/11), so ln n = o(m). As p_k ≠ 0 and K ≤ k, K = k and N has exactly k nonzero eigenvalues. Put P(λ) := λ^k·p(1/λ) = ∏(λ−ν_i), g(λ) := λ^k·G(1/λ) = (λ−l)·∏(λ−z_i). By positivity (Theorem 7, Step 1) N+r is invertible or P(−r) = 0. In the second case (1) is trivial. In the first g(−r) = P(−r)(1+sT) with T ≥ 1. For t < j ≤ k we have e_j = τ·p_j. Hence

g(−r) − τ·P(−r) = Σ_{j≤t} (e_j−τp_j)·(−r)^(k−j).

By (4.1) |p_j|, |q_j| ≤ E = n²(3U)^m for j ≥ 1, and p_0 = e_0 = 1, so each bracket is at most 2(1+s)E+2, and r ≤ U/n < 1. So |P(−r)|·(1+sT−τ) ≤ m·(4+4s)·E·(U/n)^(k−t). As 1+sT−τ ≥ (1+s)/2, |P(−r)| ≤ 8m·n²(3U)^m·(U/n)^(k−t) ≤ (6U)^(3m)·(U/n)^(k−t). Finally |P(−r)| = |p_k|·∏|1+r/ν_i| and |p_k| ≥ 1. This is (1).

Second claim: as in the proof of Theorem 9 the ν_i with |ν_i| > 2R, R = U/n, contribute at least −o(m)−4Λ/ln n to the sum of ln|1+r/ν_i|, with Λ ≤ Cm·ln(3U). At most κ ≤ 2Λ/ln n ≤ Cm·ln(3U)/ln n of them have |ν_i| ≤ 2R. By (1) the sum over these is ≤ −(c/2)m·ln n. In particular κ ≥ 1, and for one of them ln|1+r/ν_i| ≤ −(c/2)m·ln n/κ ≤ −c′(ln n)²/ln(3U). ∎

## 7. Parameters with few digits: the exact order is n/ln ln n

Let q_dig(n) be the supremum of q = δ(1−ε)/ε over the nondegenerate non-clique networks on n neurons that have a stable fixed point with all neurons active and whose parameters ε and δ are rational with numerators and denominators at most exp(n^(1/13)). So these are all parameters that can be written as fractions with less than 0.43·n^(1/13) decimal digits in numerator and denominator.

**Theorem 11.** There are constants C, c > 0 with c·n/ln ln n ≤ q_dig(n) ≤ C·n/ln ln n for all large n.

So a network that does better than order n/ln ln n would need an ε or δ that is irrational or takes more digits than this. For general real ε, δ the order stays open.

*Upper bound.* Write H := exp(n^(1/13)), ε = a₁/b₁, δ = a₂/b₂. Then s = (1−ε)/(δ+ε) = (b₁−a₁)b₂/(a₂b₁+a₁b₂) = a/b with integers 1 ≤ a, b ≤ 2H² ≤ exp(n^(1/12)). Let U := c₀ ln ln n, c₀ = 1/60, and suppose q ≥ n/U. As in the proof of Theorem 2, M < n^(1/10) is impossible, so m ≥ M/U ≥ n^(1/11). The polynomial b·det(λ−N)−a·1ᵀadj(λ−N)1 has integer coefficients and leading coefficient b, and its nonzero roots are l, z_1, …, z_m. So l·∏|z_i| ≥ 1/b. By (1c) l ≤ 4Uns = 4Una/b. Hence ∏|z_i| ≥ 1/(4Una), and

Σ_i ln|z_i| ≥ −ln(4Un)−n^(1/12) ≥ −2n^(1/12).

This takes the place of (8.1). The rest of the proof of Theorem 2 is unchanged: with b₀ = m/7 there is x → 0 with Σ_i ln(1+x²|z_i|²) ≤ (6/7)x²m, but by convexity the sum is ≥ m·ln(1+x²·exp(−4n^(1/12)/m)) ≥ 0.95·x²m. Contradiction.

*Lower bound.* Take the matrix N and the number t of the proof of Theorem 3. That proof fixes some s with ln s ≍ n^(1/200) and some r with |r−1/t| ≤ Δ_n/t, Δ_n = exp(−n^(1/100)). It uses "generic" only for nondegeneracy. Now take for s an integer with ln s ≍ n^(1/200), and for r a rational number in (0,1) in that interval. As 1 < t ≤ n^C, there is one with numerator and denominator ≤ 2n^C·exp(n^(1/100)). Stability and positivity hold as there (here only for δ itself).

*Nondegeneracy.* Each determinant that must not vanish is, up to a power of δ+ε, that of a principal submatrix of N+rI+sJ, or the same with one column replaced by 1. For the integer s it is a polynomial in r with integer coefficients, and its highest power of r has the coefficient 1 (it is the constant 1 in the case of a single neuron and a replaced column). So its rational zeros are integers, and it does not vanish at our r, which lies strictly between 0 and 1.

Finally r+s = 1/(δ+ε), so ε = r/(r+s) and δ = (1−r)/(r+s). Their numerators and denominators are at most exp(n^(1/13)) for large n. ∎

## 8. What is left

To reach q > C·n/ln ln n a network needs at the same time
- s within an exponentially small distance of a zero of the top coefficient (Theorem 5, and Theorem 6 for the other coefficients),
- −r in or near a cluster of eigenvalues of N, so that ∏|1+r/ν_i| ≤ e^(−cm) (Theorems 7 and 9; much nearer in the case of Theorem 10), and
- a Perron root l of N+sJ with l^(2+χ) ≥ C/C_χ; for q ≥ n/(ln ln n)^β, β < 1, l has to tend to infinity (Theorem 8).

None of these conditions contradicts the others as far as we know. Whether such a network exists is open, and so is the power of ln ln n in q\*(n).
