# Networks with q above C·n/ln ln n would have to be tuned

**Status: proofs found and written by Claude (Anthropic) under Larry Zhong's direction, 1 and 2 January 2027. Hand proofs. A second run of Claude checked them and found no gap. Not in Lean. No mathematician has read them.**

`upper_bound.md` proves q\*(n) ≤ n/(ln ln n)^β for every β < 1/2 and large n, and, for networks whose fixed point survives a tiny increase of δ, q ≤ C·n/ln ln n. Here we look at all networks and ask when q ≥ C·n/ln ln n is possible at all. The parameters of a network N are (ε,δ), or equivalently r = ε/(δ+ε) and s = (1−ε)/(δ+ε). For large n:

- for fixed N and ε, δ would have to lie in an exponentially small set (Theorem 5);
- all high coefficients of the characteristic polynomial of N+sJ would have to be exponentially small at the same time (Theorem 6);
- for fixed N and any s, r would have to lie in a set of relative measure n^(−c/ln ln n) (Theorem 7).

**This does not bound q\*(n).** Whether such tuned networks exist is open, and the power of ln ln n in q\*(n) is only known to lie between 1/2 and 1.

Notation, Sections 1–8, Theorem 2 and the formulas (1a)–(1d), (4.5) are those of `upper_bound.md`. The formula numbers (1), (2), (3) are local to each proof.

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
- For the other direction: the networks of `lnlnln_lower_bound.md` and `lnln1_lower_bound.md` have large q for all δ in an interval. (For the second one this is Theorem 3 of `upper_bound.md`.)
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

## 4. What is left

To reach q > C·n/ln ln n a network needs at the same time
- s within an exponentially small distance of a zero of the top coefficient (Theorem 5, and Theorem 6 for the other coefficients), and
- −r in or near a cluster of eigenvalues of N, so that ∏|1+r/ν_i| ≤ e^(−cm) (Theorem 7).
Whether such a network exists is open, and so is the power of ln ln n in q\*(n).
