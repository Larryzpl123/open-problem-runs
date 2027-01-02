# A large threshold needs cycles that no small set of neurons meets (Theorem 12)

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 2 January 2027. A hand proof. A second run of Claude re-derived it and found no gap. Not in Lean. No mathematician has read it. It is a necessary condition for a large ratio q and does not change the bounds for q\*(n).**

Notation of `upper_bound.md`: N is the 0/1 matrix of the network, B = N+sJ, M the number of ones of N. A *feedback vertex set* Φ of N is a set of vertices that meets every directed cycle of N.

**Theorem 12.** Let 0 < γ < 1/18. For all n ≥ n₁(γ): if a non-clique network on n neurons has a stable fixed point with all neurons active, and N has a feedback vertex set with at most (ln n)^γ elements, then q < n/(ln n)^γ.

So every network with q ≥ n/(ln n)^γ, in particular every network near the known lower bound c·n/ln ln n, has more than (ln n)^γ vertices in each feedback vertex set. (N always has a cycle, (1c) of `upper_bound.md`.) The reason is that walk counts are sums of positive terms. In an acyclic digraph they cannot be large at many length scales at once unless there is a separate set of arcs for each scale. The cheap networks get their large determinants from signed sums over many cycles.

## 1. Walks in an acyclic digraph

D is an acyclic digraph (no multiple arcs) with at most n vertices and at most M arcs (M ≥ 1). c_k is the number of walks with k arcs.

For a k with c_k > 0 let X_0, …, X_k be a uniformly random walk with k arcs. Let μ(e) be the probability that it uses the arc e, ν(v) that it visits v, ν⁺(v) ≤ ν(v) that it leaves v, and ν⁻(v) ≤ ν(v) that it enters v. All are ≤ 1, as a walk visits a vertex at most once. Σμ = k and Σν = k+1. Fix a topological order of D, the same for all k, and let τ(v) be the sum of ν over the vertices before v. For e = (x,y) put Δ(e) = τ(y)−τ(x) ≥ 0. Along a walk the Δ add up to at most k+1, so Σμ(e)Δ(e) ≤ k+1 ≤ 2k.

**(1.1)** 2(ln c_k − ln n) ≤ Σ_e μ(e)·ln(ν⁺(x)ν⁻(y)/μ(e)²).

*Proof.* The entropy of the walk is ln c_k = H(X_0)+Σ_t H(X_(t+1)|X_t), since the uniform walk of fixed length is a (time-dependent) Markov chain. By the log-sum inequality over t the last sum is at most Σμ ln(ν⁺(x)/μ). The same in reverse time gives Σμ ln(ν⁻(y)/μ). Add. ∎

**(1.2)** 2(ln c_k − ln n) ≤ k·ln(M/k) + 5k.

*Proof.* Put w(e) = (1+Δ(e))^(−2). The intervals [τ(y), τ(y)+ν(y)] do not overlap and have length ≤ 1, so Σ_y ν(y)(1+τ(y)−τ(x))^(−2) over the y after x is at most 4∫_0^∞(1+t)^(−2)dt = 4, and Σ_e ν⁺(x)ν⁻(y)w(e) ≤ 4(k+1) ≤ 8k. By the log-sum inequality Σμ ln(ν⁺ν⁻w/μ) ≤ k ln 8. By Jensen Σμ ln(1/w) = 2Σμ ln(1+Δ) ≤ 2k ln 3. And Σμ ln(1/μ) ≤ k ln(M/k). ∎

**Two lengths.** Let k < k′, and let μ′, ν′, τ′, Δ′ belong to k′. Put

F(k′) = { arcs e : μ′(e) ≥ k′/(16M) and Δ′(e) ≤ 16 }.

The arcs outside F(k′) have μ′-mass at most k′/16 + (k′+1)/16 ≤ 3k′/16.

**(1.3)** If μ(F(k′)) = θk, then 2(ln c_k − ln n) ≤ k·ln(M/k) − θk·ln(k′/k) + 12θk + 6k.

*Proof.* Cut [0,k′+1] into unit intervals I and let F_I be the arcs of F(k′) with τ′(x) ∈ I, m_I = μ(F_I). The ν′-mass of the x with τ′(x) ∈ I is at most 2, so |F_I| ≤ 2·16M/k′. Let N_I be the ν-mass of the vertices with τ′ in I or in one of the next 16 intervals. Then Σ_I N_I ≤ 17(k+1) ≤ 34k ≤ 48k. Both ends of an arc of F_I are counted in N_I. By the log-sum inequality

Σ_{F_I} μ ln(1/μ) ≤ m_I ln(32M/(k′m_I)), Σ_{F_I} μ ln(ν⁺ν⁻/μ) ≤ m_I ln(N_I²/m_I).

Summed over I, with Σ m_I ln(N_I/m_I) ≤ θk·ln(48/θ), the arcs of F(k′) contribute at most θk[ln(M/k′) + ln 32 + 2 ln 48 + 2 ln(1/θ)] to (1.1), and ln 32 + 2 ln 48 < 12. As in (1.2), the other arcs contribute at most (1−θ)k·ln(M/((1−θ)k)) + (1−θ)k·ln(8/(1−θ)) + 2k ln 3. As −t ln t ≤ 1/e, everything together gives the claim (ln 8 + 2 ln 3 + 4/e < 6). ∎

**Lemma W.** Let Γ ≥ 2, S ≥ 1, and ln R ≥ 8(ln Γ+8)(1+ln S). Let k_1 < … < k_S be lengths with k_1 ≥ ln n, k_(a+1) ≥ R·k_a and c_(k_a) ≥ (M/(Γk_a))^(k_a/2) for all a. Then S ≤ e^16·Γ².

*Proof.* Write μ_a for the law at k_a. For a < b let θ be the share of (1.3) with k = k_a, k′ = k_b. As ln n ≤ k_a, (1.3) gives θ(ln(k_b/k_a) − 12) ≤ ln Γ + 8. As ln(k_b/k_a) ≥ (b−a)ln R ≥ 64, θ ≤ 2(ln Γ+8)/((b−a)ln R). The sum over b > a is at most 1/4. So for E_a = F(k_a) \ ∪_{b>a}F(k_b) we get μ_a(E_a) = ηk_a with η ≥ 1 − 3/16 − 1/4 ≥ 1/2. In the proof of (1.2) replace Σμ ln(1/μ) ≤ k ln(M/k) by ηk·ln(|E_a|/(ηk)) + (1−η)k·ln(M/((1−η)k)). This gives

2(ln c_k − ln n) ≤ k·ln(M/k) − ηk·ln(M/|E_a|) + 6k, k = k_a.

So ½·ln(M/|E_a|) ≤ ln Γ + 8 and |E_a| ≥ e^(−16)Γ^(−2)M. The sets E_a are disjoint. ∎

## 2. Proof of Theorem 12

Put U = (ln n)^γ, and suppose q ≥ n/U and |Φ| = f ≤ U. Run the proof in `upper_bound.md` with θ = 1/4 and this U. Its Sections 1–7 use β < 1/2 only for the number of bands in the proof of Lemma 4, regime L1. At all other places it is enough that U is a small power of ln n; the demands are U^7·ln ln n = o(ln n) (Lemma 3, as h ≤ U^7), e^(2+U) = n^(o(1)) (in (4.1)), YU = o(ln n) (in (4.3), where Y ≤ CU^(5/4) in L1), U·ln U = o(ln n) (in (4.4)) and U³·ln U = o(ln n) (Section 7). All hold for γ < 1/18. So only this has to be shown:

**Lemma 4′.** In regime L1, |z_i| ≤ 1/Y for i > i₀.

Here M ≥ n^(1/10), i₀ = ⌊ςJ₀⌋, ςJ₀ ≥ M/(CU), Y ≤ CU^(5/4). Suppose it is false. Then more than ςJ₀ of the z_i have |z_i| > 1/Y.

*Lower bound for G.* Let 1/n ≤ ρ ≤ 1/(8U). Then ρ|a_i| ≤ 1/4 for all i, and |1+ρz_i|² ≥ (1+ρ²|z_i|²)·exp(−4ρ|a_i|). As Σ|a_i| ≤ 2U, and ln(1+t) ≥ t/2 on [0,1],

|G(−ρ)| ≥ ½(1+ρl)·exp(ςJ₀ρ²/(4Y²)).

*Upper bound for G.* Let N′ be N with the rows and columns in Φ replaced by 0. It is acyclic. B − N′ is a sum of g = 2f+1 products uvᵀ: one for each row in Φ, one for each column in Φ (without its entries in the rows of Φ), all with 0/1 vectors, and s·11ᵀ. As det(1−wN′) = 1, G(w) is the determinant of the g×g matrix I − w·(v_iᵀ(1−wN′)^(−1)u_j). Let c_k be the numbers of walks of N′ (c_0 = n) and W(ρ) = Σ_k c_kρ^k ≥ n. For |w| = ρ ≤ 1 the entries are at most 1+W(ρ), in one column at most 1+sW(ρ). So

|G(w)| ≤ g!·(1+s)(1+W)^g ≤ (1+s)(2gW)^g.

As sn = D ≤ l and ρ ≥ 1/n, (1+s)/(1+ρl) ≤ 1. Hence ln W(ρ) ≥ ςJ₀ρ²/(4gY²) − 3 ln n.

*A walk length for each ρ.* Put j = Mρ² and Γ₀ = C₁·g·U^(7/2), C₁ large. Then ln W(ρ) ≥ j/Γ₀ − 3 ln n. Let j ≥ Γ₀²·ln n. Then W ≥ 2n, and at most n of the c_k are not 0. So some k ≥ 1 has

ln(c_kρ^k) ≥ j/Γ₀ − 3 ln n − ln(2n) ≥ j/(2Γ₀).

By (1.2) ln(c_kρ^k) ≤ ln n + (k/2)·ln(e^5·j/k). So (k/2)·ln(e^5·j/k) ≥ j/(3Γ₀), which gives j/Γ₀² ≤ k ≤ e^5·j. In particular k ≥ ln n. Moreover c_k ≥ ρ^(−k) = (M/j)^(k/2) ≥ (M/(Γk))^(k/2) with Γ = Γ₀².

*Many scales.* j may be chosen freely between Γ₀²·ln n and M/(64U²) ≥ n^(1/11). (ρ ≥ 1/n holds, since M ≤ n².) Put S = ⌈e^17·Γ²⌉, ln R = 8(ln Γ+8)(1+ln S), j_1 = Γ₀²·ln n and j_(a+1) = R·e^5·Γ·j_a. The k_a that belong to j_1, …, j_S satisfy k_(a+1) ≥ j_(a+1)/Γ ≥ R·e^5·j_a ≥ R·k_a. There is room for S steps: Γ² = Γ₀⁴ ≤ C(U^(9/2))⁴ = C(ln n)^(18γ), and ln(R·e^5·Γ) ≤ C(ln ln n)², so S·ln(R·e^5·Γ) = o(ln n) as 18γ < 1. By Lemma W S ≤ e^16·Γ². This is a contradiction. ∎

With Lemma 4′ in the place of Lemma 4 the proof in `upper_bound.md` ends in a contradiction in all regimes. This proves Theorem 12. ∎
