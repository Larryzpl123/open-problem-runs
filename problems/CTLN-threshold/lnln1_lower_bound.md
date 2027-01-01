# q\*(n) ≥ n/(ln ln n)^{1+χ} for every χ > 0 and large n

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 1 January 2027. Hand proof. A second run of Claude re-derived it and found no gap. Not in Lean. No mathematician has read it. No complete network of this kind has been built, because it would be far too large.**

[S] is `sqrtlog_lower_bound.md` (q\* ≥ c·n/√(ln n)). Its Reduction, conditions (P), (S), notation (two-step counts, mode number, Ξ, e_m, Δ, c′) and auxiliary neurons (p, r, q_j, r′\_j, r″\_j, drivers, fillings, twins) are used. Everything that differs is written out.

**Theorem.** For every χ > 0 there is n₀(χ) with q\*(n) ≥ n/(ln ln n)^{1+χ} for all n ≥ n₀(χ).

This is a statement about growth only. n₀(χ) is not computed, so it says nothing about any particular n. It is stronger than `lnln2_lower_bound.md` (exponent 2). The networks differ mainly in the chains (Lemma 1\*) and in the sizes of the top levels.

## 0. What is new
In [S] the class of level l has size ≍ M/B_l, and B_{l+1}/B_l must be bounded, because the loop that stabilises level l−1 in mode l has a gain at most the ratio of the sizes. Here that loop runs through a chain of many siblings (Lemma 1). The chain multiplies the gain, so B_{l+1} ≈ B_l^{1+ε} is possible, and ln M grows exponentially in the number L of levels. The chain has to lose a part δ of the strength at each level, and Σδ over the levels has to be O(1), so δ = 1/L. With plain chains (Lemma 1, as in `lnln2_lower_bound.md`) this costs 1/δ arcs per ring neuron and level. The loss of a row is the MAXIMUM of its negative entries, not their sum. Lemma 1\* uses this: one cell A receives the same small negative feedback from many cells at once. Let r be the number of cells of a block. The trace of S² forces (largest negative entry in row A)·(column sum of A) ≥ cr, and the column sum may be as large as rG/s, because one arc of A reaches many targets. What stood against r > G² was the size of the higher coefficients of the block polynomial, c_m ≈ (Cr/m)^{m/2}, which is above G^m for m < Cr/G². Here the cells are arranged in layers, and consecutive layers are completely joined. This costs G arcs for each cell and multiplies the path weight at each step by G·(size of the layer), which is more than c_m needs. So the loss of a block is O(1) for every r, and δ = C/r ≤ 1/L with r ≍ L, for every G = L^χ. (G cannot be a constant here, because the tolerance L^{−CN} of the eigenvalues must be above D_m^{−1/2}, while the closing of the chain needs G^N ≥ B_m^C.)

The chains are not invariant under translations, so the ring must not excite them. The legs from the classes that the ring does excite have to be *insulated*, at a cost of ≍ ln M arcs per neuron of these classes. That is affordable only for a class of relative size ≤ 1/ln M. On the other hand the ring can only work with a class A_0 of relative size ≥ c/K² (the loop ring → A_0 → ring needs arc numbers with product ≍ M/|A_0|). So the network has a *base*, levels 0,…,u, exactly as in [S] with B_l ≍ L²3^l and u ≍ L, and above it the chains.

## 1. Parameters
C, c absolute. χ ∈ (0,1/100] is fixed; for larger χ the theorem follows from this case. Order of choice: Lemma 1 constants C₀, C₁; then ε ≤ cχ; then the constants of [S] with Λ in place of L where stated; L → ∞. G := L^χ, r := ⌊C₀L⌋, δ := 1/L, and Λ := L·G = L^{1+χ}. Constants C may depend on χ and ε. (The constants of Lemmas 1 and 1\* and those of [S] share the names C₀, C₁. In each place the ones of the lemma or section in question are meant: C₀ is that of [S] in the sizes B_l and in Section 6, and that of the lemmas in r, G and δ. In the same way r, s, R, K_i and Λ have a meaning of their own inside Section 3, Lemmas 1 and 1\*.)

- K ≍ C_KΛ and J ≍ L^60 powers of 2, s = 2KJ. n_l, D_l, J_l, M, ℓ from B_0,…,B_{L−1} as in [S]. All B_l are powers 3^{odd}.
- L is the total number of levels, as in the formulas of [S]. u := ⌈L/2⌉.
- *Base:* B_l ≍ C₀L²3^l for 0 ≤ l ≤ u, B_{u+1} ≍ B_u.
- *Top levels:* B_{L−d} ≍ L^{d/2} for 1 ≤ d ≤ d_ε, where d_ε = ⌈12/ε⌉.
- *Chain levels* u+1 < l < L−d_ε: choose ε′ ∈ [ε/2, ε] and let ln B_l be the minimum of (1+ε′)^{l−u−1}·ln B_{u+1} and (1+ε′)^{L−d_ε−l}·ln B_{L−d_ε}, up to an additive constant (k_l is an odd integer). The first term is the smaller one on the *rising levels*, the second one on the *falling levels*. As ln B_{u+1} ≍ L, the falling part is longer than the rising part by O_ε(ln L) levels.
- Consequences (k_l is the largest odd integer allowed). Neighbours satisfy B_l ≤ C·B_{l±1}^{1+ε} at chain levels. ln M ≤ C_εL²(1+ε)^{L/4+C_ε ln L}, hence B_u ≥ 3^{L/2} ≥ L⁴·ln M. For l ≥ u+1: B_l ≤ D_l^{2ε}, and max B ≤ M^{2ε}. ln M ≥ (1+ε/2)^{L/5}.
- t_m := ⌈log₂(2n_{m+1})⌉ ≤ C ln M.
- δ_{f,l} for 1 ≤ l ≤ u+1 as in [S] without the falling part: δ_{P,1} = 1, δ_{U,1} = 0.4, δ_l = 1/(l+1)². G_{f,0} ≈ κ₀s, 2κ₀s, G_{f,l} = (1+δ_{f,l})p_{f,l−1}, p_{f,l} = G_{f,l}(B_l−1).

## 2. Network
**Classes** (f ∈ {P,U}): v; A_{f,l} for 0 ≤ l ≤ u; F_{f,m} for u < m < L; S_{f,m} for u+2 ≤ m < L; H_m for u+3 ≤ m < L. Put S_{f,u+1} := F_{f,u+1}. A class of level m has σ copies for each level-m cluster (and half). |class|/M = η: ≍ 1/B_m, for H_m 1/U_m with U_m ≍ L^{3/2}t_m below the top levels and U_m ≍ L^{5/4} for m ≥ L−d_ε. Number of tree classes k = O(L), Ση = O(L^{−1/2}).

**Legs.** A leg a → b (levels j, l; m = max(j,l)) is a set of nodes with sources in a and targets in b. Its effect is described by the count of paths from a neuron of a to the copies of b at a cluster. We call the level-m clusters in one level-(m+1) cluster siblings (for m = L−1: all 2B_{L−1} clusters of both halves).
- *Plain leg:* paths only inside the sibling group; the number of paths from a neuron into the group is the same for all neurons of a.
- *Insulated leg:* a plain leg with group sum τ·B_m, plus τ paths to (the average over the copies of) every level-m cluster of every other group. For this number the 2n_{m+1} groups in binary. For d = 1,…,t_m and each prefix of length d take nodes whose sources are the groups with this prefix and whose targets are the groups with the same first d−1 digits and a different d-th digit. Each other group is met for exactly one d. A share τ < 1 per cluster is obtained by rotation over the copies of the TARGET class (the class of level m, which has σ_m ≥ D_m^{1−2ε}/2 ≫ B_m copies; the source class may have far fewer. The legs H_m → x are the exception, see below): the copies of b are divided by an index c₁ into B_m equal parts, and the sources at the siblings with number ρ in their group are joined to the copies with c₁ = ρ + const. So a neuron of a has one arc, and a neuron of b has one arc, for each digit depth (times the multiplicity). 
- *Insulated legs H_m → x, level of x below m.* Here x may have too few copies. The copies of H_m get a third coordinate c₃ with B_m values, and no node that points into H_m distinguishes values of c₃ (it contains all of them or none for each c₁). So ξ on H_m does not depend on c₃. *Positive* count φ ≤ 1 on the own cluster: one node for each cluster, and for every other group the average φ/B_m by binary digits of the group as above, where the neurons of H_m with c₃ = κ are joined to the siblings with number κ of the other groups. *Negative* count: φ at every cluster except the own one, by binary digits of the number of the cluster (Section 3, (D)), and in addition the average φ/B_m at every cluster of the own group: the neurons of H_m with c₃ = κ are joined to the sibling with number κ of their own group, one arc at each end. So every group has the sum φB_m, and the leg acts as −φ on mode m and as 0 on all other modes. In both cases φ is the fraction of pointing copies, and the cost is ≤ 2·ln(4n_{m+1}B_m)+2 arcs at each end.
- *Fractional strengths:* only the SOURCE copies with c₂ in a given set are joined, for all values of c₁. c₁, c₂ are independent coordinates of the copy index, and every node that points into a class contains, for each c₁-value involved, all values of c₂. (ξ may depend on c₁. This does not matter, because all legs out of a class use full ranges of c₁, hence only the sum over c₁.) So for z ≠ 0 the left eigenvector ξ below does not depend on c₂, and the sum of ξ over a pointing set is a fixed multiple of the sum over all copies.

**Reduction to ξ.** With twins (as in [S]) and fillings all neurons of a class A_j have the same ρ_j, the same ρ′\_j and the same number of two-step paths into each whole class. This is all that is needed (the finer partition into equivalence classes used in [S] is not): for z ≠ 0 eliminate the nodes in (S). The resulting operator 𝒯(z) on v, the A_j and the auxiliary neurons maps class-constant vectors to class-constant vectors. So a solution u is class-constant (Section 8), or 𝒯(z) is singular on the quotient, and then there is ξ ≠ 0 with sum 0 on v and on each A_j and ξᵀ𝒯(z) = zξᵀ. Extended by ξ_node = z^{−1}Σ_aξ_aN_{a,node} (and 0 on the auxiliary neurons, because Σξ_aρ_a = Σξ_aρ′_a = 0) it satisfies ξᵀN = zξᵀ. Two kinds of twins are used. (a) For copies that do not point (c₂ outside the given set): fixed targets as in [S]. Their sources are the same values c₂ at every cluster, so Σξ over the sources is a multiple of the class sum, 0. (b) In the gadgets the numbers of arcs depend on the sibling (place in the chain, reference sibling), but the numbers of paths into each class do not, by the equal row sums. The missing arcs go to nodes of N′\_j that have no targets in v or in any A (only the arcs of the driver to r and r′\_j). They change nothing but ρ_j, ρ′\_j. Filling nodes are seen by all neurons of a class or of none, so they contribute Σξ = 0.

**Effect in the modes.** In mode i the cluster sums Ξ at level m vanish for i < m and are equal for all siblings for i > m. So (2.1) *every leg of level m gives 0 in modes < m; an insulated leg gives 0 in all modes ≠ m.*

**List.**
1. *Base:* everything between v and A_{f,0},…,A_{f,u} as in [S]. In the notation of [S] F_{f,u+1} plays the part of A_{f,u+1}: −G_{f,u+1}; A_{f,u} → F_{f,u+1} with count R_{u+1} = 16w_{u+1}, but insulated (average 4); F_{f,u+1} → A_{f,j} (j ≤ u), → v.
2. *Ring servers* F_{f,m}, m ≥ u+2: A_{f,u} → F_{f,m} insulated, count T₁ ≤ B_u^{1/2} on the own cluster. (The fractions C_{m,j}, j ≤ u, and c_{f,m} add up to ≤ L·B_u^{−1/5} < 1. So the pointing sets for different targets are disjoint: a copy uses the real nodes of at most one target. For the other targets it only needs the right number of two-step paths; it gets them from twins with fixed targets, at most 8 nodes for each target, as for the far levels in [S].) F_{f,m} → A_{f,j} for every j ≤ u, and F_{f,m} → v, count −1 on the own cluster (plain; fraction C_{m,j}, c_{f,m} ≤ 1 of the copies): one node for each level-m cluster, sources = the pointing neurons of F_{f,m} at all siblings, targets = all neurons of A_{f,j} (or v) of the cluster. −G(F_{f,m}) on F_{f,m}: plain self-leg, count 0 on the own cluster and ≍ B_mG(F_{f,m})/D_m on the siblings; a fraction of one Paley core e_{f,m} of [S] (Section 7).
3. *Gadget m* (m ≥ u+2, f): classes of level m−1 (for P: S, H, F; for U: S, F) and S_{f,m}. Legs inside level m−1 (plain), S_{f,m} → level m−1 (plain), S_{f,m} → S_{f,m} (plain), level m−1 → S_{f,m} (insulated). Section 3.
4. H_m ↔ every class F, S, H of levels u+1,…,m−2: insulated both ways. −g₀ on H_m. Section 4.

## 3. The chain gadget
Lemma 1 is used only with constants δ = 1/10, G = 10C₀ (on a few siblings), Lemma 1\* for all other siblings.

**Lemma 1.** There are absolute C₀, C₁: for 0 < δ ≤ 1/10, κ ∈ {1,2,3}, N ≥ 2, G = C₀/δ and a_1,…,a_h ∈ [0,1], h = κN, there is a real (h+N)×(h+N) matrix S = [[A, E₁],[E₂, Λ]] with: A has diagonal a_i and subdiagonal G; E₁ has one entry 1, in the first row and last column; E₂ is zero outside its first row, and its entries have Σ|e_j| ≤ C₁G^{−N/2}; Λ has subdiagonal G and ≤ C entries per row; the negative entries of Λ have sum of absolute values ≤ Σa_i+C₁δN; the eigenvalues of S are h+N equally spaced points of [−δ,−δ/2]; every real S′ with max|S′−S| ≤ G^{−C₁N} has h+N simple real eigenvalues in [−2δ,−δ/4].

*Proof.* Let −y_i be the prescribed eigenvalues, p(λ) = ∏(λ+y_i), q(λ) = ∏(λ−a_i), P = polynomial part of p/q (monic, real, degree N).
(1) With x = 1/λ, P corresponds to the terms of degree ≤ N of F(x) = ∏(1+y_ix)/∏(1−a_ix), whose coefficients are bounded by those of (1+x)^{4N}(1−x)^{−3N}. For |x| ≤ r₀, r₀ absolute, the rest of the series is smaller than |F|, and F ≠ 0. So the zeros λ_k of P satisfy |λ_k| ≤ R₀ := 1/r₀. Comparing coefficients: Σλ_k = −Σa_i−Σy_i.
(2) Let μ be the mean of the λ_k, μ ≤ 0. Order the real zeros and the conjugate pairs so that the partial sums of Re λ_k−μ stay in [−4R₀,4R₀], and cut into consecutive groups of r to 2r+1 zeros. The group means d are real and ≤ μ+8R₀/r. If Σa_i ≥ N/2, then μ ≤ −1/2 and with r = 16R₀ all d ≤ 0. [In the application one class has all a_i = 1, so Σa_i ≥ N.]
(3) A group of ρ zeros with mean d has ∏(λ−λ_k) = (λ−d)^ρ−Σ_{j≥2}c_j(λ−d)^{ρ−j}, |c_j| ≤ C, c_j real. Take the block with diagonal d, subdiagonal G, first row c_j/G^{j−1} in column j. Link the blocks by G. Then Λ has characteristic polynomial P; negative entries: Σ|d| = Σa_i+Σy_i, and ≤ C/G per group from the first rows. 
(4) Expanding along the only cycles through E₁, E₂ (service cell 1 → unstable j → … ) gives det(λ−S) = qP−Σ_je_jG^{N+j−2}∏_{i>j}(λ−a_i). Since qP−p has degree ≤ h−1, the e_j are determined as Newton (divided) differences of qP−p with nodes a_h,…,a_1. On |λ| = 2 we have |qP−p| ≤ C^N and |λ−a_i| ≥ 1, so |e_j| ≤ C^NG^{2−N−j}, and Σ|e_j| ≤ 2C^NG^{1−N} ≤ C₁G^{−N/2}, if C₀ is large.
(5) At the midpoints between neighbouring −y_i, at −2δ and at −δ/4, |p| ≥ (cδ)^{h+N}, with alternating signs. By Hadamard the determinant changes by at most (CG)^{h+N}max|S′−S| (≤ G^{−cC₁N}). As δ = C₀/G, the signs are kept. ∎

*Example checked by computer:* (N,δ,G) = (8,.1,200), (12,.1,200), (12,.02,1000), (18,.05,400): the mean of the negative entries is 1.160, 1.161, 1.032, 1.081.

**Lemma 1\*.** There are absolute constants C₀, C₁ such that for G ≥ C₀, r ≥ G³, κ ∈ {1,2,3}, N ≥ 2r, h = κN, 0 < δ ≤ 1/10 with 1 ≤ δr ≤ C₀, a_1,…,a_h ∈ [0,1] with Σa_i ≥ N/2 there is a real matrix S = [[A,E₁],[E₂,Λ]] as in Lemma 1 (A: diagonal a_i, subdiagonal G; E₁: one entry 1; E₂: only the first row, Σ|e_j| ≤ G^{−N/2}), where Λ has nonnegative entries outside the diagonal and outside two rows per block, and
 Σ_q (largest absolute value of a negative entry in row q of Λ) ≤ Σa_i + C₁δN.
(Columns are sources, rows are targets.) The diagonal entries of Λ lie in [d−C₁/r, d+C₁/r] for one number d < 0. S has h+N equally spaced eigenvalues in [−δ,−δ/2], and every S′ with max|S′−S| ≤ (δ/G)^{C₁N} has simple real eigenvalues in [−2δ,−δ/4].
So the loss 1/r per cell does not depend on G.

Order of the constants: R₀ (A.1), then K₀, K₁, K₂, c₁, then G ≥ C₀. C denotes constants that depend on R₀ only, C′ those that may depend on K₀, K₁, K₂, c₁ too. Put s := ⌊3 ln G/ln K₀⌋, ω := G^{−5}, and as in A.3
 J := ⌈K₂r/G²⌉ (at least 2), R_1 := ⌈c₁r/s⌉, R_l := max(1, ⌈K₁√(r/l)/G⌉) for 2 ≤ l < J, R_J := 1.

**A.0 One block, the graph.** Cells in this order: B; T_1,…,T_T; A; layers 1,…,J. Layer l has R_l start cells (l,1),…,(l,R_l). The start cells (l,i), i < R_l, are followed by a strand, so (l,i) and its strand are s cells (l,i,0) = (l,i),(l,i,1),…,(l,i,s−1); the cell (l,R_l) has no strand. Feedforward entries: G from each cell to the next one in B, T_1,…,T_T, A and inside a strand; G from A to every start cell of layer 1; G from every start cell of layer l to every start cell of layer l+1; ω from the end (l,i,s−1) of a strand to (l,i+1). The number of cells behind A is R_tot = Σ((R_l−1)s+1) ≤ c₁r+1+s·(J+2K₁√(rJ)/G) ≤ 2c₁r, for G large. The last cell is (J,1).
The graph is acyclic. Its feedback: to A from every start cell of layer l the number ν_l; to B from every other cell a number y.
Let g_c(z) = Σ_k(total weight of the paths of k steps from A to c)·z^k. Put Y := G^{−6}(Gz)^s (one strand and one weak link), φ_l := Σ_{k<R_l}(1−k/R_l)Y^k, Φ_l := φ_1⋯φ_l, Φ_0 := 1, W_l := G^lR_1⋯R_l, W_0 := 1. Then
 (0) g_{(l,i,a)} = (Gz)^{a+1}·W_{l−1}z^{l−1}Φ_{l−1}·(1+Y+…+Y^{i−1}), Σ_ig_{(l,i)} = W_lz^lΦ_l.
 (Induction on l: a start cell of layer l gets Gz·Σ_{i′}g_{(l−1,i′)} from layer l−1, and Y·g_{(l,i−1)} from the strand before it.)
 φ_l has 1/φ_l = Σb_kY^k with |b_k| ≤ 2^k, because 1/(1−Σ_{k≥1}Y^k) = (1−Y)/(1−2Y) is a majorant.

**A.1 The polynomial.** p = ∏(λ+y_i), q = ∏(λ−a_i), d := −(Σa_i+Σy_i)/N ≤ −1/2. The number k of blocks is the integer nearest to N/(2.5r), at least 1, so N/k ∈ [1.6r, 5r]. R_l, s are the same for all blocks; only T = T_b differs. Put
 Ψ(λ) = ∏_{l=1}^J Σ_{j<R_l}(j+1)·X^j, X := G⁶((λ−d)/G)^s.
For |λ| ≤ R₀ we have |X| ≤ G⁶(2R₀/G)^s ≤ G^{−2}, since s → ∞ with G. So |ln|Ψ|| ≤ 3J|X| ≤ r/G, and G^{−1}·kr ≤ N/G. Let E be the polynomial of degree ≤ h−1 with E ≡ −p/Ψ^k at the a_i (with multiplicity). Then P := (p+Ψ^kE)/q is a polynomial. deg Ψ^k ≤ k·2c₁r ≤ N/6, so P is monic of degree N, and its two highest coefficients are those of the polynomial part of p/q; the sum of its zeros is Nd.
*Zeros of P.* By the contour formula for interpolation on |ζ| = 2, |E(λ)| ≤ C₂^N(|λ|+2)^h, C₂ absolute. For |λ| = R₀ we have |Ψ^kE| ≤ e^{N/G}C₂^N(R₀+2)^h < (R₀−1)^{h+N} ≤ |p|, if R₀ is large (h ≤ 3N). So p+Ψ^kE has h+N zeros inside, q has h there, and all N zeros of P lie in |λ| < R₀.

**A.2 Groups.** As in Lemma 1, (2), order the zeros (conjugate pairs together) so that all partial sums of Re λ_i−d stay in [−4R₀,4R₀], and cut the list at the places nearest to jN/k. This gives k groups, closed under conjugation, of sizes r_b ∈ [N/k−2, N/k+2] ⊂ [1.5r, 6r], and the sum of λ_i−d over a group is ≤ 8R₀ in absolute value. With μ = λ−d and z = 1/μ the group polynomial is μ^{r_b}·c(z), c(z) = ∏(1−(λ_i−d)z) = 1+c_1z+…, |c_1| ≤ 8R₀.
T := r_b−2−R_tot ≥ r. All strand and layer cells and A have the diagonal entry d; B and T_1,…,T_T have d+d_b, d_b := −c_1/(T+1), |d_b| ≤ C/r. Put c′ := c(z)/(1−d_bz)^{T+1}, so c′\_1 = 0.
*Size.* ln c′ has no linear term, and its coefficient at z^m is at most Cr(2R₀)^m. So for ρ ≤ 1/(4R₀), with ‖f‖_ρ := Σ|f_m|ρ^m,
 (1) ‖c′‖_ρ ≤ e^{Crρ²}, ‖1/c′‖_ρ ≤ e^{Crρ²}; with ρ² = m/(C r): |c′\_m| ≤ (Cr/m)^{m/2} for 2 ≤ m ≤ c·r.
J+1 ≤ cr holds for G large.

**A.3 Row A.** The cycles through A give the polynomial μ^{1+R_tot}a(z) of A and the layers, with
 a(z) = 1−Σ_lν_lz·W_lz^lΦ_l (every cycle passes A, and the complement has no cycles).
We want a ≡ c′ mod z^{J+2}. Put h_0 := −(c′−1)/z, and for l = 1,…,J
 n_l := coefficient of z in h_{l−1}/φ_l, h_l := h_{l−1}/(zφ_l)−n_l, ν_l := n_l/W_l.
h_0 has no constant term, and h_l has none. Since h_{l−1} = zφ_l(n_l+h_l), we get h_0 = Σ_{l≤J}n_lz^lΦ_l+z^JΦ_Jh_J, i.e.
 (2) a = c′+z^{J+1}Φ_Jh_J.
*Size of ν_l.* Going from h_{l−1} to h_l means multiplication by 1/φ_l, a shift, and dropping a term. So |n_l| ≤ coefficient of z^l in |h_0|·(1−2Y)^{−l}, where |h_0| has the coefficients |c′\_{m+1}|:
 |n_l| ≤ Σ_{k≥0, ks<l} |c′\_{l+1−ks}|·binom(l+k−1,k)·(2G^{s−6})^k.
Next W_l ≥ W_{l−x}G^x, and W_i ≥ (Gc₁r/s)·(K₁²r)^{(i−1)/2}/√(i!). With (1) |c′\_{i+1}|/W_i ≤ (C′s/G)·(C/K₁²)^{(i−1)/2}; here (i+1)^{−(i+1)/2}√(i!) ≤ 1 was used, and K₂ ≥ K₁², so that the formula for R_l is ≤ 1 at l = J. Let K₁ be so large that C/K₁² ≤ K₀^{−2}. Then
 |ν_l| ≤ (C′s/G)·Σ_kK₀^{−(l−ks−1)}binom(l+k−1,k)(2G^{−6})^k ≤ (C′s/G)·K₀^{−(l−1)}(1−2G^{−6}K₀^s)^{−l} ≤ (C′s/G)·2(2/K₀)^{l−1},
 because K₀^s ≤ G³. So **all |ν_l| ≤ C′s/G ≤ 1**.
*The error in (2).* Put ρ := K₀/G, e := 2.718…. At radius eρ we have |Y| ≤ G^{−6}(eK₀)^s ≤ G^{−3}e^s ≤ G^{−2}. z^Jh_J is again obtained from h_0 by multiplications by 1/φ_l and by dropping terms, and it has only terms z^m, m > J. So
 ‖a−c′‖_ρ = ‖z·Φ_J·z^Jh_J‖_ρ ≤ e^{−J}·(1+2G^{−2})^{J}·‖h_0‖_{eρ}·(1+4G^{−2})^J·ρ ≤ e^{−J+8J/G²+Cre²ρ²} ≤ e^{−J/2},
 if K₂ ≥ C K₀² with C large, since rρ² = K₀²r/G². [‖h_0‖_{eρ} ≤ ‖c′‖_{eρ}/(eρ).]

**A.4 Row B.** *The chain T.* σ := c′/a = (1+(a−c′)/c′)^{−1} satisfies ‖σ−1‖_ρ ≤ 2e^{−J/2}e^{Crρ²} ≤ e^{−J/4}, and it begins with z^{J+2}. The cycles B → T_1 → … → T_j → B have the complement (μ−d_b)^{T−j}·(polynomial of A and the layers). In powers of z_b = 1/(μ−d_b) = z/(1−d_bz) the numbers y_{T_j} can be chosen so that the polynomial of B, T_1,…,T_T becomes the truncation of σ, rewritten in z_b, at degree T+1. So |y_{T_j}| ≤ G^{−j}·2ρ^{−j−1}e^{−J/4} ≤ (2G/K₀)e^{−J/4}K₀^{−j}, and j ≥ J+1. This is ≤ 1, since K₀^{−J}G ≤ G·K₀^{−K₂r/G²}; here r ≥ G³ is used.
*The rest.* What is missing in the block polynomial is a polynomial miss(z) with terms z^m, T+2 ≤ m ≤ r_b, and ‖miss‖_ρ ≤ 1. [It is (1−d_bz)^{T+1}·a times the part of σ that was cut off, and the norm of this is ≤ C·e^{Crρ²}·e^{−J/4}.] The cells A and (l,i,a) are reached from B only through A, by the T+1 steps to A and then the paths of (0), and the complement has no cycles. [It consists of layer cells only, with diagonal d.] So the condition is
 (3) G^{T+1}z^{T+2}·(y_A+Σ_cy_cg_c(z)) = −miss(z).
y_A is the coefficient of z^{T+2}: |y_A| ≤ G^{−T−1}ρ^{−T−2} ≤ G·K₀^{−T−2}. Let zf(z) be the rest of −miss/(G^{T+1}z^{T+2}), deg f ≤ R_tot−1. For numbers H_{l,i,a} put y_{(l,i,a)} := H_{l,i,a}−H_{l,i+1,a} (H := 0 where the cell does not exist). By (0), (3) becomes
 f(z) = Σ_lz^{l−1}Φ_{l−1}·v_l(z), v_l := G·W_{l−1}·Σ_{i,a}H_{l,i,a}Y^{i−1}(Gz)^a.
The exponents (i−1)s+a run exactly once through 0,…,D_l−1, D_l := (R_l−1)s+1 = deg(zφ_l). So v_l is an arbitrary polynomial of degree < D_l. Hence the v_l exist and are unique: f_1 := f, and f_l = v_l+zφ_l·f_{l+1} is division with remainder; deg f_l < D_l+…+D_J, so f_{J+1} = 0.
*Size.* Let ρ_* be the radius with G^{−6}(Gρ_*)^s = 100, so Gρ_* =: K_* ∈ [K₀², 200K₀³] for G large. Write φ_l = (Y^{R_l−1}/R_l)·(1+2Y^{−1}+3Y^{−2}+…+R_lY^{−(R_l−1)}). In the norm with |Y| = 100 the bracket is 1+β, ‖β‖ ≤ 0.03. Division from the top (power series in 1/z) gives
 ‖f_{l+1}‖ ≤ ‖f_l‖·ρ_*^{−1}·R_l100^{−(R_l−1)}/(1−0.03) ≤ ρ_*^{−1}‖f_l‖ for R_l ≥ 2; for R_l = 1 we have φ_l = 1 and the same bound holds.
 ‖v_l‖ ≤ ‖f_l‖+ρ_*‖φ_l‖‖f_{l+1}‖ ≤ 3‖f_l‖.
So ‖v_l‖_{ρ_*} ≤ 3ρ_*^{−(l−1)}‖f‖_{ρ_*}, and with W_{l−1} ≥ G^{l−1}, Y^{i−1}(Gz)^a = 100^{i−1}K_*^a in the norm: |H_{l,i,a}| ≤ 3G^{−1}K_*^{−(l−1)}‖f‖_{ρ_*}. Finally ‖f‖_{ρ_*} ≤ (ρ_*/ρ)^{R_tot}·G^{−T−1}ρ^{−T−3} ≤ G²·K_*^{2c₁r}·K₀^{−T} ≤ G²·K₀^{−r/2}, as T ≥ r, if c₁ is so small that (200K₀³)^{2c₁} ≤ K₀^{1/2}. So all y_c are ≤ K₀^{−r/4} in absolute value.

*Result.* The block has exactly the prescribed polynomial. The negative entries of row A are ≤ 1, those of row B are ≤ 1, and the diagonal entries have the sum of the group. The loss of the block is ≤ 2+C, i.e. ≤ C/r per cell, or Cδ because δr ≥ 1. If every diagonal entry −|d_q| is replaced by −(|d|+C₁/r), the loss is still C/r per cell.

**A.5 Closing.** Link the blocks in series by G (last cell → B of the next one). A cycle through E₂ runs through all blocks: B_1 → … → last cell → unstable cells 1,…,j → B_1. In each block it passes B, T_1,…,T_T, A and then goes to the last cell (J,1). By (0) the sum of weight × complement over these paths is
 G^{T+1}·μ^{R_tot}·W_Jz^JΦ_J(z) = G^{T+1}W_J∏_l(μ^{(R_l−1)s}φ_l(1/μ)) = G^{T+1}W_J∏_l(G^{(s−6)(R_l−1)}/R_l)·Ψ(λ),
 because Σ_k(1−k/R)G^{(s−6)k}μ^{(R−1−k)s} = (G^{(s−6)(R−1)}/R)Σ_j(j+1)X^j with j = R−1−k. So det(λ−S) = qP−const·Ψ^k·Σ_je_jG^{j−1}∏_{i>j}(λ−a_i), and the e_j can be chosen so that the last product is Ψ^kE. So det(λ−S) = p exactly. Since W_J∏R_l^{−1} = G^J, const ≥ G^{N−k}·G^{−6kΣ(R_l−1)} ≥ G^{N−k}·G^{−12kc₁r/s} ≥ G^{N−k}K₀^{−8c₁N}. The Newton coefficients of E are ≤ C^N, so Σ|e_j| ≤ G^{−N/2}.
**A.6 Tolerance.** As in Lemma 1, (5): |p| ≥ (cδ)^{h+N} at the test points, and the matrix has entries ≤ G and at most r+2 of them in a row, so its rows have norm ≤ CGr. By Hadamard the determinant changes by at most N²·(CGr)^{h+N}·max|S′−S|. The factor r ≤ C₀/δ and N ≤ 2^N; this gives the tolerance (δ/G)^{C₁N}. ∎

*Computer check:* Section 11.


**Realisation.** Sibling group of level m, B_m siblings. Choose a set 𝓡 of siblings with 2r ≤ |𝓡| ≤ √B_m. On 𝓡 we use Lemma 1 with δ = 1/10, G = O(1): one sibling of 𝓡 is the reference sibling, the others are divided into chains. The siblings outside 𝓡 are divided into chains for Lemma 1\*. The length N of a chain is so large that Σ|e_j| ≤ c/max(B_{m−1},U_{m−1},B_m)² in both lemmas, and N ≥ 2r outside 𝓡, where the lengths lie between the least such number and twice that number, so N ≤ C(ln B_m/ln G+L) ≤ B_m^{1/8}, as B_m ≥ L^{6/ε−1} at these levels. The tolerance L^{−C₁N} ≥ exp(−C(ln B_m)/χ−C₁·L ln L) is compared with D_m^{−1/2} in Section 5. In each chain the cells (class, sibling) of level m−1 are the unstable cells, ordered S first, then H, then F; the cells of S_{f,m} are the service cells. Unit of strength: ψ·D_m, ψ := ψ_{f,m−1} (Section 5). 

In Lemmas 1 and 1\* columns are sources and rows are targets (the matrix acts on ξ). Two-step counts are written with the source as row. So let X be the block diagonal matrix of the transposed matrices Sᵀ, without the diagonal of A (this is supplied by lower levels). For a pair of classes a → b let X_{iq} be the entry for source i ∈ a and target q ∈ b. We realise a matrix T ≥ 0 with equal row sums and
(3.0) T_{iq} = X_{iq}+t_q for q ∉ 𝓡 and every i, where X_{iq} = 0 for i ∈ 𝓡; T_{iq} = m_i/|𝓡| for i ∉ 𝓡, q ∈ 𝓡; T_{iq} = X_{iq}+t_q+const for i, q ∈ 𝓡, q ≠ ref, where the row sums inside 𝓡 are made equal by the column of the reference sibling.
Modulo functions constant on each class: restriction to 𝓡 is a quotient map, because the rows i ∈ 𝓡 differ only in the columns of 𝓡; on the quotient (functions on 𝓡 modulo constants) T acts as X on 𝓡, as in Lemma 1: for f with f(ref) = 0, (Tf)(i)−(Tf)(ref) = Σ_{q∈𝓡}X_{iq}f(q). The kernel consists of the functions constant on 𝓡; normalise f = 0 on 𝓡; then (Tf)(i)−(Tf)(ref) = Σ_{q∉𝓡}X_{iq}f(q) for i ∉ 𝓡. So the spectrum is that of all the matrices S together. On vectors ξ with sum 0 on each class T acts by the dual.
The numbers m_i make the row sums equal. They are at most the largest row sum of the positive entries plus O(w), i.e. ≤ CGr·B_m in counts (a cell of a layer has at most r entries G). Spread over |𝓡| ≥ 2r columns this is a count ≤ CG·B_m: nodes {i : m_i/|𝓡| ≥ k} → all of 𝓡.

Conversion of entries into counts: an entry 1 is a count 2B_{m−1}ψ for paths inside level m−1 (one path has strength D_{m−1}/2 = D_m/(2B_{m−1})), 2B_mψ for S_{f,m} → S_{f,m}, with 2U_{m−1} for paths inside H_{m−1}; for the two cross legs the product of the counts is 4B_{m−1}B_mψ² (or with U_{m−1}) times the product of the entries.

(P) *Positive entries* (the G's, E₁, corrections): a count k at (i,q) is k nodes {all copies of i} → {all copies of q}, the last one with a fraction of pointing copies. The equal entries G from A to layer 1, and from layer l to layer l+1, use common nodes: {A} → layer 1, and {layer l} → {layer l+1}. So every cell has O(GB_m) arcs for the G's. (The row sums are large, but one arc reaches a whole layer.) The column of the reference sibling: nodes {i ∈ 𝓡 : missing number ≥ k} → reference sibling.
(C) *Negative entries of Λ.* These are the diagonal entries d (source q, target q) and c_j/G^{j−1} (source: cell j of a block, target: the first cell of the block, j ≤ C). Treat the diagonal and each j separately. Each is given by numbers a_q ≥ 0 for q in a set Q of targets, and a label x(q), the source with the negative entry −a_q. Let A be the Paley core of order B_m, A(𝐉−A)ᵀ = w(𝐉−I), w = (B_m+1)/4. Take B_m nodes with arcs source i → ν iff A(i,ν) = 1, ν → target q iff A(x(q),ν) = 0. The count from i to q is w if i ≠ x(q) and 0 if i = x(q), for every function x and every set Q, with at most B_m arcs at each neuron. Round a_q up to a multiple a′\_q of a number ≍ δ and write it in binary: for each digit 2^{−k} ≥ cδ one core (O(1) cores if k ≤ 0), with Q_k = {q : digit k of a′\_q is 1} and a fraction ≍ 2^{−k} of pointing source copies. The differences a′\_q−a_q ∈ [0,Cδ) at (x(q),q) are added by (P). So t_q = Σa′\_q, and the cost is O(B_m ln L) arcs at a neuron of S_{f,m}. Each digit (each pointing set) gets its own numbers m_i: the missing number of source i is w·#{q ∈ Q_k : x(q) = i} ≤ w, as x is injective on Q.
(C′) *Rows A and B of the blocks of Lemma 1\*.* Targets: the cells A (resp. B) of the blocks β. Sources: cell i of block β with the entry −|ν_i| (or a positive one). Let t be the largest |negative entry|, t ≤ C₁s/G. For sources outside the block β of the target we need the count that belongs to t: take the Paley core of order B_m with the numbers of the blocks as labels on both sides, source i → node ν iff A(β(i),ν) = 1, ν → target in block β′ iff A(β′,ν) = 0, with a fraction of pointing copies. (The cells of S_{f,m} at 𝓡 get a label of their own.) Inside the block: counts t−|ν_i| ≥ 0 (or t+y_i) by (P), ≤ CB_ms/G. Cost O(B_m) arcs at a neuron. The negative numbers c_j/G^{j−1} of (C) occur only on 𝓡.
(D) *Negative entries of E₂*, leg level m−1 → S_{f,m}. Source: the unstable cells j of a chain; target: the service cell 1 of this chain. The choice of N gives, when E₁ is realised with count T₂ ≤ 1, counts ≤ c for all e_j. Let t be the largest count that belongs to an |e_j|. Sources in other chains: count t by binary digits of the number of the chain (for each depth d and each prefix: sources = the chains with this prefix, targets = the cells 1 of the chains with the same first d−1 digits and a different d-th digit; each source outside the chain of q meets q for exactly one d). Sources in the own chain: count t+(count of e_j) ≥ 0 by (P). The reference sibling (and 𝓡 as a whole, for the chains outside 𝓡) counts as one more chain. All counts are ≤ 1, so they are fractions of pointing copies. Cost ≤ ln(2B_m)+C·N arcs.

The legs level m−1 → S_{f,m} are made insulated, with group sum ≤ cB_m, so τ ≤ c.
*Equal numbers of arcs.* The number of arcs of a source i depends on its place. The differences are filled up as in Section 2, (b); copies that do not point get twins, whose number of paths into the class is the common row sum.
Arcs of one neuron: O(G·B_{m−1}+ln B_m) in S, F of level m−1, O(G·U_{m−1}+ln B_m) in H_{m−1}, O(G·B_m+B_m ln L) in S_{f,m}: per ring neuron O(G).

**Group sums** (strengths in modes > m). 
(3.1) S_{f,m} → S_{f,m}: Σ_qt_q+(largest row sum of the positive entries) ≤ B_m·ψD_m(1+Cδ+CGr/B_m+C|𝓡|/B_m) ≤ B_m·ψD_m(1+Cδ+CB_m^{−1/2}), by the bounds for the negative entries in Lemmas 1\* and 1. (Gr ≤ CL² ≤ B_m^{1/2}.) This is the rate of S_{f,m} in modes > m: ψ_{f,m}D_{m+1} with ψ_{f,m} ≤ ψ(1+Cδ+CB_m^{−1/2})+(sum of the small a's).
(3.2) inside level m−1: only S → S, H, H → H, F, F → F (chain order), ≤ CG·D_m, positive. 
(3.3) S_{f,m} → level m−1: positive. Below the top levels E₁ has one entry in each chain, so the group sum of the counts is ≤ 1. At the top levels it is ≤ B_mT₂ with the T₂ below.
(3.4) level m−1 → S_{f,m}: 0 by insulation.

*Top levels* (m ≥ L−d_ε+1; B_{m−1}/B_m ≍ √L). No chain: every sibling is served alone, with the matrix [[diag(a), b],[γ, −g₀]], g₀ = Σa+δ′, δ′ a small constant, and eigenvalues −y_0 ≈ −δ′ and −a_x for the small rates a_x. Residues as in Lemma 2 (here p(a)/∏(a−a′), bounded by C·a_x for the small a_x). Here no reference sibling is needed: each leg has one number on the own cluster and one on the siblings; negative numbers are realised by (C) with label x(q) = q. Counts T₁, T₂ ≤ C√(B_{m−1}B_m), i.e. ≤ CL^{1/4}·B_m; so ≤ CL^{1/4} cores or CL^{1/4}·B_m nodes for each cluster, cost ≤ CL^{1/4}·ln L per ring neuron. For m = L−1 the siblings are in two halves, and the cores between the halves are those of [S]. (3.1)–(3.4) hold with Cδ replaced by δ′ and B_m^{−1/2} by 0; τ ≤ CL^{1/4}.

## 4. The servers H_m
**Lemma 2.** Let p_1 < … < p_k, N₀ upper triangular with diagonal p_x and entries (N₀)_{xy} ≥ 0 (x < y), γ_x > 0, g₀ ≥ 4Σp_x. There is exactly one b such that [[N₀, b],[γ, −g₀]] has the eigenvalues −p_x and −g₀+2Σp_x. With κ_x = (p_x+g₀−2Σp)·2p_x·∏_{y≠x}(p_x+p_y)/(p_x−p_y) and V the unipotent matrix of eigenvectors of N₀,
 |b_x| ≤ Σ_{y≥x}|κ_y|·min(V_{xy}/γ_y, 1/γ_x).
*Proof.* det/∏(λ−p) = λ+g₀−Σ_y(γV)_y(V^{−1}b)_y/(λ−p_y). So (γV)_y(V^{−1}b)_y = −κ_y up to sign, and b = V·(κ_y/(γV)_y). V ≥ 0 because p_y > p_x for x < y. Hence (γV)_y ≥ max(γ_y, γ_xV_{xy}). ∎

*Use in mode m.* The classes F, S, H of levels u+1,…,m−2. In modes > i+1 the rates of the classes of level i are: for S the sum (3.1)+(3.2), for H, F the self-leg plus the links (3.2), everything ≤ CG·D_{i+1} (≤ C·D_{i+1} at top levels). On the legs S → S, H → H, F → F of level i+1 (plain) we add constants to the group sums, which change nothing in modes ≤ i+1. So we arrange: the rates of F_P, H, S_P, F_U, S_U of level i (without H if i ≤ u+2) are in ratios 1:2:4:8:16 and of size ≍ G·D_{i+1} (≍ D_{i+1} at top levels). This costs O(G) arcs per ring neuron. From level to level they grow by factors ≥ cB_{i+1}/G (≥ cB_{i+1} at top levels), at least cL: the levels are ≤ m−2 ≤ L−3, where B ≥ cL^{3/2}. In Lemma 2 columns are sources. In this form the entries of N₀ are the legs S_{f,i} → level i−1, by (3.3), and inside a level S → H → F and S → F, by (3.2); in each case the source has the larger rate. So N₀ is upper triangular in the order of the rates. The products in κ_y are bounded, and |κ_y| ≤ C·p_yg₀. N₀ contains (3.2), (3.3) for gadgets ≤ m−1; all other legs between these classes vanish in mode m by (2.1). g₀ := 4Σp ≤ CG·D_{m−1}: the G disappears for top levels.

*Sizes.* Path counts T₁ (x → H_m) and φ (H_m → x, signed, own against average): γ_x·b_x = T₁φ·D_m²/(4B_jU_m), j the level of x. By Lemma 2 with y = x,
 (4.1) T₁φ ≤ C·G²·U_mB_j/(B_{j+1}⋯B_{m−1}·B_{m−1}) (without G² at top levels).
Below the top levels (j < L−d_ε) the right side is ≤ c, since B_{m−1} ≥ cB_{m−2}^{1/(1+ε)} and B_{m−1} ≥ cL^{d_ε/2−1}, or j is smaller than m−2 and there are more factors. There take T₁ = 1. For j ≥ L−d_ε take T₁ = min(U_m,B_j). Here j ≤ m−2 ≤ L−3, so B_j ≥ cL^{3/2} > U_m ≍ L^{5/4} and T₁ = U_m. Then φ ≤ C·B_j/(B_{j+1}⋯B_{m−1}·B_{m−1}) ≤ C·B_{m−2}/B_{m−1}² ≤ CL^{−1/2}.
*Other y.* A class y of level > j contributes to b_x at most |κ_y|V_{xy}/γ_y. For y = S_{f,j+1}: V_{xy} ≤ 2·(strength of (3.3))/p_y. Converted into counts this adds to φ at most C·(T₂/B_{j+1})·φ̂_y at top levels, where φ̂_y = (right side of (4.1) for y)/T₁(y), and even less below (group sum 1 in place of B_{j+1}T₂). As T₂/B_{j+1} ≤ CL^{1/4} and φ̂_y ≤ CL^{−1/2}, this is ≤ CL^{−1/4}. Paths through more levels have an additional factor ≤ CL^{1/4}·(p_z/p_y) ≤ CL^{−3/4} for each intermediate class z, as rates of different levels differ by ≥ cL. Inside a level V = O(1). So 0 ≤ |φ| ≤ c in all cases.

## 5. Rates and spectrum of the autonomous part
Let a class F, S, H of level j in a mode i > j be called *autonomous*.

**Rates.** F_{f,m}, m ≥ u+2: −G with G(F_{f,m}) := p_{f,u}R^{m−u}, R := B_u^{1/8}. H_m: g₀ ≤ CG·D_{m−1}. In units D_{m+1} their rates in mode m+1 are ≤ CR^{m−u}/(B_{u+1}⋯B_{m−1}) and ≤ CG/B_{m−1} (≤ C/B_{m−1} at the top). Their sum over m is o(1). By (3.1) ψ_{f,m} ≤ ψ_{f,u+1}·∏(1+Cδ+CB_m^{−1/2})+o(1) ≤ C for all m.

**Claim.** Modulo class constants the spectrum of the autonomous part consists of the numbers −y_iψD_m (gadgets) and those of Lemma 2; all real, negative, simple inside each block.
*Proof.* Order the components (class, mode) as follows. By the equal group sums a leg of level m maps mode i < m to 0 and functions of mode > m may produce components of mode m, but not conversely. So the matrix is block triangular with respect to the mode. In mode m: a class of level m−1 or S_{f,m} receives only from its gadget m [S_{f,m} reads only level m−1 and itself; level m−1 is read by nothing in mode m except S_{f,m}, and by H_{m′}, m′ ≥ m+1, which acts in mode m′ only]. The classes of levels ≤ m−2 and H_m form the second block; (3.3) for gadget m−1 joins it to the first block in one direction. F_{f,m} and the A_{f,j} in mode m belong to the ring part. It acts on no autonomous component: the only legs from it to other classes are the insulated legs A_{f,u} → F_{f,m′}, which act in mode m′ only, where F_{f,m′} is not autonomous, and the legs of F_{f,m} to S_{f,m+1}, H_{m′}, which act in modes > m. ∎
*Rounding.* Strengths are multiples of (number of copies)^{−1} ≤ D_m^{−1/2} relative, which is below all tolerances (N ≤ C(ln B_m/ln G+L) outside 𝓡, so the tolerance L^{−C₁N} is ≥ B_m^{−C/χ}·e^{−CL ln L}; on 𝓡 G = O(1) and N ≤ C ln B_m; and ln D_m ≥ max(ln B_m/(2ε), cL²) with ε ≤ cχ; in Lemma 2 the relative tolerance is ≥ (L·B_{m−1}U_m)^{−C}; this is where B ≤ D^{2ε} is used).

*Checked by computer* (`lnln2_lower_bound_check.py`, part 2): toy with 3 levels (B = 3, 7, 9, one family, S_1, S_2, S_3, H_3, real nonnegative strengths, 270 cells): the 266 eigenvalues modulo class constants agree with the union of the blocks to a relative error below 10⁻⁵⁰.

## 6. Ring modes and hub equation
Let ξ be as in Section 2. Write y = z². If y is an eigenvalue of the autonomous part, y < 0 and Re z = 0. Otherwise the autonomous components vanish. Then in mode i ≤ u only the ring and A_{f,0},…,A_{f,i} are excited, in mode m ≥ u+1 the ring, A_{f,0},…,A_{f,u} and F_{f,m}.

**Modes i ≤ u+1:** exactly (3.1), (3.2), (4.1) of [S], with the same tuning (ε_i = δ_i²/40, δ_i²/20 etc., t_i := 2+i/(2L) for U, E_i, c\*\_i); only the rising half of [S] occurs.

**Modes m ≥ u+2.** Put e_m(y) = −G_m−y, G_m := G(F_{f,m}), x_m = Γ_mx_u/(−e_m), and for j = u,…,0

(6.1) e_j(y) = p_j−y+Σ_{j<k≤u}E_{jk}(B_k−1)x_k−E_{jm}x_m, x_j = 1, x_k = Γ_kx_{k−1}/(−e_k(y)).

Here the E_{jk}, k ≤ u, are those already chosen for the modes ≤ u. Choose E_{jm} (j = u, u−1, …, 0) and c_m such that at y = 0: e_j^{(m)} = −t_mp_j for all j ≤ u, t_m = 1 (P), 2+m/(2L) (U); c′\_m(0) = 1/(50L); Φ_U(0) = −E_m = −16−16m/L.
- *Size.* As in [S], (B_k−1)x_k^{(m)} ≤ C·x_k^{(k)}ε_k for k ≤ u, so E_{jm}x_m = p_j(1+t_m)+Σ_{j<k≤u}E_{jk}(B_k−1)x_k ∈ [2p_j, C(u−j+1)p_j].
- *Counts.* Γ_m ≍ T₁D_m²/(D_uB_m). Compared with mode u+1, where C_{u+1,j} ≤ CB_u4^{−(u−j)} by (4.2) of [S], the number C_{m,j} is smaller by the factor ≤ C·ε_{u+1}^{−1}·(Γ_{u+1}/G_{u+1})/(Γ_m/G_m) ≤ L^C·B_u·B_mG_m/(T₁·B_{u+1}·D_m·(B_{u+1}⋯B_{m−1})). For m = u+2, G_m/D_m ≍ R²/B_{u+1}, B_m ≍ B_u^{1+ε}, T₁ = B_u^{1/2}: this is ≤ L^CB_u^{−5/4+ε}. So C_{m,j} ≤ B_u^{−1/5} ≤ 1. For larger m the factor is smaller. The same for c_{f,m}. Fractions of the copies realise all values, with relative precision D_m^{−1/2}.
- *Lemma 4.3 of [S] in mode m.* For ϑ-distance from the model roots −t_mp_j (j ≤ u), −G_m: |e_j(y)−e_j(0)+y| ≤ C_ϑS′(p_j/p\*\_{j+1})|y| for |y| ≤ p\*\_{j+1}, |e_j(y)+y| ≤ C_ϑS′p_j for |y| ≥ p\*\_{j+1}, with S′ = C(u−j+1) and p\*\_{u+1} := G_m. The proof is the one of [S] for the terms k ≤ i−2; there is no exceptional pair, since all terms at y = 0, also the last one, are ≤ S′p_j. Smallness: S′p_j/p\*\_{j+1} ≤ CL/B_{j+1} ≤ C/(C₀L), and p_u/G_m ≤ 1/R.
- *Model roots.* For P: p_{P,j}, G_{P,m}; for U: 2t_mp_{P,0}, ≈ 1.4t_mp_{P,j}, and G_{U,m}/G_{P,m} ≥ 1.3. So the table of [S] is valid and the last line −G_m is added, separated from the rest by R.

Hence (a)–(e) of [S], 4.2 hold for all modes: real negative zeros and poles, v-type zeros y_m(w) ∈ [−E_m,−E_m+1/(10L)], |ϱ_P| ≤ CLsp_0, |ϱ_U| ≤ CLp_0 at every pole (at −G_m the factors p_j/G_m make it smaller), and c′ ∈ [cs,Cs] at the U-poles (at levels j ≥ 1 and at −G_{U,m} because there Φ_P = o(s)).

**Hub equation.** [S], Section 5, uses only these facts, J ≍ L^60, and in (5.5) b² ≤ CsJ_i/J = CD_i for a U-pole of mode i. For the new poles: p_{f,u} ≤ CD_{u+1} ≤ CD_m and G_m = p_{f,u}R^{m−u} ≤ CD_{u+1}B_{u+1}⋯B_{m−1} = CD_m. P-type: all modes ≥ j+2 are resonant together near −p_{P,j}, as in [S]; near −G_{P,m} only mode m. So every hub root has Re z > −C₁′/ℓ, C₁′ absolute.

## 7. Arcs
Every item is counted at both ends, per ring neuron (arcs × relative class size).

| arcs | cost | sum over levels |
|---|---|---|
| b_i (dyadic blocks in a leaf) | O(ln(KJ)) | O(ln L) |
| ring → g_{P,0}: 2b_P+2; f_{P,0} → ring: c_{P,0} ≤ CB_0/b_P, with B_0 ≍ L², b_P ≍ L | O(L) | O(L) |
| rest of the base, levels ≤ u+1: [S], 2.1 (rising half) | | O(L) |
| F_{f,m} → v: one node per cluster; sources B_m arcs × 1/B_m | O(1) | O(L) |
| F_{f,m} → A_{f,j}, all j ≤ u together: target 1 × η_j for each j; source: one real node set or twin, B_m × 1/B_m, and 8u nodes for path numbers, 8u × 1/B_m | O(1) for each m | O(L) |
| A_{f,u} → F_{f,m}: own cluster T₁(1/B_u+1/B_m); other groups t_m(1/B_u+1/B_m)·(T₁/B_m+1) | o(1)+t_m/B_m | O(L) |
| gadget links, column constants (C) and added constants, m ≥ u+2 below the top | O(G)+O(ln L) | O(LG) |
| cross legs of the gadgets, counts ≤ 1, with insulation | (ln B_m+t_m)(1/B_m+1/B_{m−1}) = o(1) | O(L) |
| top gadgets | O(L^{1/4}ln L) | O(L^{1/4}ln L) |
| self-leg −G of F_{f,m}: count ≍ B_mG_m/D_m ≍ B_mB_u^{(m−u)/8}/(B_{u+1}⋯B_{m−1}) ≤ B_m/4: a fraction of one core | B_m × 1/B_m = O(1) | O(L) |
| self-leg −g₀ of H_m: count ≤ CG·U_m/B_{m−1} ≤ 1, a fraction; binary digits of the sibling index as in (D). At the top levels the count is ≤ C·U_m/B_{m−1} ≤ CL^{1/4} (m = L−1) and o(1) for m ≤ L−2; use O(1+count/B_m) cores | O(ln B_m+B_m ln L)/U_m = O(1) | O(L) |
| H_m ↔ level j: T₁(t_m+ln B_m)(1/B_j+1/U_m), T₁ = 1 below the top, T₁ = U_m ≤ B_j for the O_ε(1) pairs of top levels | below the top C(t_m+ln B_m)(1/B_j+1/U_m); top C·t_m = O_ε(ln L) | O(L²·L^{−3/2}ln L+L·L^{−5/4}ln L+ln L) = O(L) |
| fillings, drivers, twins: Section 8 | | O(Λ) |

(t_m/B_j ≤ L^{−4} for j ≥ u on the rising levels; on the falling levels t_m ≤ C_ε ln B_j for m > j. ln B_m ≤ C_εt_m for m < L−1, since t_m ≥ log₂B_{m+1}; and ln B_{L−1} ≤ U_{L−1}/L.) **Total O(LG) = O(Λ)**, with a constant independent of C_K, C_v, C_m.

*Number of nodes.* All structural nodes except the b_i have at least L³ sources or at least L³ targets in v ∪ ⋃A (the sets of copies used for fractions and rotations have ≥ D_m^{1/4} elements, the leaves ≥ J). So there are ≤ CΛM/L³ = o(M) of them, and ν ∈ [6,C₂] is possible as in [S].


## 8. Class-constant modes
This is [S], Section 6, with k = O(L) classes, Λ = L·G = L^{1+χ}, and Õ(X) := ≤ M^{Cε}X. The formulas are the same, with the following changes.

*Design data (6.0).* m ≍ C_mΛ, h ≈ g/2, g ≍ m, K ≍ C_KΛ, m̂ = m+2k. τ_j = 1/(50L)+(1/300)(4/5)^{L−1−l} (Στ_j ≤ 1/5), λ_j = η_jg/(100L)·(1+o(1)) with gaps ≥ M^{−Cε}. Required average counts: τ_jg for i ≠ j and (τ_j−1/(100L))g ≥ g/(100L) ≍ C_mΛ/(100L) = C_mG/100 for i = j. The structural average counts are smaller: an insulated leg gives τ ≤ c below the top levels; a plain leg gives (group sum)/(B_mn_{m+1}), which is O(1) for m < L−d_ε. For targets j in the top levels (L−l ≤ d_ε+2) τ_jg ≥ c_εC_mΛ, and the structural numbers are at most: gadgets ≤ C·L^{1/4}B_m·B_m/(B_mn_{m+1}) ≤ CL^{3/4}; legs x → H_m: T₁/B_m ≤ U_m/B_m ≤ CL^{5/4}/L^{1/2} = CL^{3/4}, at most O_ε(1) of them; −g₀: O(L^{1/4}). All are o(Λ). The rest is filled up by F nodes, O(Λ) arcs for each neuron.
 ρ_v, ρ^sh_j = O(Λ); ρ_v−ρ^sh_j ∈ [C_vΛ,2C_vΛ]; ρ′\_j ≥ 2(ρ_v−ρ^sh_j), raised with o′\_j so that the numbers c_j = ρ′\_jη_j/λ_j ≍ ρ′\_jL/(C_mΛ) have pairwise ratios ≥ 1+c_ε. Structural values: ≍ GB_l or B_l for S, F, A_l and ≤ CLt_l+C_εL^{5/4}ln L+ρ′/2 for H_l. *Separation.* Call j *large* if its structural value is ≥ ln M. All H_l with l on a rising level are large, since t_l ≥ c ln M there. Among the classes that are not large, ln B_l and ln t_l change from level to level by amounts ≥ c_ε, so at most C(ε) of them lie in an interval [a,2a) with a ≥ CC_vΛ, and at most C(ε) classes have structural values ≤ CΛ. Go through the classes in increasing order and raise ρ′\_j so that c_j is ≥ (1+c_ε) times the previous one if j is not large or is the first large class, and ≥ (1+1/L²) times the previous one for the other large classes. There are O(L) large classes, so they are raised by a factor ≤ 2; the others by a factor ≤ C(ε). Σ_jη_jρ_j = O(Λ).
 For large j: η_j ≤ CL²/ln M (S, F, A: value ≤ CGB_j; H_j: value ≤ C(Lt_j+L^{5/4}ln L) and U_j ≥ cL^{3/2}t_j, as large classes are not top classes), and we also require ι_j ≥ L⁵. This costs Ση_jL⁵ ≤ CL⁸/ln M = o(1).
 ι_j ≥ C_bm, e_v, Ση_jι_j = O(Λ), the last one because C_bmΣη_j = o(Λ); ν ∈ [6,C₂].

*6.2 (|z| ≥ M^{1/4}).* (6.8) is diagonal: δ_j = (small)/(y+λ_j) for each j separately, so only single gaps occur, never products over the O(L) classes. All errors are ≤ k·M^{−1/4+Cε}. Near −λ_j: Re z = (ρ_j−ρ_v)η_j|X̂_j|/(2ν)+Õ(M^{−1/2}) > 0, since X̂_j = 1−2(1−τ_j)+O(Ση) < −0.9 and η_jΛ ≥ M^{−Cε}. Near −Γ\*: 2(1+H/ν)Re z = K+O(Λ) > 0 for C_K large.
*6.3.* unchanged.
*6.4.* F₀ ∈ [cΛ,CΛ], b_j ≥ (C_b−C)m, Ση_jb_j = O(Λ), a_V, a_j, C\* = O(1) as before, κ_j > 0 now. Let j be the class with the smallest |z²+c_j|/c_j. Then |z²/(z²+c_i)| ≤ C_ε·min(1,|z|²/c_i) for i ≠ j, unless i and j are both large, and then it is ≤ CL². If j is not large, the inequalities of [S] hold with C_b large depending on ε, C_m, C_v. If j is large, the sum over i of the terms with Im(W_iW̄\_j) is at most
 Cζ·[C_ε(Λ+o(1)b_j)+L²Σ_{i large}η_i(b_i+b_j+1)] ≤ Cζ·[L⁴+o(1)b_j] ≤ ¼a_Vb_jζ,
 because Ση_ib_i = O(Λ), Σ_{i large}η_i ≤ CL³/ln M and b_j ≥ L⁵/2. The other terms are as in [S]. Regions (α), (β), (γ): replace e^{±CL} by M^{±Cε}; all c_j ≤ M^{Cε}.
*6.5.* unchanged: Re z ≥ −(1−c)τ\*.

## 9. Positive solution
[S], Section 7. (7.1) with λ_j/η_j = O(C_mG) = o(Λ) gives θ_j = (1+o(1))(ρ_v−ρ^sh_j)/ρ′\_j ∈ [cΛ/ρ′\_j, 1/2+o(1)]. Nodes outside ∪N′\_j and nodes of N″\_j are positive as in [S]. Nodes of N′\_a need content < θ_a:
- *Plain legs of level m* (a = level m−1 or m; also F_{f,m} → A_{f,j}, v, and the base legs, where the content is ≤ 1/n_m resp. as in [S]): content ≤ 1/n_{m+1}.
  At top levels ρ′\_a ≤ C_ε(L^{1/4}ln L·B_l+Λ) for a of level l (S, F), B_{L−d} ≍ L^{d/2}, n_{L−d} ≍ L^{d(d+1)/4}.
  m = L−1, content ≤ 1: for a of level L−1 we have ρ′\_a ≤ CΛ and θ_a ≥ c₁ > 0; split the targets into 2/c₁ parts. For a of level L−2, ρ′\_a ≤ C(L^{5/4}ln L+Λ), so θ_a ≥ cL^{−1/4}/ln L. Its legs of level L−1 have ≤ CL^{1/4}B_{L−1}ln L ≤ CL^{3/4}ln L arcs at a source. Split their targets into CL^{1/4}ln L parts: ≤ CL ln²L arcs at a source, which is below L^{5/4}, and O(ln²L) per ring neuron.
  m = L−2, content ≤ 1/n_{L−1} ≍ L^{−1/2}: for a of level L−2, θ_a ≥ cL^{−1/4}/ln L, fine. For a of level L−3, ρ′\_a ≤ CL^{7/4}ln L and θ_a ≥ cL^{−3/4}/ln L. Its legs of level L−2 have ≤ CL^{1/4}B_{L−2}ln L ≤ CL^{5/4}ln L arcs at a source. Split their targets into CL^{1/4}ln L parts: ≤ CL^{3/2}ln²L arcs at a source, which is below L^{7/4}, and O(ln²L) per ring neuron.
  m = L−d, d ≥ 3, top levels: θ_a ≥ cL^{1−(d+1)/2−1/4}/ln L, content CL^{−d(d−1)/4}: for d = 3 the exponents are −1.25 and −1.5, for d = 4 −1.75 and −3, and the difference increases with d: fine.
  Below the top: θ_a ≥ cΛ/(GB_{m−1}) ≥ cL/B_{m−1}, n_{m+1} ≥ B_{m+1}B_{m+2} ≥ cB_{m−1}^{2/(1+ε)³} (at the border to the top levels B_{m+1}B_{m+2} ≥ cB_{m−1}^{2/(1+ε)^3}L^{−3/2}, and B ≥ L^{6/ε}): fine.
  H_{m−1} as source inside its gadget: ρ′ ≤ C(L·t_{m−1}+G·U_{m−1}+L^{5/4}ln L), and the nodes {H-cell} → {H-cell, F-cell} have content 1/(B_mn_{m+1}): for m = L−1 this is L^{−1/2} against θ ≥ cL^{−1/4}/ln L, and for smaller m the margin is larger. Its legs to S_{P,m} are split like those of S and F.
- *Insulated legs a → b,* and the nodes by binary digits for H_m (negative φ, −g₀): the node of digit depth d contains ≤ 2^{−d}τ′ of b, τ′ ≤ 1, and the nodes for the own group can contain up to the whole number of paths that lead to one cluster (for example 1/n_{L−1} ≍ L^{−1/2} of H_{L−1}, which can exceed θ_a). For every leg the contents of all nodes to which a given neuron of a points add up to the average count of the leg. Split the targets of each node whose content is too large into equal parts until the content is ≤ cΛ/ρ′\_a. For one leg this gives ≤ C·(average count)·ρ′\_a/(cΛ) additional nodes per neuron of a. The sum of the average counts over all legs starting in a is ≤ CL = o(Λ), so at most ρ′\_a/2 nodes. Ring cost ≤ Σ_aη_aρ′\_a = O(Λ).
- F_{f,m} → v: content 1/n_m. 
So x > 0, and t = t\*(1+Õ(1/M)).

## 10. Conclusion
By [S], Section 7, 1/t = (1+Õ(1/M))·4mπ₀K/((m−π₀)M) ≥ 4π₀/ℓ·(1+o(1)). Take π₀ larger than 10 and than the constant C₁′ of Section 6, which does not depend on π₀, m or K. Then all modes of Section 6 satisfy Re z > −1/t, and those of Section 8 satisfy Re z ≥ −(1−c)τ\* > −1/t. So (S) and (P) hold. Further t ≍ M/K ≍ M/Λ, n ≍ M, and cL ≤ ln ln n ≤ CL with c, C depending on χ. So q\*(n) ≥ t−1 ≥ c·n/(ln ln n)^{1+χ}. Applied with χ/2 in place of χ this gives the theorem.

*All large n.* Fix L and let ε′ run from ε/2 to ε in Section 1. All k_l = log₃B_l of the chain levels are nondecreasing in ε′. So one can go from the first profile to the last one by steps in which a single k_l increases by 2, and every intermediate profile satisfies the conditions of Section 1 with other constants. Each step multiplies M by 9. Here K, J, the base and the top levels stay fixed. At the end ln M ≥ (1+ε)^{L/4−C_ε ln L}, at the beginning ln M ≤ (1+ε/2)^{L/4+C_ε ln L}, so the ranges for L and L+1 overlap. So the values of M obtained have ratios ≤ 9 between neighbours, and ν ∈ [6,C₂] with C₂ ≥ 100 gives every large n. ∎

## 11. Checks by computer
The proof does not use them.
- `lnln2_lower_bound_check.py`: Lemma 1, the toy spectrum of Section 5, the ring modes and the links from 0/1 nodes. These parts are the same here.
- `lnln1_lower_bound_check.py`, part 1: one block of Lemma 1\* built from the formulas of A.3 and A.4, for a_i = 1. For r = 120, G = 20 the determinant agrees with the prescribed polynomial at two points with relative error below 10⁻²⁷⁰. With G = 20, s = 8 the largest negative entry of row A is 1.39, 1.43, 1.45 for r = 474, 970, 1970, and row B stays below 10⁻⁴. So the loss per cell is 0.0029, 0.0015, 0.00074: it falls like 1/r with G fixed.
- Part 2: the whole matrix S for G = 30, s = 7, a_i ∈ {1, 3/4}: one block (N = 50), two linked blocks (N = 100) and, with the option `--long`, three (N = 240, about 80 s). det(λ−S) = p(λ) at two points with relative error below 10⁻¹²⁰.
- In these examples T is often shorter than the T ≥ r of A.2. T ≥ r is needed to keep row B small: with much shorter T its entries can become huge, although the determinant is still right.
