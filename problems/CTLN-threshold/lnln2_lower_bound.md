# q\*(n) ≥ c·n/(ln ln n)² for large n

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 1 January 2027. Hand proof. A second run of Claude re-derived it; it found errors in earlier drafts, and the corrections are included. Not in Lean. No mathematician has read it. No complete network of this kind has been built, because it would be far too large.**

[S] is `sqrtlog_lower_bound.md` (q\* ≥ c·n/√(ln n)). Its Reduction, conditions (P), (S), notation (two-step counts, mode number, Ξ, e_m, Δ, c′) and auxiliary neurons (p, r, q_j, r′\_j, r″\_j, drivers, fillings, twins) are used. Everything that differs is written out.

**Theorem.** There are c > 0 and n₀ with q\*(n) ≥ c·n/(ln ln n)² for all n ≥ n₀.

This is a statement about growth only. Neither c nor n₀ is computed, so it says nothing about any particular n. With `upper_bound.md`, for large n, n/(ln ln n)² and n/(ln ln n)^β (β < 1/2) enclose q\*(n) up to constants.

## 0. What is new
In [S] the class of level l has size ≍ M/B_l, and B_{l+1}/B_l must be bounded, because the loop that stabilises level l−1 in mode l has a gain at most the ratio of the sizes. Here that loop runs through a chain of many siblings (Lemma 1). The chain multiplies the gain, so B_{l+1} ≈ B_l^{1+ε} is possible, and ln M grows exponentially in the number L of levels. The price is O(L) arcs per ring neuron and level: K ≍ L².

The chains are not invariant under translations, so the ring must not excite them. The legs from the classes that the ring does excite have to be *insulated*, at a cost of ≍ ln M arcs per neuron of these classes. That is affordable only for a class of relative size ≤ 1/ln M. On the other hand the ring can only work with a class A_0 of relative size ≥ c/K² (the loop ring → A_0 → ring needs arc numbers with product ≍ M/|A_0|). So the network has a *base*, levels 0,…,u, exactly as in [S] with B_l ≍ L²3^l and u ≍ L, and above it the chains.

## 1. Parameters
C, c absolute. Order of choice: Lemma 1 constants C₀, C₁; then ε (absolute, small); then the constants of [S] with Λ := L² in place of L where stated; L → ∞. δ := 1/L, G := C₀/δ.

- K ≍ C_KΛ and J ≍ L^60 powers of 2, s = 2KJ. n_l, D_l, J_l, M, ℓ from B_0,…,B_{L−1} as in [S]. All B_l are powers 3^{odd}.
- L is the total number of levels, as in the formulas of [S]. u := ⌈L/2⌉.
- *Base:* B_l ≍ C₀L²3^l for 0 ≤ l ≤ u, B_{u+1} ≍ B_u.
- *Top levels:* B_{L−d} ≍ L^d for 1 ≤ d ≤ d_ε, where d_ε = ⌈5/ε⌉.
- *Chain levels* u+1 < l < L−d_ε: choose ε′ ∈ [ε/2, ε] and let ln B_l be the minimum of (1+ε′)^{l−u−1}·ln B_{u+1} and (1+ε′)^{L−d_ε−l}·ln B_{L−d_ε}, up to an additive constant (k_l is an odd integer). The first term is the smaller one on the *rising levels*, the second one on the *falling levels*. As ln B_{u+1} ≍ L, the falling part is longer than the rising part by O_ε(ln L) levels.
- Consequences (k_l is the largest odd integer allowed). Neighbours satisfy B_l ≤ C·B_{l±1}^{1+ε} at chain levels. ln M ≤ C_εL²(1+ε)^{L/4+C_ε ln L}, hence B_u ≥ 3^{L/2} ≥ L⁴·ln M. For l ≥ u+1: B_l ≤ D_l^{2ε}, and max B ≤ M^{2ε}. ln M ≥ (1+ε/2)^{L/5}.
- t_m := ⌈log₂(2n_{m+1})⌉ ≤ C ln M.
- δ_{f,l} for 1 ≤ l ≤ u+1 as in [S] without the falling part: δ_{P,1} = 1, δ_{U,1} = 0.4, δ_l = 1/(l+1)². G_{f,0} ≈ κ₀s, 2κ₀s, G_{f,l} = (1+δ_{f,l})p_{f,l−1}, p_{f,l} = G_{f,l}(B_l−1).

## 2. Network
**Classes** (f ∈ {P,U}): v; A_{f,l} for 0 ≤ l ≤ u; F_{f,m} for u < m < L; S_{f,m} for u+2 ≤ m < L; H_m for u+3 ≤ m < L. Put S_{f,u+1} := F_{f,u+1}. A class of level m has σ copies for each level-m cluster (and half). |class|/M = η: ≍ 1/B_m, for H_m 1/U_m with U_m ≍ L^{3/2}t_m. Number of tree classes k = O(L), Ση = O(L^{−1/2}).

**Legs.** A leg a → b (levels j, l; m = max(j,l)) is a set of nodes with sources in a and targets in b. Its effect is described by the count of paths from a neuron of a to the copies of b at a cluster. We call the level-m clusters in one level-(m+1) cluster siblings (for m = L−1: all 2B_{L−1} clusters of both halves).
- *Plain leg:* paths only inside the sibling group; the number of paths from a neuron into the group is the same for all neurons of a.
- *Insulated leg:* a plain leg with group sum τ·B_m, plus τ paths to (the average over the copies of) every level-m cluster of every other group. For this number the 2n_{m+1} groups in binary. For d = 1,…,t_m and each prefix of length d take nodes whose sources are the groups with this prefix and whose targets are the groups with the same first d−1 digits and a different d-th digit. Each other group is met for exactly one d. A share τ < 1 per cluster is obtained by rotation over the copies of the TARGET class (the class of level m, which has σ_m ≥ D_m^{1−2ε}/2 ≫ B_m copies; the source class may have far fewer. The legs H_m → x are the exception, see below): the copies of b are divided by an index c₁ into B_m equal parts, and the sources at the siblings with number ρ in their group are joined to the copies with c₁ = ρ + const. So a neuron of a has one arc, and a neuron of b has one arc, for each digit depth (times the multiplicity). 
- *Insulated legs H_m → x, level of x below m.* Here x may have too few copies. The copies of H_m get a third coordinate c₃ with B_m values, and no node that points into H_m distinguishes values of c₃ (it contains all of them or none for each c₁). So ξ on H_m does not depend on c₃. *Positive* count φ ≤ 1 on the own cluster: one node for each cluster, and for every other group the average φ/B_m by binary digits of the group as above, where the neurons of H_m with c₃ = κ are joined to the siblings with number κ of the other groups. *Negative* count: φ at every cluster except the own one, by binary digits of the number of the cluster (Section 3, (D)), and in addition the average φ/B_m at every cluster of the own group: the neurons of H_m with c₃ = κ are joined to the sibling with number κ of their own group, one arc at each end. So every group has the sum φB_m, and the leg acts as −φ on mode m and as 0 on all other modes. In both cases φ is the fraction of pointing copies, and the cost is ≤ 2·ln(4n_{m+1}B_m)+2 arcs at each end.
- *Fractional strengths:* only the SOURCE copies with c₂ in a given set are joined, for all values of c₁. c₁, c₂ are independent coordinates of the copy index, and every node that points into a class contains, for each c₁-value involved, all values of c₂. (ξ may depend on c₁. This does not matter, because all legs out of a class use full ranges of c₁, hence only the sum over c₁.) So for z ≠ 0 the left eigenvector ξ below does not depend on c₂, and the sum of ξ over a pointing set is a fixed multiple of the sum over all copies.

**Reduction to ξ.** With twins (as in [S]) and fillings all neurons of a class A_j have the same ρ_j, the same ρ′\_j and the same number of two-step paths into each whole class. This is all that is needed (the finer partition into equivalence classes used in [S] is not): for z ≠ 0 eliminate the nodes in (S). The resulting operator 𝒯(z) on v, the A_j and the auxiliary neurons maps class-constant vectors to class-constant vectors. So a solution u is class-constant (Section 8), or 𝒯(z) is singular on the quotient, and then there is ξ ≠ 0 with sum 0 on v and on each A_j and ξᵀ𝒯(z) = zξᵀ. Extended by ξ_node = z^{−1}Σ_aξ_aN_{a,node} (and 0 on the auxiliary neurons, because Σξ_aρ_a = Σξ_aρ′_a = 0) it satisfies ξᵀN = zξᵀ. Two kinds of twins are used. (a) For copies that do not point (c₂ outside the given set): fixed targets as in [S]. Their sources are the same values c₂ at every cluster, so Σξ over the sources is a multiple of the class sum, 0. (b) In the gadgets the numbers of arcs depend on the sibling (place in the chain, reference sibling), but the numbers of paths into each class do not, by the equal row sums. The missing arcs go to nodes of N′\_j that have no targets in v or in any A (only the arcs of the driver to r and r′\_j). They change nothing but ρ_j, ρ′\_j. Filling nodes are seen by all neurons of a class or of none, so they contribute Σξ = 0.

**Effect in the modes.** In mode i the cluster sums Ξ at level m vanish for i < m and are equal for all siblings for i > m. So (2.1) *every leg of level m gives 0 in modes < m; an insulated leg gives 0 in all modes ≠ m.*

**List.**
1. *Base:* everything between v and A_{f,0},…,A_{f,u} as in [S]. In the notation of [S] F_{f,u+1} plays the part of A_{f,u+1}: −G_{f,u+1}; A_{f,u} → F_{f,u+1} with count R_{u+1} = 16w_{u+1}, but insulated (average 4); F_{f,u+1} → A_{f,j} (j ≤ u), → v.
2. *Ring servers* F_{f,m}, m ≥ u+2: A_{f,u} → F_{f,m} insulated, count T₁ ≤ B_u^{1/2} on the own cluster. F_{f,m} → A_{f,j} for every j ≤ u, and F_{f,m} → v, count −1 on the own cluster (plain; fraction C_{m,j}, c_{f,m} ≤ 1 of the copies): one node for each level-m cluster, sources = the pointing neurons of F_{f,m} at all siblings, targets = all neurons of A_{f,j} (or v) of the cluster. −G(F_{f,m}) on F_{f,m}: plain self-leg, count 0 on the own cluster and ≍ B_mG(F_{f,m})/D_m on the siblings; a fraction of one Paley core e_{f,m} of [S] (Section 7).
3. *Gadget m* (m ≥ u+2, f): classes of level m−1 (for P: S, H, F; for U: S, F) and S_{f,m}. Legs inside level m−1 (plain), S_{f,m} → level m−1 (plain), S_{f,m} → S_{f,m} (plain), level m−1 → S_{f,m} (insulated). Section 3.
4. H_m ↔ every class F, S, H of levels u+1,…,m−2: insulated both ways. −g₀ on H_m. Section 4.

## 3. The chain gadget
**Lemma 1.** There are absolute C₀, C₁: for 0 < δ ≤ 1/10, κ ∈ {1,2,3}, N ≥ 2, G = C₀/δ and a_1,…,a_h ∈ [0,1], h = κN, there is a real (h+N)×(h+N) matrix S = [[A, E₁],[E₂, Λ]] with: A has diagonal a_i and subdiagonal G; E₁ has one entry 1, in the first row and last column; E₂ is zero outside its first row, and its entries have Σ|e_j| ≤ C₁G^{−N/2}; Λ has subdiagonal G and ≤ C entries per row; the negative entries of Λ have sum of absolute values ≤ Σa_i+C₁δN; the eigenvalues of S are h+N equally spaced points of [−δ,−δ/2]; every real S′ with max|S′−S| ≤ G^{−C₁N} has h+N simple real eigenvalues in [−2δ,−δ/4].

*Proof.* Let −y_i be the prescribed eigenvalues, p(λ) = ∏(λ+y_i), q(λ) = ∏(λ−a_i), P = polynomial part of p/q (monic, real, degree N).
(1) With x = 1/λ, P corresponds to the terms of degree ≤ N of F(x) = ∏(1+y_ix)/∏(1−a_ix), whose coefficients are bounded by those of (1+x)^{4N}(1−x)^{−3N}. For |x| ≤ r₀, r₀ absolute, the rest of the series is smaller than |F|, and F ≠ 0. So the zeros λ_k of P satisfy |λ_k| ≤ R₀ := 1/r₀. Comparing coefficients: Σλ_k = −Σa_i−Σy_i.
(2) Let μ be the mean of the λ_k, μ ≤ 0. Order the real zeros and the conjugate pairs so that the partial sums of Re λ_k−μ stay in [−4R₀,4R₀], and cut into consecutive groups of r to 2r+1 zeros. The group means d are real and ≤ μ+8R₀/r. If Σa_i ≥ N/2, then μ ≤ −1/2 and with r = 16R₀ all d ≤ 0. [In the application one class has all a_i = 1, so Σa_i ≥ N.]
(3) A group of ρ zeros with mean d has ∏(λ−λ_k) = (λ−d)^ρ−Σ_{j≥2}c_j(λ−d)^{ρ−j}, |c_j| ≤ C, c_j real. Take the block with diagonal d, subdiagonal G, first row c_j/G^{j−1} in column j. Link the blocks by G. Then Λ has characteristic polynomial P; negative entries: Σ|d| = Σa_i+Σy_i, and ≤ C/G per group from the first rows. 
(4) Expanding along the only cycles through E₁, E₂ (service cell 1 → unstable j → … ) gives det(λ−S) = qP−Σ_je_jG^{N+j−2}∏_{i>j}(λ−a_i). Since qP−p has degree ≤ h−1, the e_j are determined as Newton (divided) differences of qP−p with nodes a_h,…,a_1. On |λ| = 2 we have |qP−p| ≤ C^N and |λ−a_i| ≥ 1, so |e_j| ≤ C^NG^{2−N−j}, and Σ|e_j| ≤ 2C^NG^{1−N} ≤ C₁G^{−N/2}, if C₀ is large.
(5) At the midpoints between neighbouring −y_i, at −2δ and at −δ/4, |p| ≥ (cδ)^{h+N}, with alternating signs. By Hadamard the determinant changes by at most (CG)^{h+N}max|S′−S| (≤ G^{−cC₁N}). As δ = C₀/G, the signs are kept. ∎

*Example checked by computer:* (N,δ,G) = (8,.1,200), (12,.1,200), (12,.02,1000), (18,.05,400): the mean of the negative entries is 1.160, 1.161, 1.032, 1.081.

**Realisation.** Sibling group of level m, B_m siblings. All but one (the reference sibling) are divided into chains of N or N+1 siblings, where N is the smallest integer ≥ 2 with G^{N/2} ≥ C·max(B_{m−1},U_{m−1},B_m)². (So N ≤ C ln B_m/ln G, N² < B_m, and G^{−C₁N} ≥ B_m^{−C}.) In each chain the cells (class, sibling) of level m−1 are the unstable cells, ordered S first, then H, then F; the cells of S_{f,m} are the service cells. Unit of strength: ψ·D_m, ψ := ψ_{f,m−1} (Section 5). 

In Lemma 1 columns are sources and rows are targets (the matrix acts on ξ). Two-step counts are written with the source as row. So let X be the block diagonal matrix of the transposed matrices Sᵀ, without the diagonal of A (this is supplied by lower levels). For a pair of classes a → b let X_{iq} be the entry for source i ∈ a and target q ∈ b. We realise a matrix T ≥ 0 with 
(3.0) T_{iq} = X_{iq}+t_q for every i and every q ≠ reference sibling, where X = 0 for i = reference sibling, and T has equal row sums.
Modulo functions constant on each class such a T acts as X: for f with f(ref) = 0, (Tf)(i)−(Tf)(ref) = Σ_qX_{iq}f(q). On vectors ξ with sum 0 on each class it acts by the dual. The row sums are made equal by the numbers in the reference column; they are ≤ the largest row sum of the other columns.

Conversion of entries into counts: an entry 1 is a count 2B_{m−1}ψ for paths inside level m−1 (one path has strength D_{m−1}/2 = D_m/(2B_{m−1})), 2B_mψ for S_{f,m} → S_{f,m}, with 2U_{m−1} for paths inside H_{m−1}; for the two cross legs the product of the counts is 4B_{m−1}B_mψ² (or with U_{m−1}) times the product of the entries.

(P) *Positive entries* (the G's, E₁, corrections): a count k at (i,q) is k nodes {all copies of i} → {all copies of q}, the last one with a fraction of pointing copies. The reference column: nodes {i : missing number ≥ k} → reference sibling.
(C) *Negative entries of Λ.* These are the diagonal entries d (source q, target q) and c_j/G^{j−1} (source: cell j of a block, target: the first cell of the block, j ≤ C). Treat the diagonal and each j separately. Each is given by numbers a_q ≥ 0 for q in a set Q of targets, and a label x(q), the source with the negative entry −a_q. Let A be the Paley core of order B_m, A(𝐉−A)ᵀ = w(𝐉−I), w = (B_m+1)/4. Take B_m nodes with arcs source i → ν iff A(i,ν) = 1, ν → target q iff A(x(q),ν) = 0. The count from i to q is w if i ≠ x(q) and 0 if i = x(q), for every function x and every set Q, with at most B_m arcs at each neuron. Round a_q up to a multiple a′\_q of a number ≍ δ and write it in binary: for each digit 2^{−k} ≥ cδ one core (O(1) cores if k ≤ 0), with Q_k = {q : digit k of a′\_q is 1} and a fraction ≍ 2^{−k} of pointing source copies. The differences a′\_q−a_q ∈ [0,Cδ) at (x(q),q) are added by (P). So t_q = Σa′\_q, and the cost is O(B_m ln L) arcs at a neuron of S_{f,m}. Each digit (each pointing set) gets its own reference column: the missing number of source i is w·#{q ∈ Q_k : x(q) = i} ≤ w, as x is injective on Q.
(D) *Negative entries of E₂*, leg level m−1 → S_{f,m}. Source: the unstable cells j of a chain; target: the service cell 1 of this chain. The choice of N gives, when E₁ is realised with count T₂ ≤ 1, counts ≤ c for all e_j. Let t be the largest count that belongs to an |e_j|. Sources in other chains: count t by binary digits of the number of the chain (for each depth d and each prefix: sources = the chains with this prefix, targets = the cells 1 of the chains with the same first d−1 digits and a different d-th digit; each source outside the chain of q meets q for exactly one d). Sources in the own chain: count t+(count of e_j) ≥ 0 by (P). The reference sibling counts as one more chain. All counts are ≤ 1, so they are fractions of pointing copies. Cost ≤ ln(2B_m)+C·N arcs.

The legs level m−1 → S_{f,m} are made insulated, with group sum ≤ cB_m, so τ ≤ c.
*Equal numbers of arcs.* The number of arcs of a source i depends on its place. The differences are filled up as in Section 2, (b); copies that do not point get twins, whose number of paths into the class is the common row sum.
Arcs of one neuron: O(G·B_{m−1}+ln B_m) in S, F of level m−1, O(G·U_{m−1}+ln B_m) in H_{m−1}, O(G·B_m+B_m ln L) in S_{f,m}: per ring neuron O(G) = O(L).

**Group sums** (strengths in modes > m). 
(3.1) S_{f,m} → S_{f,m}: Σ_qt_q+(largest row sum of the positive entries) ≤ B_m·ψD_m(1+Cδ+CG/B_m), by the bound for the negative entries in Lemma 1. This is the rate of S_{f,m} in modes > m: ψ_{f,m}D_{m+1} with ψ_{f,m} ≤ ψ(1+Cδ+CG/B_m)+(sum of the small a's).
(3.2) inside level m−1: only S → S, H, H → H, F, F → F (chain order), ≤ CG·D_m, positive. 
(3.3) S_{f,m} → level m−1: positive. Below the top levels E₁ has one entry in each chain, so the group sum of the counts is ≤ 1. At the top levels it is ≤ B_mT₂ with the T₂ below.
(3.4) level m−1 → S_{f,m}: 0 by insulation.

*Top levels* (m ≥ L−d_ε+1; B_{m−1}/B_m ≍ L). No chain: every sibling is served alone, with the matrix [[diag(a), b],[γ, −g₀]], g₀ = Σa+δ′, δ′ a small constant, and eigenvalues −y_0 ≈ −δ′ and −a_x for the small rates a_x. Residues as in Lemma 2 (here p(a)/∏(a−a′), bounded by C·a_x for the small a_x). Here no reference sibling is needed: each leg has one number on the own cluster and one on the siblings; negative numbers are realised by (C) with label x(q) = q. Counts T₁, T₂ ≤ C√(B_{m−1}B_m), i.e. ≤ C√L·B_m; so ≤ C√L cores or C√L·B_m nodes for each cluster, cost ≤ C√L·ln L per ring neuron. For m = L−1 the siblings are in two halves, and the cores between the halves are those of [S]. (3.1)–(3.4) hold with Cδ replaced by δ′ and G/B_m by 0; τ ≤ C√L.

## 4. The servers H_m
**Lemma 2.** Let p_1 < … < p_k, N₀ upper triangular with diagonal p_x and entries (N₀)_{xy} ≥ 0 (x < y), γ_x > 0, g₀ ≥ 4Σp_x. There is exactly one b such that [[N₀, b],[γ, −g₀]] has the eigenvalues −p_x and −g₀+2Σp_x. With κ_x = (p_x+g₀−2Σp)·2p_x·∏_{y≠x}(p_x+p_y)/(p_x−p_y) and V the unipotent matrix of eigenvectors of N₀,
 |b_x| ≤ Σ_{y≥x}|κ_y|·min(V_{xy}/γ_y, 1/γ_x).
*Proof.* det/∏(λ−p) = λ+g₀−Σ_y(γV)_y(V^{−1}b)_y/(λ−p_y). So (γV)_y(V^{−1}b)_y = −κ_y up to sign, and b = V·(κ_y/(γV)_y). V ≥ 0 because p_y > p_x for x < y. Hence (γV)_y ≥ max(γ_y, γ_xV_{xy}). ∎

*Use in mode m.* The classes F, S, H of levels u+1,…,m−2. In modes > i+1 the rates of the classes of level i are: for S the sum (3.1)+(3.2), for H, F the self-leg plus the links (3.2), everything ≤ CG·D_{i+1} (≤ C·D_{i+1} at top levels). On the legs S → S, H → H, F → F of level i+1 (plain) we add constants to the group sums, which change nothing in modes ≤ i+1. So we arrange: the rates of F_P, H, S_P, F_U, S_U of level i (without H if i ≤ u+2) are in ratios 1:2:4:8:16 and of size ≍ G·D_{i+1} (≍ D_{i+1} at top levels). This costs O(G) arcs per ring neuron. From level to level they grow by factors ≥ cB_{i+1}/G, at least cL. In Lemma 2 columns are sources. In this form the entries of N₀ are the legs S_{f,i} → level i−1, by (3.3), and inside a level S → H → F and S → F, by (3.2); in each case the source has the larger rate. So N₀ is upper triangular in the order of the rates. The products in κ_y are bounded, and |κ_y| ≤ C·p_yg₀. N₀ contains (3.2), (3.3) for gadgets ≤ m−1; all other legs between these classes vanish in mode m by (2.1). g₀ := 4Σp ≤ CG·D_{m−1}: the G disappears for top levels.

*Sizes.* Path counts T₁ (x → H_m) and φ (H_m → x, signed, own against average): γ_x·b_x = T₁φ·D_m²/(4B_jU_m), j the level of x. By Lemma 2 with y = x,
 (4.1) T₁φ ≤ C·G²·U_mB_j/(B_{j+1}⋯B_{m−1}·B_{m−1}) (without G² at top levels).
Below the top levels (j < L−d_ε) the right side is ≤ c, since B_{m−1} ≥ cB_{m−2}^{1/(1+ε)} and B_{m−1} ≥ L^{d_ε−2}, or j is smaller than m−2 and there are more factors. There take T₁ = 1. For j ≥ L−d_ε take T₁ = min(U_m,B_j). The right side of (4.1) is largest for m = L−1, j = L−3: CL^{3/2}ln L·L³/L⁴ = CL^{1/2}ln L. So φ ≤ CL^{−1}, and for smaller j at these levels also φ ≤ C/L.
*Other y.* A class y of level > j contributes to b_x at most |κ_y|V_{xy}/γ_y. For y = S_{f,j+1}: V_{xy} ≤ 2·(strength of (3.3))/p_y. Converted into counts this adds to φ at most C·(T₂/B_{j+1})·φ̂_y at top levels, where φ̂_y = (right side of (4.1) for y)/T₁(y), and even less below (group sum 1 in place of B_{j+1}T₂). As T₂/B_{j+1} ≤ C√L and φ̂_y ≤ C/L, this is ≤ CL^{−1/2}. Paths through more levels have an additional factor ≤ C√L·(p_z/p_y) ≤ CL^{−1/2} for each intermediate class z, as rates of different levels differ by ≥ cL. Inside a level V = O(1). So 0 ≤ |φ| ≤ c in all cases.

## 5. Rates and spectrum of the autonomous part
Let a class F, S, H of level j in a mode i > j be called *autonomous*.

**Rates.** F_{f,m}, m ≥ u+2: −G with G(F_{f,m}) := p_{f,u}R^{m−u}, R := B_u^{1/8}. H_m: g₀ ≤ CG·D_{m−1}. In units D_{m+1} their rates in mode m+1 are ≤ CR^{m−u}/(B_{u+1}⋯B_{m−1}) and ≤ CG/B_{m−1} (≤ C/B_{m−1} at the top). Their sum over m is o(1). By (3.1) ψ_{f,m} ≤ ψ_{f,u+1}·∏(1+Cδ+CG/B)+o(1) ≤ C for all m.

**Claim.** Modulo class constants the spectrum of the autonomous part consists of the numbers −y_iψD_m (gadgets) and those of Lemma 2; all real, negative, simple inside each block.
*Proof.* Order the components (class, mode) as follows. By the equal group sums a leg of level m maps mode i < m to 0 and functions of mode > m may produce components of mode m, but not conversely. So the matrix is block triangular with respect to the mode. In mode m: a class of level m−1 or S_{f,m} receives only from its gadget m [S_{f,m} reads only level m−1 and itself; level m−1 is read by nothing in mode m except S_{f,m}, and by H_{m′}, m′ ≥ m+1, which acts in mode m′ only]. The classes of levels ≤ m−2 and H_m form the second block; (3.3) for gadget m−1 joins it to the first block in one direction. F_{f,m} and the A_{f,j} in mode m belong to the ring part. It acts on no autonomous component: the only legs from it to other classes are the insulated legs A_{f,u} → F_{f,m′}, which act in mode m′ only, where F_{f,m′} is not autonomous, and the legs of F_{f,m} to S_{f,m+1}, H_{m′}, which act in modes > m. ∎
*Rounding.* Strengths are multiples of (number of copies)^{−1} ≤ D_m^{−1/2} relative, which is below all tolerances (G^{−C₁N} ≥ B^{−Cε}; in Lemma 2 the relative tolerance is ≥ (L·B_{m−1}U_m)^{−C}; this is where B ≤ D^{2ε} is used).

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
| F_{f,m} → A_{f,j}, j ≤ u: target 1 × η_j, source B_m × 1/B_m | O(1) for each pair (m,j) | O(L²) |
| A_{f,u} → F_{f,m}: own cluster T₁(1/B_u+1/B_m); other groups t_m(1/B_u+1/B_m)·(T₁/B_m+1) | o(1)+t_m/B_m | O(L) |
| gadget links, column constants (C) and added constants, m ≥ u+2 below the top | O(G)+O(ln L) = O(L) | O(L²) |
| cross legs of the gadgets, counts ≤ 1, with insulation | (ln B_m+t_m)(1/B_m+1/B_{m−1}) = o(1) | O(L) |
| top gadgets | O(√L ln L) | O(√L ln L) |
| self-leg −G of F_{f,m}: count ≍ B_mG_m/D_m ≍ B_mB_u^{(m−u)/8}/(B_{u+1}⋯B_{m−1}) ≤ B_m/4: a fraction of one core | B_m × 1/B_m = O(1) | O(L) |
| self-leg −g₀ of H_m: count ≤ CG·U_m/B_{m−1} ≤ 1, a fraction; binary digits of the sibling index as in (D) | O(ln B_m)/U_m = O(1) | O(L) |
| H_m ↔ level j: T₁(t_m+ln B_m)(1/B_j+1/U_m), T₁ = 1 below the top, T₁ ≤ min(U_m,B_j) for the O_ε(1) pairs of top levels | below the top C(t_m+ln B_m)(1/B_j+1/U_m); top C·t_m = O_ε(ln L) | O(L²·L^{−1}) = O(L) |
| fillings, drivers, twins: Section 8 | | O(Λ) |

(t_m/B_j ≤ L^{−4} for j ≥ u on the rising levels; on the falling levels t_m ≤ C_ε ln B_j for m > j. ln B_m ≤ C_εt_m for m < L−1, since t_m ≥ log₂B_{m+1}; and ln B_{L−1} ≤ CL^{−1}U_{L−1}.) **Total O(L²) = O(Λ)**, with a constant independent of C_K, C_v, C_m.

*Number of nodes.* All structural nodes except the b_i have at least L³ sources or at least L³ targets in v ∪ ⋃A (the sets of copies used for fractions and rotations have ≥ D_m^{1/4} elements, the leaves ≥ J). So there are ≤ CL²M/L³ = o(M) of them, and ν ∈ [6,C₂] is possible as in [S].


## 8. Class-constant modes
This is [S], Section 6, with k = O(L) classes, Λ = L², and Õ(X) := ≤ M^{Cε}X. The formulas are the same, with the following changes.

*Design data (6.0).* m ≍ C_mΛ, h ≈ g/2, g ≍ m, K ≍ C_KΛ, m̂ = m+2k. τ_j = 1/(50L)+(1/300)(4/5)^{L−1−l} (Στ_j ≤ 1/5), λ_j = η_jg/(100L)·(1+o(1)) with gaps ≥ M^{−Cε}. Required average counts: τ_jg for i ≠ j and (τ_j−1/(100L))g ≥ g/(100L) ≍ C_mL/100 for i = j. The structural average counts are smaller: an insulated leg gives τ ≤ c, at top levels ≤ C√L ln L; a plain leg gives (group sum)/(B_mn_{m+1}), which is O(1) except for m = L−1 and m = L−2, where it is ≤ CL^{3/2}, and there τ_jg ≥ cC_mL². The rest is filled up by F nodes, O(Λ) arcs for each neuron.
 ρ_v, ρ^sh_j = O(Λ); ρ_v−ρ^sh_j ∈ [C_vΛ,2C_vΛ]; ρ′\_j ≥ 2(ρ_v−ρ^sh_j), raised with o′\_j so that the numbers c_j = ρ′\_jη_j/λ_j ≍ ρ′\_j/(C_mL) have pairwise ratios ≥ 1+c_ε. Structural values: ≍ GB_l or B_l for S, F, A_l and ≤ CLt_l+ρ′/2 for H_l. *Separation.* Call j *large* if its structural value is ≥ ln M. All H_l with l on a rising level are large, since t_l ≥ c ln M there. Among the classes that are not large, ln B_l and ln t_l change from level to level by amounts ≥ c_ε, so at most C(ε) of them lie in an interval [a,2a) with a ≥ CC_vΛ, and at most C(ε) classes have structural values ≤ CΛ. Go through the classes in increasing order and raise ρ′\_j so that c_j is ≥ (1+c_ε) times the previous one if j is not large or is the first large class, and ≥ (1+1/L²) times the previous one for the other large classes. There are O(L) large classes, so they are raised by a factor ≤ 2; the others by a factor ≤ C(ε). Σ_jη_jρ_j = O(Λ).
 For large j: η_j ≤ CL²/ln M (S, F, A: value ≤ CGB_j; H_j: value ≤ C(Lt_j+Λ) and U_j = L^{3/2}t_j), and we also require ι_j ≥ L⁵. This costs Ση_jL⁵ ≤ CL⁸/ln M = o(1).
 ι_j ≥ C_bm, e_v, Ση_jι_j = O(Λ), the last one because C_bmΣη_j = o(Λ); ν ∈ [6,C₂].

*6.2 (|z| ≥ M^{1/4}).* (6.8) is diagonal: δ_j = (small)/(y+λ_j) for each j separately, so only single gaps occur, never products over the O(L) classes. All errors are ≤ k·M^{−1/4+Cε}. Near −λ_j: Re z = (ρ_j−ρ_v)η_j|X̂_j|/(2ν)+Õ(M^{−1/2}) > 0, since X̂_j = 1−2(1−τ_j)+O(Ση) < −0.9 and η_jΛ ≥ M^{−Cε}. Near −Γ\*: 2(1+H/ν)Re z = K+O(Λ) > 0 for C_K large.
*6.3.* unchanged.
*6.4.* F₀ ∈ [cΛ,CΛ], b_j ≥ (C_b−C)m, Ση_jb_j = O(Λ), a_V, a_j, C\* = O(1) as before, κ_j > 0 now. Let j be the class with the smallest |z²+c_j|/c_j. Then |z²/(z²+c_i)| ≤ C_ε·min(1,|z|²/c_i) for i ≠ j, unless i and j are both large, and then it is ≤ CL². If j is not large, the inequalities of [S] hold with C_b large depending on ε, C_m, C_v. If j is large, the sum over i of the terms with Im(W_iW̄\_j) is at most
 Cζ·[C_ε(Λ+o(1)b_j)+L²Σ_{i large}η_i(b_i+b_j+1)] ≤ Cζ·[L⁴+o(1)b_j] ≤ ¼a_Vb_jζ,
 because Ση_ib_i = O(Λ), Σ_{i large}η_i ≤ CL³/ln M and b_j ≥ L⁵/2. The other terms are as in [S]. Regions (α), (β), (γ): replace e^{±CL} by M^{±Cε}; all c_j ≤ M^{Cε}.
*6.5.* unchanged: Re z ≥ −(1−c)τ\*.

## 9. Positive solution
[S], Section 7. (7.1) with λ_j/η_j = O(C_mL) = o(Λ) gives θ_j = (1+o(1))(ρ_v−ρ^sh_j)/ρ′\_j ∈ [cΛ/ρ′\_j, 1/2+o(1)]. Nodes outside ∪N′\_j and nodes of N″\_j are positive as in [S]. Nodes of N′\_a need content < θ_a:
- *Plain legs of level m* (a = level m−1 or m; also F_{f,m} → A_{f,j}, v, and the base legs, where the content is ≤ 1/n_m resp. as in [S]): content ≤ 1/n_{m+1}.
  m = L−1: θ_a ≥ c₁ > 0 for the level L−1 and for H_{L−2} (there ρ′ ≤ CΛ); split the targets into 2/c₁ parts. For S, F of level L−2 we have ρ′ ≤ CL^{5/2}ln L because of T₂ and the ln L in (C), so θ ≥ cL^{−1/2}/ln L. Their legs of level L−1 are those to S_{f,L−1}, with O(L^{3/2}ln L) arcs at a source. Split the targets into C√L·ln L parts: O(L²ln²L) arcs at a source, which keeps the bound for ρ′, and O(ln²L) per ring neuron.
  m = L−2: content ≤ 1/n_{L−1} ≍ 1/L. Level L−2: θ ≥ cL^{−1/2}/ln L, no splitting; H_{L−3}: θ ≥ c, no splitting. For S, F of level L−3 we have ρ′ ≤ CL^{7/2}ln L in the same way, so θ ≥ cL^{−3/2}/ln L. Split into C√L·ln L parts. There are O(L^{5/2}ln L) such arcs at a source, so the splitting gives O(L³ln²L) arcs at a source, which keeps the bound for ρ′, and O(ln²L) per ring neuron. (For m = L−1 the legs from level L−3 do not occur: constants are added only for levels ≤ L−3.)
  m ≤ L−3: θ_a ≥ cΛ/(GB_{m−1}) ≥ cL/B_{m−1}; n_{m+1} ≥ B_{m+1}B_{m+2}. At top levels L^{2}/L^{d+1} against L^{−(d−1)d/2}, d = L−m ≥ 3, with B_{m−1} ≍ L^{d+1}, n_{m+1} ≍ L^{d(d−1)/2}: fine for d ≥ 3, also with the additional factor √L·ln L in ρ′ at top levels (d = 3: L^{−5/2}/ln L against L^{−3}). Below the top: n_{m+1} ≥ B_{m−1}^{2/(1+ε)³}: fine.
  Elsewhere the cost is a constant factor on a bounded number of levels. All this is o(Λ) per ring neuron.
- *Insulated legs a → b,* and the nodes by binary digits for H_m (negative φ, −g₀): the node of digit depth d contains ≤ 2^{−d}τ′ of b, τ′ ≤ 1. Split it until the content is ≤ cΛ/ρ′\_a. For one leg this gives ≤ C·(average count)·ρ′\_a/(cΛ) additional nodes per neuron of a. The sum of the average counts over all legs starting in a is ≤ cL+C(ε)√L ln L ≤ c′Λ, so at most ρ′\_a/2 nodes. Ring cost ≤ Σ_aη_aρ′\_a = O(Λ).
- F_{f,m} → v: content 1/n_m. 
So x > 0, and t = t\*(1+Õ(1/M)).

## 10. Conclusion
By [S], Section 7, 1/t = (1+Õ(1/M))·4mπ₀K/((m−π₀)M) ≥ 4π₀/ℓ·(1+o(1)). Take π₀ larger than 10 and than the constant C₁′ of Section 6, which does not depend on π₀, m or K. Then all modes of Section 6 satisfy Re z > −1/t, and those of Section 8 satisfy Re z ≥ −(1−c)τ\* > −1/t. So (S) and (P) hold. Further t ≍ M/K ≍ M/L², n ≍ M, and ln ln n ≥ cL. So q\*(n) ≥ t−1 ≥ c·n/(ln ln n)². 

*All large n.* Fix L and let ε′ run from ε/2 to ε in Section 1. All k_l = log₃B_l of the chain levels are nondecreasing in ε′. So one can go from the first profile to the last one by steps in which a single k_l increases by 2, and every intermediate profile satisfies the conditions of Section 1 with other constants. Each step multiplies M by 9. Here K, J, the base and the top levels stay fixed. At the end ln M ≥ (1+ε)^{L/4−C_ε ln L}, at the beginning ln M ≤ (1+ε/2)^{L/4+C_ε ln L}, so the ranges for L and L+1 overlap. So the values of M obtained have ratios ≤ 9 between neighbours, and ν ∈ [6,C₂] with C₂ ≥ 100 gives every large n. ∎

## 11. Checks by computer
The proof does not use these. `lnln2_lower_bound_check.py` has four parts, all on small cases.
1. Lemma 1: the matrix S is built for (N,δ,G) = (8,.1,200), (12,.1,200), (12,.02,1000), (18,.05,400) with all a_i = 1 and κ = 1. Its eigenvalues are the prescribed ones, with errors below 10⁻²⁶⁰.
2. Section 5: a toy with three levels and 270 cells. The 266 eigenvalues modulo class constants agree with the union of the blocks.
3. Section 6: the ring modes for a base with u = 4 and B = 3^7, 3^9, 3^9, 3^11, 3^13, 3^13, and three more modes with a single server. In every mode and for w = 0.01, 1, 2 all eigenvalues are real and negative, and all couplings E_{jm} are positive.
4. Section 3: 60 legs built from 0/1 nodes for B_m = 27 with random numbers. The count matrices satisfy (3.0), all row sums are equal, and modulo constants the matrix acts as X.
