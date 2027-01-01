# q\*(n) ≥ c·n/√(ln n) for large n

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 1 January 2027. Hand proof. A second run of Claude re-derived it, including equations (3.1) and (3.2), and its corrections are included. Not in Lean. No mathematician has read it.**

**Theorem.** There are c > 0 and n₀ with q\*(n) ≥ c·n/√(ln n) for all n ≥ n₀.

This is a statement about growth only. Neither c nor n₀ is computed. For large n it is stronger than the bound n·ln ln n/(160000·ln n) of `better_lower_bound.md`, but it says nothing about any particular n.

**Reduction** (proved in Lean, `CTLN.reduction_qstar`). Let N be an n×n 0/1 matrix with zero diagonal, N ≠ 0, t > 2, and suppose

- (P) (N+1/t)x = 1 has a solution x > 0;
- (S) Nu = zu+μ1, 1ᵀu = 0, u ≠ 0 imply Re z > −1/t.

Then q\*(n) ≥ t−1. We write a → b for N_ab = 1.

**Idea.** Ring neurons (M of them) and K hubs give t ≍ M/K. K must exceed the number of arcs per ring neuron. As in the earlier proofs a tree of depth L brings the sums of blocks back to the ring neurons. Here every level l has its own class A_l, much smaller than the ring (|A_l| ≍ M/B_l), and the work at level l is done by A_l. So branching B_l = e^{cl} costs only O(1) arcs per ring neuron and level: ln M ≍ L² with K ≍ L.

## 1. Parameters

L is large. C, c > 0 are absolute constants that may change from line to line. The named constants are chosen in the order κ₀ = 16, c₀ = 1, C₀, C₁ (from Section 5), π₀, C_m, C_v, C₂ (bound for ν), C_b, C_K, each large enough depending on the earlier ones only; then L → ∞. o(1) is for L → ∞ with these fixed. Õ(X) means ≤ e^{CL}X.

- B_l = 3^{k_l}, k_l odd, 0 ≤ l < L; w_l = (B_l+1)/4 is an integer. B rises from B_0 ≍ C₀L² and then falls to B_{L−1} ≍ c₀L: up to constant factors B_l = min(C₀L²·3^l, c₀L·3^{L−1−l}). So B_l/B_{l+1} ∈ [1/C,C] and ln M ≍ L².
- K, J powers of 2, K ≍ C_KL, J ≍ L^60. s = 2KJ. n_l = B_l⋯B_{L−1}, n_L = 1, M = s·n_0, D_l = M/n_l = sB_0⋯B_{l−1}, J_l = J·B_0⋯B_{l−1}, ℓ = M/K = 2Jn_0.
- R_l = 16w_l (1 ≤ l < L). m ≍ C_mL. π₀ a constant. b_P ≍ L a prime that does not divide w_0, b_U = 1.
- Two families f ∈ {P,U}, σ_{f,l} copies, G_{f,l} = w_lσ_{f,l}, p_{f,l} = G_{f,l}(B_l−1), G_{f,l} = (1+δ_{f,l})p_{f,l−1} up to rounding, G_{P,0} ≈ κ₀s, κ₀ = 16, G_{U,0} ≈ 2κ₀s.
- δ_{P,1} = 1, δ_{U,1} = 0.4, and δ_l = 1/(l+1)²+1/(L−l+1)² for l ≥ 2. As Σδ_l ≤ C: κ₀ ≤ G_{f,l}/D_l ≤ C.
- η_{f,l} = |A_{f,l}|/M = 2σ_{f,l}/D_l ≍ 1/B_l, so Ση ≤ C/(c₀L) and η ≥ e^{−CL}.

## 2. The network

The classes and nodes are listed first, then the devices that make the number of arcs equal within a class, then the count of arcs.

**Clusters.** Ring neurons v: x ∈ Z_M. Family P has halves τ = 0,1 and leaf c_τ(x) = ⌊((x+τ) mod M)/2⌋ mod n_0. Family U has the halves "parity of x" and leaf ⌊x/2⌋ mod n_0. The level-l cluster is the leaf index mod n_l (0 ≤ l < L); at the top n_L = 1 remains one cluster per half. A P leaf has s ring neurons, a U leaf s/2. A level-(l+1) cluster has B_l children.

**Classes.** v (M); A_{f,l}: σ_{f,l} copies for each half and level-l cluster, 2n_lσ_{f,l} neurons; p (π₀); r (m); for every tree class j = (f,l): q_j (2), r′\_j (1), r″\_j (1); nodes.

**Structural nodes.** ("copies used": only a given number of the σ copies of each cluster has this arc; every cluster the same number.)

- b_i, 1 ≤ i ≤ κ₂ = log₂(KJ), as in `better_lower_bound.md`: for each τ, 2 copies, each P leaf: x → sibling of its dyadic block of pairs, node → its block. They cover the leaf except the pair of x. 4M/2^i nodes.
- g_{f,0}: b_f per leaf: leaf → g → A_{f,0} at the leaf. g_{f,l}, l ≥ 1: R_l per level-l cluster: A_{f,l−1} at all its children → g → A_{f,l} at the cluster.
- e_{f,l}: per sibling group B_l nodes, with the Paley core A of order B_l = 3^{odd} (A(𝐉−A)ᵀ = w_l(𝐉−I)): child a → i iff A(a,i) = 1; i → child a′ iff A(a′,i) = 0. For l = L−1 also nodes between the two halves with the same two-step count w_{L−1}.
- d_{f;i,l}, l < i: two-step count C′ from a pointing copy of A_{f,i} to every neuron of A_{f,l} in the clusters of its siblings. Average strength C_{i,l} (over the copies). Built from Paley cores of order 3^{odd} on sublevels of the sibling group. For i = L−1 also between halves.
- f_{f,i}: nodes h_i per level-i cluster: pointing copies of A_{f,i} → f of all siblings, f → all v of its cluster. Average strength c_{f,i}. For U and i = L−1 also between halves.
- Hubs: the K multiples of ℓ. Every v and every A → all hubs, except that hub h → h+1 instead of h. v and A → all of p.

*Nodes between halves* come in complementary pairs: the sources are all clusters of one half (or a pointing subset of their copies), the targets of the two nodes of a pair are two complementary sets of about half of the clusters (or of the ring neurons) of the other half. So each such node contains at most 1/3+o(1) of a class (1/4+o(1), and 1/3 for the cores of order 3, where 2 of 3 children are targets). All structural nodes that point into A_{f,l} point to all copies of the clusters concerned.

*Twins.* For each type X of structural node that is used only by some of the copies of A_j there are a few nodes X′ with a fixed set of targets, of the same size and shape (all copies of the same number of clusters, or the same number of ring neurons) and with the same arcs to r, r′\_j. A copy that does not use X has as many arcs to X′ as the others have to X.

**Filling nodes.** Their rows or columns are constant on classes, so they do not enter Section 3: F nodes → a fixed subset of at most half of one class; o, o′\_j → one fixed v; padding nodes → fixed neurons of the A_j and one fixed v, seen by nobody.

**Drivers.** N′\_j = {nodes seen only by A_j}: e, d, f, the g_{f,l+1}, and o′\_j. They → all of r but one, and → r′\_j. N″\_j: |N′\_j| padding nodes, → all of r but one and → r″\_j. All other nodes → all of r. Both q_j → all of r and all of A_j. r → first q_k for all k. r′\_j → first q_k for k ≠ j. r″\_j → first q_k for all k, and the second q_j. r, r′\_j, r″\_j → M/4+K fixed neurons of b_1, all of v, all A. p → M/4 fixed neurons of b_1.

*Far levels.* For fixed (f,i) call l < i far if Σ_{l′≤l}C_{i,l′} ≤ 1, otherwise near. By (4.2) there are at most C·k_i near levels. For far l the nodes d_{i,l} use only Paley cores of order 3 (k_i sublevels, two-step count 1), with a fraction C_{i,l} of the copies pointing. As the fractions add up to at most 1, the copies are divided into disjoint groups: each copy uses the real nodes d_{i,l} of at most one far l. A copy that uses none has the same number of arcs to one twin of that shape. That twin has the shape of the nodes d_{i,l₀} for one fixed far level l₀, so it also supplies the right number of two-step paths into A_{l₀}. For every other far l, that is l ≠ the level whose real nodes (or twin) the copy uses, a copy only needs the right number of two-step paths into A_l. This number is at most |A_l|/n_{i+1}, as the real nodes stay in one sibling group. The copy gets them from exactly 8 nodes of N′\_{(f,i)} with fixed targets, each containing at most 1/(4n_{i+1}) of A_l (smaller target sets where fewer paths are needed). So all copies have the same number of arcs: one real node set or twin, and 8 nodes for each of the other far levels. Nodes for different l are not merged, so that no content adds up.

*Number of arcs of one copy of A_{f,i} into N′.* e and g: O(B_i+B_{i+1}); f: O(h_iB_i), where h_i = ⌈c_i⌉ and h_i ≤ C except for i ≤ C ln L; near d: Σ C(C_{i,l}+1)k_i/ln(C_{i,l}+3) ≤ C(B_i+k_i²) ≤ C(B_i+L), since k_i² ≤ C(B_i+ln²L); far d: O(k_i+L). Together at most C(h_iB_i+L) with C independent of C_v.

**Equal copies.** Call two neurons of A_j equivalent if they use the same types X. The partition into v, the equivalence classes, p, r, …, and the types of nodes is equitable: N maps vectors that are constant on its cells to such vectors. All neurons of A_j have, because of the twins, the same number of two-step paths into every equivalence class, the same ρ_j and the same ρ′\_j. Hence:

- If u in (S) is constant on the cells and z ≠ 0, then the row equation of a neuron of A_j (nodes eliminated) has a right side that depends on j only. So u is constant on A_j. The same holds for x in (P).
- If u is not constant on the cells, we get ξ as in Section 3 with sum zero on every cell. The columns of the copies at one cluster are equal up to fixed targets, so ξ is equal on them; a twin X′ gets Σ_{clusters}(number of copies)·ξ = 0.

**2.1 Arc budget.** All arcs between nodes and v, A, counted per ring neuron, i.e. Σ_c |c|/M·(arcs from and into one neuron of c), are O(L), with a constant that does not depend on C_K:

- b_i: O(log L). g_0: 2b_P+2 from v, η_0b_P = o(1) into A_0. g_l: η_{l−1}R_l+η_lR_l = O(1). e: η_lB_l = O(1).
- f: by (4.2) c_{P,i} ≤ C(B_0/b_P)2^{−i}, so with h_i = ⌈c_i⌉ nodes per cluster Σh_i = O(L) into v; out of A_i (twins included): η_iB_ih_i = O(h_i), sum O(L).
- d_{i,l}: by (4.2) C := C_{i,l} ≤ CB_l4^{−(i−l)} and C_{i,l} ≤ CB_i(3/4)^{i−l}. Split the sibling group of order 3^{k_i} into ≤ Ck_i/ln(C_{i,l}+3) sublevels of odd order exponents with 3^a ≍ max(3,C_{i,l}), and use on each the Paley family, as often as necessary, with a suitable number of pointing copies. The arcs from A_i, and into A_l, are ≤ C(C_{i,l}+1)k_i/ln(C_{i,l}+3) each (twins included).
 *Into A_l*, weight η_l ≍ 1/B_l. If C_{i,l} ≥ √B_l, then k_i/ln C_{i,l} ≤ C(1+i−l), and the sum over these i is O(1). If C_{i,l} < √B_l, each i gives ≤ Ck_i/√B_l. Rising part: ≤ CL·L/√(C₀L²3^l), summed over l: O(L). Falling part, l = L−1−d: at most d values of i, k_i ≤ C(d+ln L), B_l ≍ L3^d: the sum over d is o(1).
 *From A_i*, weight η_i ≍ 1/B_i. If C_{i,l} ≥ √B_i, then k_i/ln C_{i,l} ≤ 2 and the sum over l is ≤ CΣ(3/4)^{i−l}. If C_{i,l} < √B_i: ≤ Ck_i/√B_i for each l, in the sum over l and i: ΣLk_i/√B_i = O(ln L) from the rising part (B_i ≥ C₀L²3^i, k_i ≤ C(i+ln L)) and O(√L ln L) from the falling part (B_i ≍ L3^d, k_i ≤ C(d+ln L)).
- F, o, padding: Section 6.

The number of node arcs of one ring neuron is O(L).

## 3. Equations of the non-constant modes

Let u in (S) be not constant on classes. As in `better_lower_bound.md`, Section 3, there is ξ ≠ 0 with ξᵀN = zξᵀ and sum zero on every class; let z ≠ 0, y = z². ξ = 0 on p, r, r′, r″, q and filling nodes (constant columns); arcs to fixed targets drop out. After elimination of the nodes all structural operators commute with x ↦ x+1 (P: the leaf of x+1 in half 0 is the leaf of x in half 1, and the leaf of x+1 in half 1 is the leaf of x in half 0, plus 1; U: the parity changes and the leaf is the same or plus 1; clusters are residue classes of the leaf), the hub arcs with the translation by ℓ, so ξ_{x+ℓ} = ωξ_x, ω^K = 1. For θ ∈ 2πZ/M put u = 2+2cos θ, w = u/2 ∈ [0,2].

*Leaf sums.* For ξ_x = e^{iθx} the sum over the P leaf (τ,q) is 0 unless e^{2in_0θ} = 1 and then KJ(1+e^{iθ})e^{iθ(2q−τ)}; and Σ_τ e^{iθ(2c_τ(x)−τ)}(1+e^{iθ}) = u·e^{iθx}. So "sum over the leaf, and back" is multiplication by KJu = sw for P, and by KJ = s/2 for U. If e^{2in_0θ} = 1, then ω = 1, θ = 2πk/ℓ with J | k. Let J_i | k, J_{i+1} ∤ k (i = L−1 also for θ = π): the *mode number* i. Then the cluster sums of level l are nonzero exactly for l ≤ i, and the sum over siblings is S_l = B_l−1 for l < i, S_i = −1.

Eliminating the nodes, with Ξ_{f,l} the sum over the copies at a cluster:

(3.1) yξ = [−4w+2sw]ξ+w·c_P·SΞ_P+c_U·SΞ_U−(z/ℓ)(1−e^{−iθ})Σ_{θ′}ξ_{θ′},

(3.2) yΞ_0 = Γ_0ξ+G_0S_0Ξ_0+Σ_{j>0}E_{0j}S_jΞ_j, yΞ_l = Γ_lΞ_{l−1}+G_lS_lΞ_l+Σ_{j>l}E_{lj}S_jΞ_j (1 ≤ l ≤ i),

Γ_0 = σ_0b_Ps (P; after combining the halves), σ_0s/2 (U), Γ_l = σ_lR_lB_{l−1}, E_{lj} = σ_lC_{j,l}. The terms 2sw, Ξ occur only if ω = 1, J | k.

Let Φ_f(y) be the response of family f: Φ_P = c_P·SΞ_P, Φ_U = c_U·SΞ_U for ξ = 1. Put

e_i(y,w) = −y−4w+2sw+wΦ_P(y)+Φ_U(y) = Δ_i(y)+c′\_i(y)w, Δ_i = −y+Φ_U, c′\_i = 2s−4+Φ_P,

and e = −y−4w at the other frequencies. Then e·ξ_θ = (z/ℓ)(1−e^{−iθ})Σ_{θ′}ξ_{θ′} in the sector ω = 1, so either

(3.3) 1 = (z/ℓ)Σ_θ (1−e^{−iθ})/e(y,w_θ),

or Σ_{θ′}ξ_{θ′} = 0 and y is a zero of some e_i(·,w_θ), or ξ = 0 and y is an eigenvalue of a system (3.2) with ξ = 0. The last two kinds are real negative by Section 4, so Re z = 0. The sum runs over θ ∈ (2π/ℓ)Z_ℓ; θ = 0 (excluded, since ξ has sum 0) has numerator 0. For ω ≠ 1 the leaf sums vanish and only −4w and the hub term are left; this is the case ω ≠ 1 in Section 4 of `better_lower_bound.md`, which gives Re z > −2.6/ℓ.

## 4. The tree modes

**4.1 Tuning.** Fix f. For mode i let e_i = −G_i, and for j = i−1,…,0 let e_j(y) be the Schur complement of level j with respect to the levels above it:

(4.1) e_i(y) = −G_i−y, e_j(y) = p_j−y+Σ_{j<k<i}E_{jk}(B_k−1)x_k−E_{ji}x_i, x_j = 1, x_k = Γ_kx_{k−1}/(−e_k(y)).

(Write e_j^{(i)} for the value at y = 0.) The couplings E_{ji} (j < i) and c_i are defined by induction on i, for j = i−1, i−2, …, 0 and then c, by

- e_{i−1}^{(i)} = −ε_ip_{i−1}, e_j^{(i)} = −t_ip_j (j ≤ i−2), with t_i = 1 (P), t_i = 2+i/(2L)+1/(2(L−i)²) (U; increasing in i, 2 ≤ t_i ≤ 3, gaps ≥ 1/(2L), and ≥ c/d³ at i = L−d);
- ε_i = δ_i²/40 (P), δ_i²/20 (U) for i ≥ 2; ε_1 = 1/40 (P), 0.16/12 (U);
- c′\_i(0) = 2s−4+Φ_P(0) = c\*\_i: c\*\_0 = 9, c\*\_i = 1/(50L) (i ≥ 1); Φ_U(0) = −E_i: E_0 = 64, E_i = 16+16i/L (i ≥ 1).

All x_k at y = 0 are positive, and E_{ji}x_i = p_j+|e_j^{(i)}|+Σ_{j<k<i}E_{jk}(B_k−1)x_k > 0.

*Size.* Put Q_{ji} = E_{ji}x_i/p_j, q_{ji} = ε_iQ_{ji} (i ≥ j+2), q_{j,j+1} = Q_{j,j+1} ≤ 2. Compare x_k in mode i and in mode k: for k ≤ i−2, (B_k−1)x_k^{(i)} ≤ x_k^{(k)}ε_k (without ε_k if k = j+1), as G_k(B_k−1) = p_k and t_i ≥ t_k; for k = i−1 there is a further factor 1/ε_i. Hence

q_{ji} ≤ q_{j,i−1}+ε_i(4+S_{ji}), S_{ji} := Σ_{j<k≤i−2}q_{jk}.

ε_i ≤ C((i+1)^{−4}+(L−i+1)^{−4}) with C ≤ 1/5. For the first part Σ_i(i−j)ε_i ≤ C. For the second, with d = L−i: q_{ji} ≤ C+S_maxC/d³ and S_max ≤ C(i−j)+S_maxΣ_dC/d³, where ΣC/d³ < 1/2. So

q_{ji} ≤ C(i−j), S_{ji} ≤ C(i−j).

Since x_i/x_j ≥ c·16^{i−j}3^{−(i−j)}B_j/ε_i (R_k/w_k = 16, t ≤ 3; no ε_i if i = j+1),

(4.2) C_{i,j} ≤ C(i−j)(3/16)^{i−j}B_j ≤ CB_j4^{−(i−j)}, and B_j ≤ CB_i3^{i−j}, so C_{i,j} ≤ CB_i(3/4)^{i−j}; c_{P,i} ≤ C(B_0/b_P)4^{−i}; c_{U,i} ≤ C(B_0/s)4^{−i}.

*Rounding.* A coupling is (integer number of pointing copies)·(integer)/σ_i. For i ≥ 1, σ_i ≥ L^50 and, as C_{i,j}, c_i ≥ L^{−C}17^{−i} while σ_i ≥ csB_0⋯B_{i−2} ≥ L^58·L^{2(i−1)}, every E_{ji} can be realized with relative error L^{−50}. The coefficient c_i is chosen last, with the actual e_j: one copy more changes Φ_P(0) by ≤ Cb_P/B_0 ≤ C/(C₀L) for i = 1, and by less for i > 1. This is < 1/(1000L). For i = 0, Φ_P(0) = −jb_Ps/(σ_0w_0) with j copies; c\*\_0 = 9 means jb_P = (2s−13)σ_0w_0/s = 2σ_0w_0−13κ with κ = σ_0w_0/s ≈ κ₀; among b_P consecutive values of σ_0 there is one for which 2σ_0w_0−13·16 is divisible by b_P. This gives c\*\_0 = 9+o(1). For U, with j copies, Φ_U(0) = −js/(2G_{U,0}) ≈ −j/64, so c_{U,0} can be chosen with an error < 1/100. We keep the same symbols for the actual values; E_i, t_i, ε_i, c\*\_i then have relative errors ≤ 1/20 (c\*\_i), L^{−40} (others with i ≥ 1).

**4.2 Model roots.** For mode i: −t_ip_j (j ≤ i−2); −p_{i−1}r_±, r_± the roots of r²−δ_ir+ε_i(1+δ_i) = 0, i.e. of the 2×2 block of levels i−1, i; for i = 0: −G_0. In units of p_{P,j}, the model roots of level j are, for all modes,

| | P | U |
|---|---|---|
| modes ≥ j+2 | 1 | ≈ 1.4·t_i (j ≥ 1), 2t_i (j = 0) |
| mode j+1, j ≥ 1 | 0.97δ, 0.026δ | 1.33δ, 0.074δ |
| mode 1, j = 0 | 0.95, 0.05 | 0.69, 0.11 |
| mode 0 (level 0) | 1/B_0 | 2/B_0 |

with δ = δ_{j+1} ≤ 0.37 (j ≥ 1). So P-roots and U-roots are separated by factors ≥ 1+4ϑ, ϑ absolute; U-roots of different modes by 1+c/L; roots of different levels by factors ≥ cε_iB_{i-1} → ∞.

**Lemma 4.3.** Let y satisfy |y+ρ| ≥ ϑρ for the model roots −ρ of f in mode i (for U, near a root −t_{i′}p_j of another mode i′, the distance is only |t_i−t_{i′}|; then the next lower level has an additional factor 1/|t_i−t_{i′}| ≤ min(2L, Cd³) in its error, which is still small against B_j/S′ because B_j ≥ C₀L²·3^j, respectively ≥ c₀L3^{d−1}). Put p\*\_k = |e_k^{(i)}|. Then for 0 ≤ j < i: with S′ = C(i−j) and W := Lε_i^{−4}p_j/p_{i−1} for j ≤ i−2, W := 0 for j = i−1: if |y| ≤ p\*\_{j+1}, |e_j(y)−e_j(0)+y| ≤ C_ϑ(S′p_j/p\*\_{j+1}+W)|y|; if |y| ≥ p\*\_{j+1}, |e_j(y)+y| ≤ C_ϑ(S′p_j+W·min(|y|,p_{i−1})). In both cases the error is o(|y|) and |e_j(y)| ≥ c_ϑmax(|y|,p\*\_j). The pair of levels i−1, i is exact: e_{i−1}(y) = p_{i−1}−y−E_{i−1,i}Γ_i/(G_i+y).

*Proof.* Downward induction. For k ≤ i−2 the k-th term of (4.1) at y is the term at 0 times Π_k := Π_{j<a≤k}e_a(0)/e_a(y); by induction each factor is 1+O_ϑ(|y|/p\*\_a) for |y| < p\*\_a and O_ϑ(p\*\_a/|y|) otherwise, and the p\*\_a grow by factors → ∞. The sum of these terms at 0 is ≤ S′p_j. The terms k = i−1 and k = i are large (up to Cq_{ji}p_j/ε_i) and must be taken together (for j ≤ i−2): with τ_k the value at 0,

τ_{i−1}(y)+τ_i(y) = Π_{i−1}·(τ_{i−1}+τ_i)−Π_{i−1}·τ_i·y/(G_i+y).

By the tuning τ_{i−1}+τ_i = −(p_j+|e_j^{(i)}|+Σ_{k≤i−2}τ_k), of size ≤ S′p_j. In the last term |τ_i| = Q_{ji}p_j ≤ C(i−j)p_j/ε_i, and by the exact formula for e_{i−1} the product Π_{i−1}/(G_i+y) has the two model roots −p_{i−1}r_± as its only poles among the levels i−1, i, so |Π_{i−1}y/(G_i+y)| ≤ C_ϑε_i^{−3}min(|y|/p_{i−1}, 1). So this term is ≤ C_ϑW·min(|y|,p_{i−1}), with p_j/p_{i−1} ≤ 1/B_{i−1}.

*Smallness.* p_j/p_{j+1} ≤ 1/B_{j+1}. Rising part: S′ ≤ CL against B_{j+1} ≥ C₀L²; ε_i^{−4}(i−j) ≤ C(i+1)^{17} against B_{i−1} ≥ C₀L²3^{i−1}. Falling part, i = L−d: S′ ≤ C(L−j) against B_{j+1} ≥ c₀L3^{L−j−2}; ε_i^{−4}(i−j) ≤ Cd^{16}(i−j) against B_{j+1}⋯B_{i−1} ≥ (c₀L3^{d−1})(c₀L)^{i−2−j}. For i near L/2, ε_i^{−4} ≤ CL^{16} against B_{i−1} ≥ 3^{L/3}. ∎ (For j = i−1 the statement is the exact formula. The same pairing is used below for Φ_f, i.e. for the "level" v, and gives ‖Φ‖ := S′·(2s−4), respectively S′·E_i.)

**Consequences.** (a) Φ_f and e_i(·,w), w ∈ [0,2], have only real negative zeros and poles (count in discs of radius ϑρ around the model roots; each simple isolated zero of a real polynomial in a symmetric disc is real; for the pair of levels i−1, i the two roots are at ≈ δ_i and ≈ ε_i/δ_i). The one exception is P in mode 0: there the zero of e_0(·,w) is −G_0+2sw(1+o(1)), it runs over [−16s,−12s], and stays away from the U-root −32s. Near y = O(1) there is exactly one more zero, the *v-type* zero y_i(w).

(b) For |y| ≤ p\*\_0/L: Φ_f(y) = Φ_f(0)+O(‖Φ‖·|y|/p\*\_0), ‖Φ_P‖ ≤ CLs, ‖Φ_U‖ ≤ CL (i ≥ 1); the contribution of the term W of Lemma 4.3 is smaller. With p_0 = κ₀sB_0, B_0 = C₀L²: c′\_i(y) = c\*\_i+O(|y|/(C₀L)), and the derivative in y is O(1/(C₀L)). So for |y| ≤ 100 and C₀ large c′\_i(y) ∈ [1/(100L),1/(25L)] for i ≥ 1, Δ_i(y) = −y−E_i+O(1/s^{1/2}). For i = 0, exactly Φ_0(y) = Φ_0(0)G_0/(G_0+y), so c′\_0(y) = 9+2y/κ₀+O(1/s) = 9+y/8+o(1). Hence y_i(w) ∈ [−E_i,−E_i+1/(10L)] for i ≥ 1 (disjoint, gaps ≥ 15/L), y_0(w) ∈ [−64,−61].

(c) Near a pole T of Φ_P: Φ_P = ϱ/(y−T)+O_ϑ(s), |ϱ| ≤ CLs·p_0; the same for Φ_U with |ϱ| ≤ CLp_0. This holds at every level: for T at level j ≥ 1 the factors p_a/p_j, a < j, of the lower levels leave at most the bound of level 0, and for the pair i−1, i with i ≥ 3 the further factor p_1/p_{i−1} absorbs ε_i^{−3}. Away from all model roots of P: |Φ_P| ≤ C_ϑs·(L if |y| ≤ p_0, 1 otherwise).

(d) *Sign.* At every U-root y of every mode, c′\_i(y) ∈ [cs,Cs]. Level j ≥ 1: |y| ≥ p_0·(large), |Φ_P| = o(s). Level 0, mode i ≥ 2: Φ_P = −2s·p_0/(p_0+y)(1+o(1)), y/p_0 = −2t_i: c′ = 2s(1+1/(2t_i−1)) > 2s. Mode 1 exactly (δ = δ_{P,1}, ε = ε_{P,1}, G_0 ≫ 1 rounding ignored): Φ_P = 2sp_0(y−ε(1+δ)p_0)/(y²+δp_0y+ε(1+δ)p_0²), since c_0Γ_0(B_0−1) = 2sp_0 by the tuning of mode 0; for y < 0 between the two poles numerator and denominator are negative: Φ_P > 0. Mode 0: Φ_P = −2sG/(G+y), y ≈ −2G: +2s.

(e) *Distance to a zero.* If y ∉ (−∞,0] or y is real, and the relative distance of y to every zero of e_i(·,w), w ∈ [0,2], is ≥ d, then |e_i(y,w)| ≥ cL^{−2}d·max(1,|y|): e_i is, up to sign, a quotient of two products over real negative zeros and poles; away from the nearest model root the factors pair to constants, and the nearest one gives d, or d/L for U-roots at distance 1/L from y.

## 5. The hub equation

**Claim.** There is an absolute C₁ (it may depend on the constants before π₀) such that every solution z ≠ 0 of (3.3) has Re z > −C₁/ℓ.

Suppose z = a+ib, a ≤ −C₁/ℓ, b ≥ 0. Put A := Re ζ for the variable ζ below.

**5.1 Exact sums.** For N even, θ_j = 2πj/N, u_j = 2+2cos θ_j, Δ = −4γ sinh²(ζ/N), Re ζ > 0, |Im ζ| ≤ πN/2:

(5.1) (1/N)Σ_j(1−e^{−iθ_j})/(Δ−γu_j) = −(1/(2γ))[coth(ζ/N)coth ζ−1].

Indeed, with a = 2ζ/N the denominator is −2γ(cosh a+cos θ_j), (1/N)Σ_j 1/(cosh a+cos θ_j) = coth ζ/sinh a for even N, and the numerator may be replaced by 1−cos θ_j = (1+cosh a)−(cosh a+cos θ_j), where (1+cosh a)/sinh a = coth(ζ/N).

The frequencies of mode i are the multiples of J_i that are not multiples of J_{i+1} = B_iJ_i; N = N_i = ℓ/J_i, γ = −c′/2. They contribute

(5.2) T_i = (z/(J_ic′\_i(y)))·[coth(ζ/N)h(ζ)−(1−1/B)], h = coth ζ−(1/B)coth(ζ/B), Δ_i(y) = 2c′\_i(y)sinh²(ζ/N)

(for i = L−1: h = coth ζ, no 1/B; the frequency 0 contributes 0 anyway). The non-tree frequencies (multiples of 1 but not of J; γ = 2, Δ = −y, z = −2√2 sinh(ζ₀/ℓ)) contribute

(5.3) S₀ = (1/√2)[cosh(ζ₀/ℓ)h_J(ζ₀)−(1−1/J)sinh(ζ₀/ℓ)], h_J(ζ) = coth ζ−(1/J)coth(ζ/J).

(3.3) says S₀+ΣT_i = 1. For h (any B ≥ 2): Re h > 0, |h−1| ≤ 2/(e^{2A}−1)+1/A+1/B, |Im h| ≤ 1/sinh 2A+1/(2A), |h| ≤ 3+3/A.

**5.2 Non-resonant modes.** Call mode i resonant if the relative distance of y to some zero of e_i(·,w), w ∈ [0,2], is < J^{−1/3}. For the others |T_i| ≤ 2|z|/(J_i min_w|e_i|) ≤ CL²J^{1/3}|z|/(J_i max(1,|y|)). As J ≍ L^60, their sum is ≤ J^{−1/2}min(|z|,1/|z|).

If no mode is resonant, |S₀| ≥ 1−J^{−1/2}. Put β = ζ₀/ℓ, A₀ = Re ζ₀, and suppose A₀ > 2.7. Then |S₀| ≤ (1/√2)(e^{−Re β}+|cosh β||h_J−1|)+o(1). If Re β ≥ c (c small), then coth ζ₀ = 1+O(e^{−2cℓ}) and coth(ζ₀/J) = 1+O(e^{−2cℓ/J}), so cosh β·h_J−(1−1/J)sinh β = (1−1/J)e^{−β}+o(1), and |S₀| ≤ e^{−c}/√2+o(1) < 1. If Re β < c, then |cosh β| ≤ 1+O(c) (as |Im β| ≤ π/2) and |h_J−1| ≤ 0.0091+0.3704+1/J, so |S₀| ≤ 1.38/√2+O(c) < 0.98. Both contradict |S₀| ≥ 1−J^{−1/2}. So A₀ ≤ 2.7, and |Re z| = 2√2|sinh(Re β)cos(Im β)| ≤ 7.7/ℓ. This includes the case of real z < 0, where y > 0 and no mode is resonant.

**5.3 v-type resonance.** −y ∈ [15,65] up to o(1), exactly one mode i is resonant (4(b)), |a| ≤ J^{−1/4}. Here ζ₀/ℓ = β, Re β ≥ c, −2√2 sinh β = ib+o(1), so β = A′−iπ/2+o(1), cosh A′ = b/(2√2), S₀ = e^{−β}/√2+o(1) = iσ+o(1), σ = e^{−A′}/√2 ∈ [0.12,0.5]. Thus T_i = 1−iσ+o(1). Put c′ = c′\_i(y), N = N_i; c′ ∈ [1/(100L),10] up to a relative o(1) imaginary part. b/(J_ic′) ≤ CL/J = o(1).

*Imaginary parts.* By 4(b), d/dy(Δ_i/c′\_i) = −(1/c′)(1+κ) with |κ| ≤ 1/4+o(1): near the zero Δ_i/c′\_i ≈ −w with w ≤ 2, so κ ≈ −w·dc′\_i/dy, and dc′\_i/dy is 1/8 for i = 0 and O(1/(C₀L)) for i ≥ 1. As Im y = −2|a|b (up to sign) and the functions are real on ℝ,

(5.4) sinh(2A/N)·|sin(2 Im ζ/N)| = |Im(Δ_i/c′\_i)| = (1+κ′)·2|a|b/c′, |κ′| ≤ 1/3.

*(α) |ζ/N| ≥ ϑ₁.* Then |coth(ζ/N)| ≤ C. By (5.4) either A ≥ N or A ≥ cN|a|b/c′ ≥ cC₁·b/(J_ic′) (as N = ℓ/J_i). So |T_i| ≤ C(b/(J_ic′))(1+1/A) ≤ o(1)+C/C₁ < 1 for C₁ large, a contradiction to |T_i| = |1−iσ|−o(1).

*(β) |ζ/N| < ϑ₁* (ϑ₁ a small absolute constant). coth(ζ/N) = (N/ζ)(1+O(ϑ₁²)), so

ζ/h(ζ) = P·(i+a/b)/(1−iσ)·(1+O(ϑ₁²)+o(1)), P = Nb/(J_ic′) > 0 up to a factor 1+o(1).

The argument of the right side is ≥ π/2+arctan(0.12)−O(ϑ₁²) ≥ π/2+0.1, and |arg ζ| < π/2. So |arg h(ζ)| ≥ 0.1, hence A ≤ A₁ absolute by the bounds on h. Also |ζ| ≤ 2P|h|. Then (5.4): |a|b/c′ ≤ C·(A/N)(|ζ|/N) ≤ C·A|h|·b/(J_ic′N), and J_iN = ℓ: |a| ≤ CA|h|/ℓ ≤ C(A₁+1)/ℓ. Contradiction for C₁ large.

**5.4 A-type resonance.** −y within relative o(1) of a root of level j, so b² ≥ cκ₀s. Now S₀ = e^{−β}/√2+O(J/ℓ) with cosh A′ = b/(2√2): S₀ = (i/b)(1+o(1)) (the resonance condition gives |a| ≤ J^{−1/4}b, so the real part of z changes the argument by o(1)). Resonant modes near one point y are either all of P-type or consist of one U-type mode (table in 4.2). Resonance only means a relative distance < J^{−1/3}, which is much more than the distance between the pole T and the zeros, so the size of Δ_i, c′\_i has to be found first.

*P-type.* Φ_U is regular here, so Δ_i = −y(1+o(1)), |Δ_i| ≍ b². Put w̃ = |Δ_i/c′\_i|.
If w̃ ≥ 3, then |e_i(y,w)| ≥ |Δ_i|/3 for all w ∈ [0,2], and |T_i| ≤ C/(J_ib).
If w̃ < 3, then |c′\_i| ≥ cb². *Modes i ≥ 1:* b² ≥ cp_0 ≫ Ls, so in c′\_i = ϱ/(y−T)+O(Ls) the pole term dominates, also on the vertical segment from y to Re y. There d(1/c′\_i)/dy = (1/ϱ)(1+o(1)), and 1/c′\_i is real on ℝ; so |Im(Δ_i/c′\_i)| = (1+o(1))|Δ_i|·2|a|b/|ϱ|, since the contribution of Im Δ_i is ≤ C|a|b·w̃/b², and |ϱ| ≤ CLsp_0 ≪ b⁴. From coth² = 1+2c′/Δ: |coth(ζ/N)| ≤ Cw̃^{−1/2}, so |T_i| ≤ C(w̃/(J_ib))·w̃^{−1/2}(1+1/A). If A < 1, (5.4), sinh(2A/N)|sin(2Im ζ/N)| = |Im(Δ_i/c′\_i)| ≥ c|a|b³/|ϱ| with |sin(2Im ζ/N)| ≤ C|sinh(ζ/N)| ≤ Cw̃^{1/2}, gives 1/A ≤ Cw̃^{1/2}|ϱ|/(N|a|b³), and with J_iN = ℓ: |T_i| ≤ C/(J_ib)+C|ϱ|/(C₁b⁴) ≤ C/(J_ib)+CL/(C₁κ₀C₀L²).
*Mode 0:* exactly c′\_0 = ((2s−4)y+9G_0)/(G_0+y) with G_0 the value for P, y/G_0 ≈ −1 up to a bounded factor, and Δ_0 = −y+O(1), so Δ_0/c′\_0 = −(G_0+y)/(2s)·(1+O(1/s)): |Im(Δ_0/c′\_0)| ≥ c|a|b/s, and in the same way |T_0| ≤ C/(Jb)+Cs/(C₁b²) ≤ o(1)+C/C₁.
The sum over all modes is ≤ C/C₁+o(1) < 1/2. Contradiction to ΣT_i = 1−o(1).

*U-type.* One resonant mode i; the others contribute ≤ J^{−1/2}/b. So T_i = 1−(i/b)(1+o(1))+o(1/b). c′ ∈ [cs,Cs] up to a relative imaginary part o(1), by 4(d). As |T_i| ≥ 1/2: |coth(ζ/N)||h| ≥ cJ_is/b. If A ≥ 1, then |h| ≤ 6 and |sinh(ζ/N)|² = o(1) (by (5.5) below, whose proof uses only the size of b); if A < 1, then sinh²(ζ/N) = −sin²(Im ζ/N)+o(1). In both cases Δ_i = 2c′ sinh²(ζ/N) = −c′(w₀+o(1)) with w₀ ∈ [0,2]. So Φ_U = Δ_i+y is negative up to o(1) and |Φ_U| ≥ b²(1−o(1)); as the regular part of Φ_U is ≤ L^C, Φ_U = (1+o(1))ϱ/(y−T), and exactly Im(ϱ/(y−T)) = −Im y·|ϱ/(y−T)|²/ϱ. Put D := |Φ_U|²/|ϱ| ≥ cb⁴/|ϱ| ≥ b²/L^C, because |ϱ| ≤ CLp_0 and b² ≥ cp_0 (mode 0: |ϱ| ≤ CG_0, b² ≈ 2κ₀s). In particular D ≥ b^{3/2}, and |Im Δ_i| = (1+o(1))D·2|a|b. Further b² ≤ Cp_{i−1} (G_0 for i = 0) ≤ CsJ_i/J, so

(5.5) b²/(J_is) ≤ C/J, b³/(J_i²s²) ≤ C/J.

(5.4) becomes sinh(2A/N)|sin(2Im ζ/N)| = (1+o(1))·2D|a|b/c′ ≥ cD|a|b/s; the variation of c′ contributes Δ_i(dc′/dy)/c′² = O(L^C/b²), which is small against D/c′.

If A < 1: |tanh(ζ/N)| ≤ Cb/(J_isA), hence |Im ζ|/N ≤ Cb/(J_isA) or A ≤ Cb/(J_is); in both cases (A/N)·Cb/(J_isA) ≥ cD|a|b/s, i.e. Dℓ|a| ≤ C; but Dℓ|a| ≥ DC₁. Contradiction.
If A ≥ 1: |h| ≤ 6, |tanh(ζ/N)| ≤ Cb/(J_is) = o(1), so |ζ|/N ≤ Cb/(J_is), and (A/N)·Cb/(J_is) ≥ cD|a|b/s gives A ≥ cDℓ|a| ≥ cDC₁ ≥ b^{3/2}/C. Replacing coth(ζ/N) by N/ζ costs a relative error |ζ/N|² ≤ Cb²/(J_is)² and the term −(1−1/B) a relative error Cb/(J_is): both o(1/b) by (5.5). So ζ/h = P(i+a/b)/(1−(i/b)(1+o(1))+o(1/b)) has argument ≥ π/2+1/(2b), so |arg h| ≥ 1/(2b). But |arg h| ≤ 2|Im h| ≤ 4/A ≤ C b^{−3/2}. Contradiction. ∎

## 6. Class-constant modes

Number the tree classes of both families j = 1,…,2L.

**6.0 Design data.** For classes c, c′ ∈ {v, A_1, …, A_{2L}} let T_{cc′}M be the number of two-step paths c → node → c′ from one neuron of c; ρ_c the number of node arcs of one neuron of c; ρ′\_j the number of arcs A_j → N′\_j; ρ^{sh}\_j = ρ_j−ρ′\_j; e_v, ι_j the (average) number of arcs from nodes into one neuron of v, A_j; νM the number of nodes. H = 1+Ση_j, q₀ = 1−1/(4ν), g = mq₀+π₀/(4ν). With integers we arrange:

(6.1) T_{vj} = τ_jgη_j, T_{ij} = T_{vj} (i ≠ j), T_{jj} = T_{vj}−λ_j, T_{vv} = h, |h−g/2| ≤ 1, T_{jv} = h+λ_j;

τ_j = 1/(20L)+(1/100)(4/5)^{L−1−l} for j = (f,l), so Στ_j ≤ 1/5; λ_j = η_jg/(100L)·(1+o(1)), with gaps ≥ e^{−CL} between different λ_j.

(6.2) ρ_v = O(L), ρ_v−ρ^{sh}\_j ∈ [C_vL, 2C_vL], ρ′\_j ≥ 2(ρ_v−ρ^{sh}\_j), ρ′\_j ≤ C(H_lB_l+C_vL), H_l = max(1, L2^{−l}) for P, 1 for U, and the numbers c_j := ρ′\_jη_j/λ_j ≍ ρ′\_j are pairwise separated by factors ≥ 1.15.

(6.3) ι_j ≥ C_bm, e_v+Ση_jι_j+Ση_jρ_j = O(L), ν ∈ [6,C₂].

*Possible because:* (i) the structural two-step counts are below (6.1): T_{ij}/η_j ≤ C_{i,j}/n_{i+1}+… ≤ C c₀L(3/4)^{L−1−j} for i at the top by (4.2), and much less for lower i; T_{jj}/η_j ≤ w_j/n_{j+1}, which is ≤ c₀L at the top, O(1) one level below and tiny further down; the g nodes give ≤ R_l/n_l = O(1) at the top and less below; for target v: O(c_i) ≤ 1 at the top. All are ≤ τ_jg/2 (≤ h/2 for target v) if C_m is large against c₀. (ii) The remaining counts are filled with F nodes → at most half of class j (or of v): 2τ_jg+1 arcs for each j, 2h+1 for v, altogether O(L) for a neuron of v or A_i. One node per pair with the exact remaining number of targets makes the counts exact. (iii) ρ′\_j is raised with o′\_j to a value ≥ the structural one. For P and l ≤ log₂L aim at C·L·2^{−l}B_l (which grows with l like 1.5^l up to bounded factors and is ≥ Ch_lB_l by (4.2)), for all other classes at C(B_l+C_vL). Then at most 30 aims lie in an interval [a,81a) with a ≥ C·C_vL, and 1.15^{30} < 81; about 2 log₃C_v+O(1) further aims are ≍ C_vL. Going through all of them in increasing order and raising each to ≥ 1.15 times the previous one costs a factor that depends only on C_v. The two top classes are taken first and get 2(ρ_v−ρ^{sh}\_j) and 2.4(ρ_v−ρ^{sh}\_j); as |ρ^{sh}\_j| ≤ C·C_mL is small against C_vL and λ_j/η_j = (1+o(1))g/(100L), their numbers c_j have a ratio ≥ 1.15. Cost: Σ_lη_lL2^{−l}B_l = O(L) and Ση_j(B_j+C_vL) = O(L). (iv) ρ_v is raised with o nodes, ι_j with padding: Ση_jC_bm = O(1). (v) ν counts 4M for the b_i, o(M) for the other structural nodes, the rest is padding.

**6.1 Equations.** Let u be constant on classes, z ≠ 0. Values V, α_j, P, R, R′\_j, R″\_j, q_j, β (on b_1), T := mR−μ, Y := Ση_jα_j, X := V+Y, r := R/M, δ_j := α_j−V, E := e_vV+Ση_jι_jα_j, m̂ := m+4L. The rows of q_j, r, r′\_j, r″\_j give zq_j = T+Mη_jα_j, z(R′\_j−R) = −q_j, z(R″\_j−R) = q_j. A node with content C has the value (C+T)/z, in N′\_j (C+T−q_j/z)/z, in N″\_j (C+T+q_j/z)/z. Hence exactly

(6.4) z²δ_j = −Mλ_jδ_j+(ρ_j−ρ_v)T−ρ′\_jq_j/z

(6.5) (z²−zK)V/M = hV+gΣτ_jη_jα_j−m(z+π₀)r+π₀β/4+(z+π₀+ρ_v)T/M

(6.6) (z+m)r = (1/4+K/M)β+X+Σq_j/M+T/M, Σq_j/M = Y/z+2LT/(Mz), zβ = 2V+T+Õ(1/M)

(6.7) νT = −zX−E−π₀(T/M−mr+β/4)−m̂zr−2Y−4LT/M.

((6.5) is exact, as Σ_jT_{vj}α_j = gΣτ_jη_jα_j; it uses zP = T−mR+(M/4)β. In (6.7) N′\_j and N″\_j cancel because |N′\_j| = |N″\_j|. b_1 nodes contain 2 neurons of v.)

**Claim.** Every z ≠ 0 has Re z > 0 or Re z ≥ −(1−c)τ\*, where τ\* = 1/t\* := 4mπ₀K/((m−π₀)M), c > 0 absolute.

**6.2 |z| ≥ M^{1/4}.** Put y = z²/M and normalize max(|V|,|α_j|) = 1. Then T = −(zX+E′)/ν+Õ(1/|z|), E′ = E+(m̂q₀−π₀/(4ν))X+2Y, β = −X/ν+(2V−E′/ν)/z+Õ(|z|^{−2}), and

(6.8) (y+λ_j)δ_j = −(z/M)(ρ_j−ρ_v)X/ν+Õ(|z|^{−2}+1/M)

(6.9) y(V+X/ν) = hV+gΣτ_jη_jα_j−gX+(z/M)[KV+((m−π₀−ρ_v)X−E′)/ν]+φ/z+Õ(|z|^{−2}+M^{−3/4}),

φ = m(m−π₀)q₀X−mY−((m−π₀)/4)(2V−E′/ν).

If |y| ≤ ½min λ_j, (6.8) gives δ_j = Õ(M^{−1/4}) and (6.9) gives ΓV = Õ(M^{−1/4})+O(|y|), Γ := g−h+gΣ(1−τ_j)η_j ≥ 0.49g: impossible. If |y| ≥ e^{CL}, δ_j and V+X/ν are o(1), so all values are o(1): impossible. In between |z| = Õ(M^{1/2}), |z|^{−1} = Õ(M^{−1/2}); all terms with z are perturbations of size Õ(M^{−1/2}) of the linear system for y with the simple roots −λ_j and −Γ\*, Γ\* = Γ/(1+H/ν), whose gaps are ≥ e^{−CL} (λ_j ≤ Cg/L² ≪ Γ\*).

*Near −λ_j:* α_i = V (i ≠ j), and V = −η_jδ_jg(1−τ_j−λ_j/(gν))/(Γ−λ_j(1+H/ν)), X = HV+η_jδ_j = η_jδ_jX̂\_j. As g/Γ → 2 (Ση → 0) and τ_j ≤ 1/50+o(1): X̂\_j = 1−2(1−τ_j)+o(1) < −0.9. The imaginary part of z²+Mλ_j+z(ρ_j−ρ_v)η_jX̂\_j/ν = O(Õ(1)) gives Re z = (ρ_j−ρ_v)η_j|X̂\_j|/(2ν)+Õ(M^{−1/2}) > 0, because ρ_j−ρ_v = ρ′\_j−(ρ_v−ρ^{sh}\_j) ≥ C_vL.

*Near −Γ\*:* 2(1+H/ν)Re z = K+O(m+ρ_v+Ση_jρ_j+e_v+Ση_jι_j)+o(1). Here φ/z = −zφ/(MΓ\*)·(1+o(1)) with φ = O(m²) and Γ\* ≥ m/4, and δ_j = (z/M)(ρ_j−ρ_v)X/(ν(Γ\*−λ_j)) enters (6.9) with weight O(gη_j). The O-terms are O(L) with a constant independent of C_K. So Re z > 0.

**6.3 M^{1/16} ≤ |z| ≤ M^{1/4}.** (6.4) gives δ_j = Õ(M^{−1/8}), then (6.5), (6.6) give ΓV = Õ(M^{−1/16}). So there is no root.

**6.4 M^{−1/8} ≤ |z| ≤ M^{1/16}.** Normalize as before. Terms with T/M, V/M are Õ(M^{−3/8}). (6.4)·z²/(Mλ_j):

(6.10) (z²+c_j)α_j = z²V+Õ(M^{−1/4}).

(6.5)−π₀·(6.6): zr = κV+Σκ_jη_jα_j−κ_πY/z+Õ(M^{−1/4}), κ = (h−π₀)/(m−π₀), κ_j = (τ_jg−π₀)/(m−π₀), κ_π = π₀/(m−π₀); κ_j may be slightly negative, κ_j ≥ −2κ_π. Insert this in (6.7), with H\* = 4νm+π₀+m̂:

(6.11) (F₀−a_Vz)V+ΣW_j(z)η_jα_j = Õ(M^{−1/5}), W_j = b_j−a_jz−C\*/z,

F₀ = H\*κ−2ν−π₀+e_v, a_V = 4ν−1−4νκ, a_j = 4ν−1−4νκ_j, b_j = H\*κ_j−4νκ_π−4ν−π₀+2+ι_j, C\* = H\*κ_π+π₀.

Here F₀ ∈ [cL,CL], a_V ≥ 2ν−1−o(1), a_j ∈ [3ν,4ν], 0 < C\* = O(1), b_j ≥ (C_b−C)m, Ση_jb_j = O(L) (the part of C_b is C_bmΣη_j = O(1) = o(L), so the constant does not depend on C_b).

*No root with Re z ≤ 0.* Let z = −x+iζ, x, ζ ≥ 0. First without error terms. V = 0 would force exactly one α_j ≠ 0 and W_j(z) = 0; but Re W_j = b_j+a_jx+C\*x/|z|² > 0. So let V = 1. If ζ = 0, all terms of (6.11) are ≥ 0 and F₀ > 0. Let ζ > 0. Choose j with |z²+c_j| < c_j/20 if there is one (then it is unique), otherwise any j. Multiply (6.11) by W̄\_j and take imaginary parts:

- Im[(F₀−a_Vz)W̄\_j] = ζ[F₀a_j−a_Vb_j−F₀C\*/|z|²−2a_VC\*x/|z|²] ≤ −½a_Vb_jζ for C_b large.
- Term j: η_j|W_j|²Im(z²/(z²+c_j)) = −η_j|W_j|²·2xζc_j/|z²+c_j|² ≤ 0.
- Term i ≠ j: Im(z²/(z²+c_i)) ≤ 0 and Re(W_iW̄\_j) > 0: the product of the imaginary parts, ζ²(a_i−C\*/|z|²)(a_j−C\*/|z|²), is negative only if C\*/|z|² ∈ [3ν,4ν], and then it is ≥ −C, while the product of the real parts is ≥ b_ib_j. The rest is η_iRe(z²/(z²+c_i))·Im(W_iW̄\_j), with
 Im(W_iW̄\_j) = ζ[a_jb_i−a_ib_j+(b_j−b_i)C\*/|z|²+2(a_j−a_i)C\*x/|z|²], |z²/(z²+c_i)| ≤ C min(1,|z|²/c_i), c_i ≥ c.
 So it is ≤ Cζη_i(b_i+b_j+1), and the sum over i is ≤ Cζ(L+o(1)b_j) ≤ ¼a_Vb_jζ for C_b large.

So the imaginary part is ≤ −¼a_Vb_jζ < 0. Contradiction. *With the error terms:* normalize max(|V|,|α|) = 1.

(α) |z| ≥ e^{CL} (C large): (6.10) gives α_i = V(1+o(1)) for all i, so |V| = 1+o(1), and (6.11) reads −(a_V+Σa_jη_j)zV(1+o(1)) = O(L)+Õ(M^{−1/5}): impossible.

(β) |z| ≤ e^{−CL}: α_i = Õ(|z|²)V+Õ(M^{−1/4}), so |V| = 1, and W_jη_jα_j = Õ(|z|)+Õ(M^{−1/8}); (6.11) gives F₀V = o(1): impossible.

(γ) e^{−CL} ≤ |z| ≤ e^{CL}: all W_j, 1/|z|, |z| are Õ(1), so all errors below are Õ(M^{−1/5}). If ζ ≥ M^{−1/50}, use α_i = z²V/(z²+c_i)+error for i ≠ j, and for j the conjugate of (6.10): V̄ = (1+c_j/z̄²)ᾱ_j+error, so Im(α_jV̄) = −2xζc_j|α_j|²/|z|⁴+error ≤ error. Multiply (6.11) by V̄W̄\_j; the computation above gives |V|²ζ ≤ Õ(M^{−1/5}), so V = Õ(M^{−1/20}), then α_i = Õ(M^{−1/20}) for i ≠ j, |α_j| = 1, W_jη_jα_j = Õ(M^{−1/20}): contradiction to |W_j| ≥ 1, η_j ≥ e^{−CL}. If ζ < M^{−1/50}, then |z²+c_i| ≥ c for all i, α_i = z²V/(z²+c_i)+error, whose quotient by V has real part ≥ −o(1), |V| ≥ c, and the real part of (6.11)/V is ≥ F₀−o(1): contradiction.

**6.5 0 < |z| ≤ M^{−1/8}.** Put 𝔅 = |V|+|zr|. (6.4) gives q_j/M = Õ(|z|)(|T|/M+|V|+|α_j|), and zq_j = T+Mη_jα_j gives η_jα_j = −T/M+Õ(|z|²)(|T|/M+|V|+|α_j|); so α_j, Y, Σq_j/M are Õ(|z|+1/M)𝔅. Let Λ := Kβ/M. (6.6): β = 4(z+m)r−4V−4Λ+Õ(|z|+1/M)𝔅, T = zβ−2V. (6.5)−π₀(6.6), and (6.7):

(6.12) (m−π₀)zr = (h−π₀)V−π₀Λ+Õ(|z|+1/M)𝔅, (H\*+m−π₀)zr = (h+2ν−e_v)V+Õ(|z|+1/M)𝔅.

(In the second equation Λ has been eliminated with the first.) So V ≠ 0; V = 1. By definition of τ\*, π₀Λ = (m−π₀)(τ\*/z)zr(1+Õ(|z|))+Õ(1/M), so zr(1+τ\*/z) = κ+o(1). With ϱ = (h+2ν−e_v)/(H\*+m−π₀) this is z = τ\*ϱ/(κ−ϱ)·(1+o(1)) = τ\*(h+2ν−e_v)/F₀·(1+o(1)), because (κ−ϱ)(H\*+m−π₀) = κH\*+h−π₀−h−2ν+e_v = F₀. If ϱ = o(1), this says z = o(τ\*), which is enough. Otherwise, as F₀−(e_v−2ν−h) = κH\*+h−π₀ ≥ cF₀, we get Re z ≥ −(1−c)τ\*. ∎

## 7. The positive solution (P)

Let x be constant on classes, ε := 1−mx_r, a_c := |c|x_c/ε for c ∈ {v, A_j}. Fix a_v = 1/2; t is an unknown.

- Rows q_j: x_{q_j} = tε(1−a_j). Rows r, r′\_j, r″\_j: x_{r′\_j}−x_r = tx_{q_j}, x_{r″\_j}−x_r = −tx_{q_j}. Put 1−θ_j := t²(1−a_j). A node with content C (now C = Σ_c a_c·(share of c it contains)) has x = tε(1−C), in N′\_j tε(θ_j−C), in N″\_j tε(2−θ_j−C).
- Row A_j minus row v: (7.1) ρ′\_jθ_j = ρ_v−ρ^{sh}\_j−(λ_j/η_j)a_j+λ_ja_v+Õ(1/M). Here λ_j/η_j = g/(100L) = O(C_m).
- Rows r, p, v: (M/4+K)x_b+ε(a_v+Σa_j)+Σx_{q_j}+x_r/t = 1, (M/4)x_b+x_p/t = 1, π₀x_p+Ka_vε/M+(node sum) +x_v/t = 1, x_b = tε(1+Õ(1/M)).

To leading order a_j = 1, θ_j from (7.1), x_r = 1/m, x_p = 1/π₀, x_b = 4/M, ε = 4/(Mt), and the difference of the rows r and p gives (1/π₀−1/m)/t = 4K/M, t = t\*. The true system, in the unknowns t/t\*, θ_j, Mtε, x_p, is an Õ(1/M)-perturbation of this triangular system, so it has a solution with t = t\*(1+Õ(1/M)) (fixed point theorem).

*Positivity.* x_v, x_r, x_p, x_{A_j} > 0; x_{q_j} = ε(1−θ_j)/t. For C_v large, (7.1) gives θ_j ∈ [½C_vL/ρ′\_j, 1/2+o(1)]; so x_{q_j} > 0, x_{r′\_j} > x_r, x_{r″\_j} = x_r−(1−θ_j)ε > 0. Nodes outside N′\_j have C ≤ 1/2+o(1) (F nodes: half of one class; the others by Section 2 less): positive; N″\_j: 2−θ_j−C > 0. Nodes of N′\_j, j = (f,l), contain a part of one sibling group of level l, or are twins or fixed-target nodes with at most as many targets, so C ≤ 1/n_{l+1}; for l = L−1 (n_L = 1) C ≤ 1/3+o(1).
 *l = L−1:* ρ′\_j/(ρ_v−ρ^{sh}\_j) is 2 or 2.4 (6.0(iii)); this is possible because the structural part of ρ′\_j is ≤ CL with C independent of C_v (Section 2, "Number of arcs"). The λ-terms in (7.1) are O(C_m) = o(L), so θ_j ≥ 1/2.4−o(1) > 0.41 > 1/3.
 *l < L−1:* by (7.1) and (6.2) θ_j ≥ cL/(H_lB_l+L) with c > 0 fixed. For B_l ≤ L·ln L this is ≥ c/ln L, while 1/n_{l+1} ≤ 1/B_{L−1} ≤ C/L if the level is in the falling part, and 1/n_{l+1} is ≤ e^{−cL²} in the rising part. For larger B_l in the falling part, l = L−1−d, d ≥ 2: θ_j ≥ c3^{−d}, n_{l+1} ≥ (cL)^d. In the rising part θ_j ≥ e^{−CL} ≫ 1/n_{l+1}, or l is near the peak and the same holds. So θ_j > C in all cases. So x > 0. ∎

## 8. Conclusion

1/t = (1+Õ(1/M))τ\* ≥ 4π₀K/M = 4π₀/ℓ. Take π₀ > C₁ and π₀ > 10; this is allowed, because C₁ of Section 5 depends only on κ₀, c₀, C₀ and the bounds of Section 4, not on π₀, m or K. Then −C₁/ℓ and −7.7/ℓ, −2.6/ℓ are all > −1/t, and by Section 6 the class-constant modes satisfy Re z ≥ −(1−c)τ\* > −1/t. So (S) and (P) hold and q\*(n) ≥ t−1 ≥ cM/K ≥ cM/L.

The number of neurons is n = M(1+Ση_j+ν)+O(L) with ν any value (up to O(1/M)) in [6,C₂]. ln M ≍ L², so L ≍ √(ln n), and q\*(n) ≥ c n/√(ln n).

*All large n.* Multiplying single B_l by 9 (k_l → k_l+2), once or twice for each l, keeps all conditions with changed constants, and multiplies M by 9 each time, up to 9^{2L}. ln M for L+1 exceeds ln M for L by (½ln 3+o(1))L+O(ln L) < 2L·ln 9. So the values of M so obtained, over all L, have ratios ≤ 9 between neighbours, and with C₂ ≥ 100 every large n is reached. ∎

## 9. Checks by computer

The proof does not use these. `sqrtlog_lower_bound_check.py` does the following.

- It writes down a small 0/1 network (L = 2, 484 neurons) arc by arc. All 230 non-constant modes agree with (3.1), (3.2) to about 2·10⁻¹³.
- For L = 9 it solves the tuning of 4.1. All zeros of all tree modes are real and negative, and the v-type zeros lie where 4.2 (b) puts them.
- For L = 2 it searches for solutions of the hub equation (3.3) with the tuned tree responses. All solutions found have Re z·ℓ ≥ −2.01. This is a search, not a complete list.
- For L = 6 it computes all roots of the class matrix with the design data of 6.0. Apart from the smallest root all have positive real part, and the smallest agrees with (6.12). It also solves (P) on the classes: the solution is positive on v, A, p, r, r′, r″, q and b₁, and the θ_j agree with (7.1).

Not done: a complete network with all integer parameters of Sections 1, 2 and 6. It would be far too large to write down. So no single network of the theorem has been tested as a whole.
