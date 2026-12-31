# q\*(n) ≥ c·n·ln ln n/ln n: n/log n is not the true order

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 31 December 2026. Hand proof plus exact-arithmetic and small-matrix checks. A second run of Claude re-derived it; its corrections are included. Not in Lean. No mathematician has read it.**

**Theorem.** For all large n, q\*(n) ≥ n·ln ln n/(160000·ln n).

This is a statement about growth only. The constant is poor: the bound n/(214·log₂ n), which is proved in Lean, is larger until ln ln n exceeds about 518.

**Reduction** (proved in Lean, `CTLN.reduction_qstar`). Let N be an n×n 0/1 matrix with zero diagonal, N ≠ 0, t > 2, and suppose

- (P) (N + 1/t)x = 1 has a solution x > 0;
- (S) Nu = zu + μ1, 1ᵀu = 0, u ≠ 0 imply Re z > −1/t.

Then q\*(n) ≥ t − 1. We write a → b for N_ab = 1.

**Where the gain comes from.** In the n/log n network each ring neuron needs one arc pair per level of a binary tree. Here most of the levels are moved to a second, smaller class H. In a tree with branching number b ≈ 4w, the ring neurons and H exchange their sums at a cost of O(1) per level for a ring neuron and O(w) per level for an H neuron, and H is only 32/w times as large as the ring. With w about equal to the depth L, the average cost is O(L) = O(ln n/ln ln n).

## 1. Parameters

Let w = 2^j be large, w/2 ≤ L ≤ 2w, and w₀ = 2^i with 1 ≤ w₀ ≤ w. Put

- b = 4w−1, b₀ = 4w₀−1, k = b₀b^(L−1), the number of leaves of a tree with branching b₀ at the top level l = 0 and b at levels l = 1, …, L−1. A level l ≥ 1 has (b_l,w_l) = (b,w). B_l = k/(b₀b^l) is the number of leaves below a child at level l.
- K = 512w (the number of hubs), κ₂ = log₂K, s = 2K, M = sk, ℓ = 2k = M/K.
- σ = 2¹⁴, Λ = wσ = 32K, n_H = 2kσ, η = n_H/M = 32/w.
- m = 3w, c₀ = 2731, G = ⌊M^(1/4)⌋, 0 ≤ e ≤ 14M.

M is larger than every power of w, because M ≥ (3w)^(w/2−1).

**Hadamard cores.** For w a power of 2 let A be the b×b matrix with A = 1 where the normalized Sylvester Hadamard matrix of order 4w, without its first row and column, equals +1. Rows and columns of A have 2w−1 ones, two different rows share w−1 ones, so A(J−A)ᵀ = w(J−I). The rows of J−A have 2w ones.

## 2. The network

**Leaves of ring neurons.** The ring neurons v are the elements x of Z_M. For τ = 0, 1 write (x+τ) mod M = 2c + ι + ℓj with 0 ≤ c < k, ι ∈ {0,1}, 0 ≤ j < K. Then c = c_τ(x) is the leaf of x in tree τ. A leaf has s = 2K ring neurons: K translates, by multiples of ℓ, of one pair {x, x+1}.

**Neurons.**

- v: M. H: for each τ and each leaf c, σ copies.
- b_i, 1 ≤ i ≤ κ₂: for each τ, each of 2 copies and each leaf, one neuron for each dyadic block of 2^(i−1) values of j. The block has 2^i ring neurons. In total 4M/2^i neurons.
- g: w for each τ and leaf.
- y_l: 2 for each τ and each child d at level l.
- z_l: w/w_l copies, for each τ and each parent at level l, of b_l neurons.
- x: w for each τ. f: w. h: w+2. o: 32w. c: 1. p: 16. r: m. r′: m.
- e padding neurons.

All classes except v, H, p, r, r′ are called **nodes**.

**Arcs from v.** Every x → all K hubs (the multiples of ℓ), except that a hub h → h+1 instead of h. x → the 4 neurons b_i whose block is the sibling of the block of x, for each i. x → the w neurons g of its leaf, for each τ. x → all of f, h, o, c, and 2 fixed neurons of p.

**Arcs from H** (tree τ, leaf q). → all K hubs, and the same 2 neurons of p. At each level l: → both y_l of each sibling d′ ≠ d of the child d that contains q; → those z_l neurons a of the parent with A(d,a) = 1, in every copy. → the w neurons x of tree τ. → w fixed neurons of h.

**Arcs from nodes.** b_i → its block. g → the σ copies of H at its leaf in its tree. y_l → all ring neurons whose leaf in tree τ lies below d. z_l, number a → all H neurons of tree τ below the children d with A(d,a) = 0. x of tree τ → all H neurons of tree 1−τ. f → all H. h → all v. c → G fixed neurons of H. A padding neuron → 2 fixed neurons of v. Every node, those of o included, also → all of r, except that y_l and z_l with l ≥ 2 → all of r′ instead.

**Arcs from p, r, r′.** p → M/4 fixed neurons of b_1. r and r′ → M/4+K fixed neurons of b_1 and all of H. r → all v. r′ → M−c₀ fixed neurons of v.

"Fixed" means the same targets for the whole class. N is a 0/1 matrix with zero diagonal, and the number of arcs from a neuron into a class depends only on its own class.

**Size.** The number of nodes is νM with ν = 4 + 1/512 + e/M + o(1) (the 1/512 is the class g), so 3.9 ≤ ν ≤ 18.1. Write ν_sM for the number of nodes that point to r′. Then ν_sM = 6Σ_{l≥2} b₀b^l, so 6k ≤ ν_sM ≤ 6.6k. As M = 1024wk, ν_s lies between 6/(1024w) and 6.6/(1024w). The total is n = M(1+η+ν) + 16 + 2m.

## 3. Splitting (S)

Let U be the space of vectors that are constant on classes. NU ⊆ U and 1 ∈ U. If u in (S) is not in U, then z is an eigenvalue of N on Cⁿ/U, so there is ξ ≠ 0 with ξᵀN = zξᵀ and with sum zero on every class. Section 4 treats these ξ, Section 5 the case u ∈ U.

## 4. The modes ξ

**Claim.** For w large, Re z > −6/ℓ.

Suppose Re z < 0.

*Elimination.* If all neurons of each class have the same entry in the column of a neuron, then ξ is 0 there. This holds for p, r, r′, f, h, o, c and the padding. The arcs to fixed targets and the common part of the hub arcs also drop out of all columns. For τ and a leaf q let e_τ(q) be the sum of ξ over the ring neurons of the leaf and Ξ_τ(q) the sum over its σ neurons of H. So Σ_q e_τ(q) = 0 for each τ, and Σ_τΣ_qΞ_τ(q) = 0.

For an H neuron at (τ,q): the g neurons give w·e_τ(q). The z_l neurons give w·Σ Ξ_τ(q′) over the leaves q′ below siblings, which over all levels are all q′ ≠ q. The x neurons give w·Σ_q Ξ_{1−τ}(q). Hence z²ξ = w(e_τ(q) − Ξ_τ(q)), and summing over the σ copies,

(4.1) (z²+Λ)Ξ_τ(q) = Λe_τ(q).

For a ring neuron x: the b_i neurons give 2Σ_τ[e_τ(c_τ(x)) − (ξ-sum of the pair of x in tree τ)], since the sibling blocks fill the leaf except the pair. The two pairs together give 2ξ_x + ξ_{x+1} + ξ_{x−1}. The y_l neurons give 2Σ_τΣ_{q′≠c_τ(x)}Ξ_τ(q′) = −2Σ_τΞ_τ(c_τ(x)). With y = z² (y ≠ −Λ since Re z < 0) and the shift S,

(4.2) yξ + 2(2+S+S⁻¹)ξ = (2y/(y+Λ))·Σ_τ e_τ(c_τ(·)) − zΣ_h ξ_h(δ_h − δ_{h+1}).

If ξ = 0 on v, then e = 0, Ξ = 0, ξ = 0 on H and on all nodes. So ξ ≠ 0 on v. All operators in (4.2) commute with S^ℓ, so we may assume ξ_{x+ℓ} = ωξ_x with ω^K = 1.

*Case ω ≠ 1.* The leaf sums e_τ vanish, and (4.2) is equation (1) of the n/log n proof (`nlogn_bound.pdf`, Part 1; Lean: `CTLN.NGraph.part1_claim` for the older network). The argument is as follows. Put θ = −y. If θ ∈ [0,8], then z is imaginary, a contradiction; so ξ_0 ≠ 0, as otherwise ξ = 0 at all hubs and θ is an eigenvalue of 2(2+S+S⁻¹). With q, κ, ρ as in the case ω = 1 below, and G_x = κΣ_{a∈Z}ω^a q^|x−aℓ|, we have ξ_x = −zξ_0(G_x − G_{x−1}). At x = 0 this reads

1 = −zκ(1−q)·[1 + Σ_{a≥1}ω^a q^(aℓ) − Σ_{a≥1}ω^(−a) q^(aℓ−1)].

As |zκ(1−q)| = ρ/√2, we get √2·(1−ρ^(2ℓ)) ≤ ρ + ρ^(2ℓ−1), so ρ^(2ℓ−1) ≥ (√2−1)/(√2+1) > 1/6. Finally z = ±iζ with ζ = √2(√q+1/√q), so |Re z| ≤ √2(1/ρ−ρ) ≤ 2√2(1/ρ−1). Hence (1+|Re z|/(2√2))^(2ℓ−1) < 6 and |Re z| < 2.6/ℓ for large ℓ.

*Case ω = 1.* Then Σ_τ e_τ(c_τ(·)) = K(2+S+S⁻¹)ξ, and (4.2) becomes

(4.3) yξ + 2χ(2+S+S⁻¹)ξ = −zΣ_h ξ_h(δ_h − δ_{h+1}), χ = 1 − Ky/(y+32K).

*Size of χ.* Take the inner product with ξ, ‖ξ‖ = 1. The operator 2(2+S+S⁻¹) lies between 0 and 8, and |ξ_h|² + |ξ_h||ξ_{h+1}| ≤ ((1+√2)/2)(|ξ_h|²+|ξ_{h+1}|²). So |y| ≤ 1.21|z| + 8|χ|. If |y| ≤ 10, then |χ−1| ≤ 10K/(32K−10) ≤ 0.32. If |y| > 10, then 1.21|z| ≤ 0.383|y| and |χ| ≥ 0.617|y|/8 > 0.77. In all cases |χ| ≥ 0.68.

*Green function.* Put −θ = y/χ, so y² + (Λ−(K−1)θ)y + θΛ = 0. If θ ∈ [0,8], the discriminant is at least (24K)² − 1024K > 0 and both roots y are real and ≤ 0, so Re z = 0, a contradiction. In particular ξ_0 ≠ 0, since otherwise −θ is an eigenvalue of −2(2+S+S⁻¹). Choose q with q + 1/q = (θ−4)/2, |q| ≤ 1. |q| = 1 would give θ ∈ [0,8], so |q| < 1. With κ = 1/(2(q−1/q)) and G_x = κΣ_{a∈Z}q^|x−aℓ| we get ξ_x = −(z/χ)ξ_0(G_x − G_{x−1}). Put ρ = |q|^(1/2). Now |θ| = 2|1+q|²/ρ² and |z/χ| = |θ|^(1/2)/|χ|^(1/2), so |(z/χ)κ(1−q)| = ρ/√(2|χ|). At x = 0, as in the case ω ≠ 1,

(4.4) √(2|χ|)·(1−ρ^(2ℓ)) ≤ ρ + ρ^(2ℓ−1).

With Q = ρ^(2ℓ−1) and |χ| ≥ 0.68 this gives 1.166(1−Q) ≤ 1+Q, so Q ≥ 0.076 and ln(1/ρ) ≤ 2.58/(2ℓ−1).

*From q to z.* Let √q = ρe^(iβ) and ζ = √2(√q+1/√q). Then θ = ζ², |Re ζ| ≤ √2(ρ+1/ρ) = 2√2+O(ℓ⁻²) and |Im ζ| ≤ √2(1/ρ−ρ) ≤ (3.65+o(1))/ℓ. Put y = −X. Then X² − (Λ−(K−1)θ)X + θΛ = 0. On a fixed complex neighbourhood of θ ∈ [0,8] the two roots X₋, X₊ are analytic, real for real θ, X₊/K → 32−θ and X₋ = θΛ/X₊, uniformly as K → ∞.

- If X = X₋: z = ±iζ(Λ/X₊)^(1/2) = ±iψ(ζ), where ψ is real on the real axis and tends to ζ(1−ζ²/32)^(−1/2) together with its derivative. The limit has derivative (1−ζ²/32)^(−3/2) ≤ 1.54. So |Re z| = |Im ψ(ζ)| ≤ (1.54+o(1))·3.65/ℓ < 6/ℓ.
- If X = X₊: z = ±i√K·γ(ζ) with γ → (32−ζ²)^(1/2), whose derivative is at most 0.58 in modulus. Here |χ| = |X₊/θ| ≥ (3−o(1))K, and (4.4) gives 1−Q ≤ 2/√((6−o(1))K). So |Im ζ| ≤ (1.17+o(1))/(ℓ√K) and |Re z| ≤ 0.7/ℓ. ∎

## 5. Class-constant modes

Let u ∈ U satisfy (S) with z ≠ 0 (z = 0 is harmless). Write V, H, P, R, R′ for its values on v, H, p, r, r′, and put

T = mR − μ, T′ = mR′ − μ, X = V + ηH, β = value on b_1, P = Mp, R = Mr, R′ = Mr′.

A node with content C (its arcs into v and H) has the value (C+T)/z or (C+T′)/z.

**Counts.** Arcs from v into nodes: R_v = 4κ₂ + 36w + 3. Arcs from H into nodes: R_H = R₁ + R₂, where R₂ = (L−2)(10w−5) counts those to nodes that point to r′. As 10w−5 is the number for a level l ≥ 1 and level 0 has 2(b₀−1) + (w/w₀)(2w₀−1) ≤ 10w, we get 10w(L−2) ≤ R_H ≤ 10wL + 12w for large w; so R_H > R_v.

Two-step counts through nodes: from v, (w+2)M + 8K − 8 to v and wn_H + 2Λ + G to H; from H, (w+2)M − 4K to v and wn_H − Λ to H. (Σ_l 2(b_l−1)sB_l = 2s(k−1), Σ_l (w/w_l)(2w_l−1)2w_lB_lσ = wσ(k−1); note wn_H = 32M.)

Total contents: over all nodes, e₁M V + (e₂n_H + G)H with e₁ = 4κ₂ + 4L + w + 2 + 2e/M and e₂ = w(2L+3).

**Equations.** Some are divided by M:

- (E1) (z²−zK)V/M = β/2 − m(z+2)r + (w+2)V + 32H + (z+2+R_v)T/M + [(8K−8)V + (2Λ+G)H]/M
- (E2) z²(V−H) = (12K−8)V + (3Λ+G)H + (R_v−R₁)T − R₂T′
- (E3) zp = β/4 − mr + T/M, zβ = 2V + T
- (E4) (z+m)r = (1/4+K/M)β + X + T/M, T′ = T − mc₀V/z
- (E5) νT = −zX − e₁V − (e₂η+G/M)H + ν_smc₀V/z − z(16p+2mr) + mc₀V/M

(E1) is the v row, with zP and zμ substituted from (E3) and T. (E2) is the difference of the v and H rows. (E5) is 1ᵀu = 0. If V = H = 0, then (E2) and T = T′ give T = 0, so β = 0. (E4) and (E1) give (z+m)r = 0 and (z+2)r = 0, so r = 0, and u = 0. So (V,H) ≠ (0,0).

**Notation.** Õ(B) means at most w^C·B with an absolute constant C, and o(1) is for w → ∞. Put q = 1 − 1/(4ν), so 0.935 ≤ q < 1, and

Γ_V = mq + 1/(2ν) − w − 2, Γ_H = η(mq+1/(2ν)) − 32, Γ = Γ_V + Γ_H, φ(V,H) = m(m−2)qX − (m−2)B/4,

B = 2V − E/ν, E = e₁V + e₂ηH − 4X/ν + 2mqX.

Since mη = 96: Γ_V ≥ 1.8w − 2, Γ_V ≤ 3w, 57 ≤ Γ_H ≤ 65.

**Claim.** For w large, every z ≠ 0 of a class-constant mode satisfies Re z > 0 or Re z > −(1/t\*)(1−δ), where 1/t\* = 8mK/((m−2)M) and δ = δ(w,L,w₀,e) ≥ w^(−C)M^(−1/4).

### 5a. |z| ≥ M^(1/16)

Normalize max(|V|,|H|) = 1. (E3)–(E5) give T = −zX/ν + Õ(1). Then (E1) and (E2) give z²(V+X/ν)/M = Õ(1+|z|/M) and z²(V−H) = Õ(G+|z|). If |z|/√M were larger than a fixed power of w, then V−H and V+X/ν would tend to 0, which forces V, H → 0. So |z| = Õ(√M). Inserting this once more,

r = qX/z + Õ(|z|⁻²+1/M), p = −X/(4νz) + Õ(|z|⁻²), T = −(zX+E)/ν + Õ(1/|z|), β = −X/ν + B/z + Õ(|z|⁻²),

m(z+2)r = mqX + (1/z)[mB/4 − m(m−2)qX] − mzX/(νM) + Õ(|z|⁻²),

and (E1), (E2) become

(5.1) z²(V+X/ν)/M + Γ_VV + Γ_HH = (z/M)[KV + ((m−2)X − E − R_vX)/ν] + φ/z + Õ(|z|⁻²+M^(−3/4))

(5.2) z²(V−H) = (12K−8)V + (3Λ+G)H + (R_H−R_v)(zX+E)/ν + Õ(1/|z|).

**Large pair, |z| ≥ M^(1/4).** By (5.2) V−H → 0, so we normalize V = 1. Let X₀ = 1+η. (5.1) gives z² = −M(Γ′+o(1)), Γ′ = Γ/(1+X₀/ν). Then H = 1 − d/z + Õ(M^(−3/4)), d = (R_H−R_v)X₀/ν, and X = X₀ − ηd/z. Insert this in (5.1) and use 1/z = −z/(MΓ′)·(1+o(w^(−C))) for every C in the first-order terms:

z²(1+X₀/ν)/M + Γ = zΦ/M + o(M^(−1/2)), Φ = K + ηd/ν + [(m−2)X₀ − E₀ − R_vX₀]/ν − (φ₀+Γ_Hd)/Γ′,

where E₀, φ₀ are the values at (1,1). The imaginary part, with |Im z| ≈ √(MΓ′), gives Re z = Φ/(2(1+X₀/ν)) + o(1).

Bounds for large w, using L ≤ 2w, ν ≥ 3.9: E₀ ≤ 4L+w+64L+6w+o(w) ≤ 143w+o(w). R_vX₀ ≤ 36w+o(w). d ≤ 5.2w². φ₀ ≤ m²X₀ + mE₀/(4ν) ≤ 36.6w². Γ′ ≥ (1.8w−34)/1.26 ≥ 1.3w. So

Φ ≥ 512w − 46w − (36.6+338)w²/(1.3w) − o(w) > 170w > 0.

**Middle pair, M^(1/16) ≤ |z| ≤ M^(1/4).** Now (5.1) reads Γ_VV + Γ_HH = φ/z + Õ(|z|⁻²+M^(−1/2)). So H ≠ 0 and we normalize H = −Γ_V, V = Γ_H + v₁/z + …, where Γ_Vv₁ = φ\* := φ(Γ_H,−Γ_V). For these values X\* = Γ_H − ηΓ_V = η(w+2) − 32 = 64/w > 0. (5.2) gives

z²Γ + z[v₁ − (R_H−R_v)X\*/ν] + GΓ_V(1+o(1)) = Õ(1+|z|²M^(−1/2)), with the o(1) real,

so |z|² = GΓ_V/Γ·(1+o(1)), and the imaginary part gives Re z = [(R_H−R_v)X\*/ν − v₁]/(2Γ) + o(1). The first term is ≥ 0. For v₁: E\* = e₁Γ_H − e₂ηΓ_V + (2mq−4/ν)X\* ≤ O(w) − 32(2L+3)(1.8w−2), so −E\* ≥ 110wL and B\* ≥ −E\*/ν ≥ 6wL. Hence φ\* ≤ (m−2)(192 − 1.5wL) < 0, −v₁ ≥ (m−2)(1.5wL−192)/(3w), and Re z is bounded below by a positive constant.

### 5b. |z| ≤ M^(1/16)

Put r̃ = zr. Eliminating β from (E1), (E4),

(5.3) β = 2m(z+2)r − 2(w+2)V − 64H − 2δ₁, (m/2−1)r̃ = (w/2)V + (16−η)H + δ₁/2 − Kβ/M − T/M,

where δ₁ = [(z+2+R_v)T + (8K−8)V + (2Λ+G)H − (z²−zK)V]/M and T = zβ − 2V. So δ₁ and T/M are Õ(M^(−3/4))(|V|+|H|+|r̃|). (E3) gives

(5.4) z(16p+2mr) = 10mr̃ − 8(w+2)V − 256H + Õ(M^(−3/4))(|V|+|H|+|r̃|).

**M^(−1/2) ≤ |z| ≤ M^(1/16).** Here (5.3) gives |r| + |β| = Õ(1+1/|z|)(|V|+|H|), so the terms with 1/M in (5.3) are Õ(M^(−1/4))(|V|+|H|), and r̃ = κV + κ′H + small with κ = w/(m−2), κ′ = (32−2η)/(m−2). Also T = Õ(1+|z|)(|V|+|H|). If V = 0, (E2) gives GH = Õ(1+|z|²)H, so H = 0, impossible. Let V = 1.

*If |z| ≥ M^(−1/8)*: (E2) gives H = Õ(M^(−1/8)), and T = 2m(z+2)κ − 2z(w+2) − 2 + small. (E5) becomes

(5.5) −az + F₀ − F₁/z = Õ(M^(−1/8))(1+|z|), a = 4ν(1−κ) − 1, F₀ = (4ν+2)mκ − 2ν − 16(1−κ) + e₁, F₁ = ν_smc₀.

Since 1/3 < κ < 0.4 for large w: a > 8, F₀ > 15w − 60 > 0, F₁ > 0. If Re z ≤ 0, the real part of the left side is at least F₀, a contradiction. So Re z > 0.

*If |z| ≤ M^(−1/8)*: (E2) gives H = −R₂mc₀/(Gz) + Õ(1/G)(1+|H|), and (E5) gives −F₁/z + F₂H = Õ(1) + Õ(|z|+M^(−1/4))(1+|H|) with F₂ = 4νmκ′ + e₂η + 10mκ′ − 256 > 0. So F₁/z + F₂R₂mc₀/(Gz) = Õ(1) + o(1/|z|). The left side has modulus at least F₁/|z| ≥ 47/|z|, a contradiction. There are no such z.

**0 < |z| ≤ M^(−1/2).** Put 𝔅 = |V|+|H|+|r̃|. By (5.3), T = 4mr̃ − 2V + Õ(|z|+M^(−3/4))𝔅. (E5) and (5.4) give F₁V/z = (4ν+10)mr̃ + Õ(1)(|V|+|H|) + Õ(M^(−1/2))𝔅, so V = Õ(|z|)𝔅. (E2) gives GH = −R₂mc₀V/z + (R_H−R_v)T + Õ(1)(|V|+|H|), so H = Õ(M^(−1/4))𝔅. Hence r ≠ 0, and we normalize r = 1, r̃ = z. Then V = z²(4ν+10)m/F₁·(1+Õ(M^(−1/4))) and

H = −zH₁, GH₁ = (4ν+10)mR₂/ν_s − 4m(R_H−R_v) + Õ(M^(−1/4)).

As 1/ν_s ≥ 155w and R_H−R_v ≤ 3R₂, GH₁ is positive and larger than 1. Now β = 4m + Õ(|z|), and (5.3) reads

(m/2−1)z = (16−η)H − 4mK/M + Õ(|z|²+|z|M^(−3/4)),

that is z·[m/2−1+(16−η)H₁(1+o(1))] = −(m/2−1)/t\*. So z = −(1/t\*)/(1+δ₂(1+o(1))) with δ₂ = (16−η)H₁/(m/2−1) ≥ w^(−C)M^(−1/4), which proves the claim. ∎

## 6. The positive solution (P)

We look for x constant on classes, with values V, H, P, R, R′ and node values (1 − mR − content)·t or (1 − mR′ − content)·t. Write ε = 1 − mR, V = aε/M, H = ε/(2n_H). The unknowns are a ∈ [1/4,3/4] and t with |t/t\*−1| ≤ M^(−1/2). Define

- ε = (1−1/(mt))/((M/4+K)t(1−2a/M) + a + 1/2 − 1/(mt)), which is the row of r; so tε = (4/M)(1+Õ(1/M));
- R′ = R + tc₀V, which is the row of r′; so 1 − mR′ = ϑε with ϑ = 1 − mc₀at/M;
- P = t(1 − (M/4)tε(1−2a/M)), which is the row of p. Subtracting the row of r, P = (1−ε)/m + tε[Kt(1−2a/M)+a+1/2] = 1/m + 4Kt/M + Õ(1/M).

Two rows remain. Let tεσ_v, tεσ_H be the sums of the node values seen by v and by H.

- v: J₂ := 2P + KV + V/t + tεσ_v − 1 = 0. This is 8K(t−t\*)/M + Õ(1/M), so it is negative at t = t\*(1−M^(−1/2)) and positive at t\*(1+M^(−1/2)), for all a.
- H minus v: J₁ := σ_H − σ_v + (1/(2n_H) − a/M)/t² = 0. Here σ_H = σ₁(a) + R₂ϑ − (contents at levels l ≥ 2, which are O(1)), with 0 ≤ σ₁ ≤ 21w + w(1−a), and 34.5w + (w+2)(1−a) ≤ σ_v ≤ 40w for large w. As mc₀t\*/M = 2.0002(1−2/m), ϑ is about 1/2 at a = 1/4 and about −1/2 at a = 3/4. Since R₂ is of order w², J₁ > 0 at a = 1/4 and J₁ < 0 at a = 3/4, for all t in the range.

By the Poincaré–Miranda theorem there is a common zero. There R₂ϑ ≥ σ_v − σ₁ − o(1) ≥ 13w, so ϑ ≥ 13w/((L−2)(10w−5)) ≥ 0.65/w.

*Positivity.* V, H, R = (1−ε)/m, R′ > R and P = 1/2 + o(1) are positive. For the nodes that point to r, content/ε is at most 3/4 (h: a; f: 1/2; x: 1/4; y_0: a/b₀; z_0: w₀/(2b₀) ≤ 1/6; the others are smaller), so they are positive. For y_l, z_l with l ≥ 2, content/ε is at most max(a/(b₀b²), w/(2b₀b²)) < 1/(54w) < ϑ. So x > 0 and (P) holds, with t = t\*(1+Õ(1/M)) by J₂ = 0. ∎

## 7. Conclusion

We have 1/t = (8K/M)(m/(m−2))(1+Õ(1/M)) > 8/ℓ·(1−o(1)) > 6/ℓ, so the modes of Section 4 satisfy Re z > −1/t. The class-constant modes satisfy it because δ ≥ w^(−C)M^(−1/4) is larger than Õ(1/M). So (S) and (P) hold, and q\*(n) ≥ t − 1 with t = (1−o(1))M/(8K) = (1−o(1))M/(4096w).

**All large n.** For fixed (w,L,w₀) and 0 ≤ e ≤ 14M, n runs over all integers from at most 5.1M to at least 19M. The values of M = 1024w(4w₀−1)(4w−1)^(L−1), taken over w₀ = 1, 2, 4, …, w and then L → L+1, grow by factors of at most 3. For w the largest value (L = 2w, w₀ = w) is 1024w(4w−1)^(2w). This exceeds 2048w·3·(8w−1)^(w−1), the smallest value for 2w (L = w, w₀ = 1). So every large n lies in some [5.1M, 19M], with M ≥ n/19 and w → ∞.

From (w/2−1)ln(3w) ≤ ln M ≤ (2+o(1))w·ln w we get ln w = (1+o(1))ln ln n and w ≤ (2+o(1))ln n/ln ln n. Therefore

q\*(n) ≥ (1−o(1))·n·ln ln n/(19·4096·2·ln n) ≥ n·ln ln n/(160000·ln n) for large n. ∎

## 8. Checks by computer

`better_lower_bound_check.py` does the following. None of it is used in the proof.

- It builds the 0/1 matrix for four small parameter sets (n from 430 to 1630, other constants than in Section 1), checks that every class has constant row counts, and compares all nonzero eigenvalues with those of the class matrix together with those of (4.2). They agree to 10⁻¹⁰.
- For the parameters of Section 1 it computes the class-constant modes and the solution of (P) in high-precision arithmetic, for several (w, w₀, L, e) with w from 16 to 64. In each case x > 0 and every root has Re z > −1/t; the root near −1/t agrees with the formula for δ₂.
