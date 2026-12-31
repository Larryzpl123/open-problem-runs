# W^{≤1}[f] ≥ 0.6 for every linear threshold function

**Theorem.** Put C = 0.6. Every linear threshold function f on {±1}ⁿ satisfies W^{≤1}[f] ≥ C.

## Set-up

A threshold is absorbed as one more ±1 variable: g(x₀,x) = sgn(bx₀+w·x) is odd and W¹[g] = W^{≤1}[f]. So take f = sgn(s), s = Σω_i x_i, |ω| = 1, ω₁ ≥ ω₂ ≥ … ≥ 0, no ties (s ≠ 0 always; a small shift of the weights removes ties without changing f). Use induction on the number of variables: the bound C is assumed for fewer variables (needed only in the rule "pair"). One variable gives W = 1.

Fix r and write w = (ω₁,…,ω_r), A = Σ_{i≤r} ω_i x_i, T = Σ_{i>r} ω_i x_i, v = Var T = 1−|w|², d = min(w_r, √v), so every tail weight is ≤ d. Pad with zero weights if n < r.

**Dual form.** For y ∈ ℝʳ and z ≥ 0, which may depend on w, let L = y·x + zT. Its coefficient vector ℓ has |ℓ|² = |y|²+z²v, and |f̂|² ≥ 2⟨ℓ,f̂⟩−|ℓ|² gives

W ≥ 2E[sgn(A+T)(y·x+zT)] − |y|² − z²v.  (G1)

Given x and X = |T|, the sign of T is symmetric. Averaging over it, the bracket is sgn(A)·(y·x) if X < |A| and zX if X > |A|. So (G1) is 2E Φ_w(X) − |y|² − z²v with Φ_w explicit and piecewise linear in X. Below y = θzw + e with fixed θ ∈ [0,1], e, z.

## What is used about X = |T|

(M) EX² = v; 3v²−2vd² ≤ EX⁴ = 3v²−2Σω_i⁴ ≤ 3v²; EX⁶ ≤ 15v³; in general EX^{2k} ≤ (2k−1)!! v^k.

(C) For 0 < td < π/2: cos(td)^{v/d²} ≤ E cos(tX) ≤ e^{−t²v/2}. Here E cos(tX) = Π cos(tω_i); the right side is cos u ≤ e^{−u²/2} on [0,π/2], the left side holds because ln cos(u)/u² is decreasing.

(H) Haagerup: E|Σa_i x_i| ≥ (1/|a|) Σ a_i² F(|a|²/a_i²), F(s) = 2Γ((s+1)/2)/(√(πs)Γ(s/2)). F is increasing. Also E|Σa_i x_i| ≥ |a|/√2 (Szarek) and ≥ max|a_i|. Applied to a·x₀+T this bounds E max(X,a) from below. Applied to s with some of the first r signs fixed, it bounds averages of E max(X,|A|). For monotonicity in v: F(s)/√s is decreasing, because ψ(x+½)−ψ(x) < ψ(x+1)−ψ(x) = 1/x.

## Box certificate

Take a box lo ≤ w ≤ hi; v lies in an interval. Each fact is replaced by E ψ_i(X) ≤ k_iv + b_i, valid on the whole box (chord for convex upper bounds, tangent for convex lower bounds, worst case for (H)); for the averages of (H), ψ_i = −avg max(X,|A_x(w)|) still depends on w. Let λ_i ≥ 0 and μ be any numbers. If for all X ≥ 0 and all w in the box

2Φ_w(X) − μX² + Σλ_iψ_i(X) − |y(w)|² − z²v + (μ−Σλ_ik_i)v − Σλ_ib_i ≥ C, with v = 1−|w|²,  (G2)

then W ≥ C on the box: take expectations. The numbers θ, e, z, λ, μ come from a linear program; the check does not trust it.

To check (G2) on a cell x₀ ≤ X ≤ x₁: patterns x with |A_x| ≥ x₁ on the whole box give a term linear in w, constant in X; patterns with |A_x| ≤ x₀ give a term linear in X, free of w; for the others take the smallest value over all admissible |A_x|. The terms in w are then g·w + c|w|², minimised coordinate by coordinate. In X what remains is linear, or −max (concave), or smooth with second derivative at most M. So the minimum over the cell is at least the smaller end value minus M(x₁−x₀)²/8. Cells that fail are subdivided. Beyond the last grid point a polynomial minorant has non-negative Taylor coefficients.

## Rules without a linear program

- **w1.** W ≥ (E|s|)² ≥ ω₁².
- **haag.** W ≥ (E|s|)² with (H). For ω₁ ≤ 0.2 this gives F(25)² > C.
- **pair.** Let q = ω₁+ω₂, T the tail after two weights, p ≥ P(|T| ≥ q). Then W ≥ (1−p)²/2 + C/4.
  Proof. If x₁ = x₂ = 1 then E_T f = a ≥ 1−p. If x₁ = 1, x₂ = −1 then f = sgn(δ+T) with mean c, δ = ω₁−ω₂. The first two coefficients are (a±c)/2, with squares summing to (a²+c²)/2. The other coefficients are ½(τ+τ'), where τ, τ' ≥ 0 are the coefficients of sgn(q+T), sgn(δ+T); so their squares sum to at least |τ'|²/4. By induction c²+|τ'|² ≥ C. Hence W ≥ a²/2 + c²/2 + (C−c²)/4. ∎
- **quad.** T is the tail after four weights, v its variance, A₀ = ω₂+ω₃+ω₄−ω₁ > 0, p ≥ P(|T| ≥ A₀), p < √(3/64). Then W ≥ (9/16)(1−p)² + (√(3/64)−p)².
- **hex.** T is the tail after six weights, A₀ = ω₃+ω₄+ω₅+ω₆−ω₁−ω₂ > 0, p ≥ P(|T| ≥ A₀), p < E₀ = √(600/(31·2¹⁰)). Then W ≥ (75/128)(1−p)² + (E₀−p)².
- **oct.** T is the tail after eight weights, A₀ = ω₄+…+ω₈−ω₁−ω₂−ω₃ > 0, p ≥ P(|T| ≥ A₀), p < E₀ = √(e/2¹⁴), e = 200/(1+200/1225). Then W ≥ (1225/2048)(1−p)² + (E₀−p)².

  Proof of all three. Let m = 4, 6 or 8, w = (ω₁,…,ω_m), 1 = (1,…,1), and w⊥ the part of w orthogonal to 1, |w⊥|² = q. Up to a global sign there are 2^{m−1} patterns x. Call x balanced if x·1 = 0; choose the sign of the others so that x·1 > 0. For these A_x ≥ A₀, so E_T f = 1−p_x with 0 ≤ p_x ≤ p. Project f̂ on two orthonormal vectors.
  First, 1/√m: balanced patterns give 0, the others at least (1−p)·E|x·1|/√m. Here E|x·1| = 1.5, 1.875, 2.1875, and the squares are 9/16, 75/128, 1225/2048 times (1−p)².
  Second, (w⊥, tail weights)/√(q+v); q+v > 0 because otherwise there are ties. For balanced x, s = w⊥·x+T, so they give 2^{1−m}S/√(q+v), S = Σ_jE|δ_j+T|, δ_j = w⊥·x_j. For the others E T sgn(A_x+T) ≥ 0, and Σ w⊥·x over all patterns with a given x·1 is 0 by symmetry, so their contribution is at least −p·E|w⊥·x|/√q ≥ −p. It remains to bound S from E|δ_j+T| ≥ |δ_j|, ≥ √(v/2), ≥ √((δ_j²+v)/2).
  There are N = 3, 10, 35 balanced patterns (up to sign). By symmetry Σx_jx_jᵀ is a multiple of the identity on the space orthogonal to 1, and its trace is Nm, so Σδ_j² = Nm q/(m−1) = 4q, 12q, 40q.
  m = 4: S² ≥ Σδ_j² + 6·(v/2) = 4q+3v ≥ 3(q+v). Divide by 2⁶.
  m = 6, 8: |δ_j| ≤ √(mq), so Σ|δ_j| ≥ Σδ_j²/√(mq) = √(aq) with a = 24, 200, and S² ≥ aq. Also √((δ²+v)/2) ≥ cδ+c'√v whenever c²+c'² = ½, so S ≥ c√(aq)+c'N√v, and the best c gives S² ≥ (aq+N²v)/2. If N²v ≤ aq use the first bound, otherwise the second: S² ≥ a/(1+a/N²)·(q+v), which is (600/31)(q+v) for m = 6 and e(q+v) for m = 8. Divide by 2^{2m−2}. ∎
- P(|T| ≥ a) ≤ min over k ≤ 6 of (2k−1)!!(v/a²)^k.

## The cover

The root is ω₁ ∈ [0.2,0.8], ω₂, ω₃ ∈ [0,0.75]; outside it the first two rules apply. Boxes are halved in one coordinate or get a further weight ω_{r+1} ∈ [0, ω_r], up to r = 8 (for r ≥ 5 the facts (H) are used with at most one sign fixed). They are shrunk with ω_i ≤ ω_{i−1}, ω_i ≤ 1/√i, ω_i² ≤ 1−Σ_{j<i}ω_j². The tree `tree_600.json.gz` has 10424 leaves: 9484 certificates, 594 haag, 205 oct, 92 hex, 27 quad, 19 pair, 3 w1.

`verify.py` walks the tree from the root and re-checks every leaf: 0 failures, under a minute on 4 cores. It is written separately from the search (`search.py`, `repair.py`). It trusts IEEE double arithmetic, each operation being widened outwards by one float, and the Arb library for Γ, exp, cos and square roots.

**Test of the checker.** For 52 certificates of a similar tree (C = 0.59), C was raised until the checker refused, and compared with the optimum of the relaxed problem (a linear program over laws of X) at random w in the box. The optimum was always above the largest accepted C, by 0.0012 to 0.049.

**Limits.** The next obstacles are near nine and ten equal weights: the inequality (H) alone gives 0.6023 and 0.6056 there. The number of boxes grows fast with r. The method does not reach 2/π.
