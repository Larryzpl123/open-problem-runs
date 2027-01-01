# Benjamini–Kalai–Schramm conjecture: at most three large weights

> A full proof of the conjecture was announced on 27 December 2026; see the status note in [README.md](README.md). If it is correct, it implies the theorem below.

AI proof. A second AI session checked every step on 2026-12-31, reran the program of Proposition 3 and found no error. No mathematician has checked it.

Notation: f = sgn(s), s = Σ ω_i x_i, Σω_i² = 1, no ties (s ≠ 0 always), W = W^{≤1}[f] = Σ f̂(i)², F(u) = erf(u/√2) = P(|g| < u) (odd in u), G = F' = g₀ e^{-u²/2}, g₀ = √(2/π), g a standard normal.

**Theorem 1.** There is δ > 0 such that W > 2/π for every linear threshold function without ties that has at most three weights with |ω_i| > δ (Σω_i² = 1). Those three weights may have any size.

δ is not explicit, because the proof uses the Theorem in `small_weights.md` and a compactness argument. Proposition 3 below uses a computer.

## 1. Signs plus a Gaussian

For a ∈ R^k let W(a) = Σ_i c_i² + c_g², where c_i = E x_i F(a·x) and c_g = E G(a·x). This is the degree-1 weight of sgn(a·x + g), g counted as one coordinate. W does not change under permutations and sign changes of a. W(0) = 2/π.

**Lemma 2 (small a, k ≤ 3).** If 0 < max|a_i| ≤ 0.7 then W(a) > 2/π.

Proof. Let r = (1+|a|²)^{-1/2}, ω = ra, ρ = max ω_i, α = max a_i = ρ/r, and s = ω·x + rg. By Cauchy–Schwarz (E|s|)² ≤ W(a), so E|s| > g₀ is enough. With ψ(t) = e^{-r²t²/2} Π cos(ω_i t),

E|s| − g₀ = (2/π) ∫₀^∞ (e^{-t²/2} − ψ(t)) t^{-2} dt.

For ρt ≤ π/2 use 0 ≤ cos x ≤ exp(−x²/2 − x⁴/12); then ψ ≤ e^{-t²/2} e^{-ρ⁴t⁴/12}. For ρt > π/2 use ψ ≤ e^{-r²t²/2}. Substituting x = ρt, it is enough that P(α) > L(α), where

P = ∫₀^{π/2} e^{-x²/(2ρ²)} (1 − e^{-x⁴/12}) x^{-2} dx,  L = ∫_{π/2}^∞ e^{-x²/(2α²)} x^{-2} dx.

Since |a|² ≤ 3α², ρ ≥ κα with κ = (1+3·0.7²)^{-1/2}. With x = αz, P/α³ ≥ ∫₀^{π/(2α)} e^{-z²/(2κ²)} (1 − e^{-α⁴z⁴/12}) α^{-4} z^{-2} dz, which decreases in α. Also L' ≥ (π²/4) α^{-3} L ≥ 3L/α for α² ≤ π²/12, so L/α³ increases on (0, 0.7]. So α = 0.7 is the worst case. There the two sides are 0.0261 and 0.0201 (numerical quadrature). ∎

**Proposition 3.** W(a) > 2/π for every a ∈ R³, a ≠ 0.

*One sign, by hand.* W = F(t)² + G(t)². Its derivative is 2G(F − tG) > 0 for t > 0, because G decreases on [0, t].

*Two signs, by hand.* Let u = a₁+a₂ ≥ v = a₁−a₂ ≥ 0. Then W = (F(u)²+F(v)²)/2 + (G(u)+G(v))²/4. The derivative in v is G(v)[F(v) − v(G(u)+G(v))/2] ≥ G(v)[F(v) − vG(v)] ≥ 0, so W is smallest at v = 0. There 2(W − g₀²) = q(u) := F² + G²/2 + g₀G − (3/2)g₀², and q' = G·p, p = 2F − u(G+g₀), p(0) = 0, p' = g₀[(1+u²)e^{-u²/2} − 1]. p' is first positive, then negative, and p → −∞; so p is first positive, then negative, and q increases, then decreases. q(0) = 0 and q(∞) = 1 − 3/π > 0, hence q(u) > 0 for 0 < u < ∞.

*Three signs, by computer.* Let a₁ ≥ a₂ ≥ a₃ ≥ 0, B = a₁+a₂−a₃, C = a₁−a₂+a₃, D = −a₁+a₂+a₃, A = B+C+D. Then B ≥ C ≥ |D|, 2a₁ = B+C, and c₁, c₂, c₃ = (F(A)+F(B)+F(C)−F(D))/4, (F(A)+F(B)−F(C)+F(D))/4, (F(A)−F(B)+F(C)+F(D))/4, c_g = (G(A)+G(B)+G(C)+G(D))/4. `three_signs.py` covers the whole region {B ≥ C ≥ |D|, B+C ≥ 1.4}, infinite values included, by boxes (values above 7 are treated as [7, ∞]), and bounds W from below on each box using monotonicity of F and G. Result: W > 2/π + 10⁻⁶ on all of it; 133175 boxes were examined and none was left. The arithmetic is double precision with a slack of 10⁻¹⁰ in every F and G sum, not interval arithmetic. The rest is Lemma 2. ∎

## 2. Proof of Theorem 1

Suppose it is false. Then there are functions f_n without ties, W(f_n) ≤ 2/π, such that all weights except three tend to 0 uniformly. After symmetry the three have weights a₁ⁿ ≥ a₂ⁿ ≥ a₃ⁿ ≥ 0. Write s_n = aⁿ·x + R_n, r_n² = Var R_n; pass to a subsequence with aⁿ → a, r_n → r, |a|² + r² = 1.

**a = 0.** All weights tend to 0, against the Theorem in `small_weights.md` (W > 2/π when all weights are small).

**a ≠ 0, r > 0.** R_n/r_n → g in law, independent of x₁,x₂,x₃, with bounded second moments, and a·x + rg has no atoms. So f̂_n(i) → c_i(a/r) for i ≤ 3, and E f_n R_n/r_n → c_g(a/r). By Cauchy–Schwarz the weight on the other coordinates is at least (E f_n R_n/r_n)². So lim inf W(f_n) ≥ W(a/r) > 2/π by Proposition 3. Contradiction.

**r = 0.** Now |a| = 1. Let Z = {x ∈ {±1}³ : a·x = 0}. Off Z, f_n → sgn(a·x) in probability. By Bessel's inequality the vector of degree-1 coefficients of f_n differs by o(1) in ℓ² from that of sgn(a·x)1_{Z^c} + f_n 1_Z. The cases:

- Z empty. The limit is a function of three signs without ties: a dictator (W = 1) or the majority of three (W = 3/4).
- a = (b, b, 0). Z = {x₁ = −x₂}, probability 1/2. On Z, f_n is a threshold function h of the independent signs x₁, x₃ and the other coordinates, without ties. Let its coefficients be e, e₃, d. The coefficients of f_n are, up to o(1), (1/2 + e/2, 1/2 − e/2, e₃/2, d/2), so W(f_n) = 1/2 + e²/2 + (e₃²+|d|²)/4 + o(1) ≥ 1/2 + W(h)/4 + o(1). The bound W(h) ≥ 0.6 of `proof.md` gives 0.65 > 2/π. (The published bound 0.551 is enough too.)
- a = (b+c, b, c), b ≥ c > 0. Z = {±(1,−1,−1)}, probability 1/4. On Z, f_n is a threshold function of y = x₁ and the other coordinates; let e = E[f_n y | Z]. The first three coefficients are (3/4, 1/4, 1/4) + (e/4)(1,−1,−1) + o(1), so W(f_n) ≥ 11/16 + e/8 + 3e²/16 + o(1) ≥ 2/3 + o(1) > 2/π.

There are no other cases with |a| = 1 and a₁ ≥ a₂ ≥ a₃ ≥ 0. Every case contradicts W(f_n) ≤ 2/π. ∎

## 3. Critical points (any number of signs)

**Proposition 4.** For every k, ∇W(a) = 2M(c − c_g a), where M_ij = E x_i x_j G(a·x) is positive definite. So a is a critical point exactly when c_i = c_g a_i for all i, and then W(a) = (E|s|)², s = (a·x+g)/√(1+|a|²).

Proof. ∂_j c_i = M_ij; ∂_j c_g = −E (a·x) x_j G(a·x) = −(Ma)_j because G'(u) = −uG(u). Next, vᵀMv = E G(a·x)(v·x)² > 0 for v ≠ 0. At a critical point E|a·x+g| = a·c + c_g = c_g(1+|a|²) and W = c_g²(1+|a|²). ∎

The conjecture (with ≥) is equivalent to W(a) ≥ 2/π for all k and a, since W(λa) tends to the weight of sgn(a·x) as λ → ∞ when there are no ties.

Numerically (k ≤ 7, 600 random starts each, not exhaustive) every nonzero critical point found has W > 2/π; the lowest have 2, 4 or 6 equal weights: 0.6613, 0.6539, 0.6496.

What stops this from giving the whole conjecture: the infimum may be approached only as |a| → ∞, that is at a function of finitely many signs, where Proposition 4 says nothing.
