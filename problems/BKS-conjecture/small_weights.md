# Benjamini–Kalai–Schramm conjecture: the case of small weights

> A full proof of the conjecture was announced on 27 December 2026; see the status note in [README.md](README.md). A theorem of the same form as the one below was posted before this page, by S. Premkrishna on 25 December 2026.

Conjecture (Benjamini, Kalai, Schramm 1999, Remark 3.7; O'Donnell, *Analysis of Boolean Functions*, Conjecture 5.3): every linear threshold function f has W^{≤1}[f] ≥ 2/π.

**Theorem.** There are δ₀ > 0 and c₀ > 0 such that every f(x) = sgn(ω·x) on {±1}ⁿ with ‖ω‖ = 1, max|ω_i| ≤ δ₀ and ω·x ≠ 0 for all x satisfies W^{≤1}[f] ≥ 2/π + c₀Σω_i⁴. In particular W^{≤1}[f] > 2/π, and the order Σω_i⁴ is right: majority on n variables (n odd) has W¹ = 2/π + 1/(πn) + O(n^{−2}) and Σω_i⁴ = 1/n.

A threshold ω₀ is allowed: treat it as one more coordinate (this keeps W^{≤1}); it then has to be small too. The proof is by contradiction with sequences and gives no value of δ₀ or c₀. The proof was found and written by Claude (Anthropic). A second AI session went through every step on 31 December 2026. It found one wrong step (Section 4, coordinates i ≥ 3) and two places to spell out. All three are corrected here, and it also checked the version with c₀Σω_i⁴. No mathematician has checked it.

Known facts used: (K) E|Σa_iε_i| ≥ ‖a‖/√2 (Szarek), with equality only for two coordinates of equal size; (R) its stability (De–Diakonikolas–Servedio, *A robust Khintchine inequality*): if E|a·ε|/‖a‖ → 1/√2 then a/‖a‖ tends to (±1, ±1)/√2 up to a permutation and an error tending to 0 in ℓ².

## 0. Notation
x = ε are independent signs, s = ω·ε, δ = max|ω_i|, S = Σω_i⁴ (so δ⁴ ≤ S ≤ δ²), f̂-vector χ_i = E ε_i sgn s, K = E|s| = χ·ω. Let χ_⊥ be the part of χ orthogonal to ω. Then
W := W^{≤1} = K² + ‖χ_⊥‖². (0)
φ(t) = E cos(ts) = Πcos(ω_i t). ‖x‖ is the distance from x to πℤ; Q(t) = Σ‖ω_i t‖². Then |cos x| ≤ e^{−‖x‖²/2}, |φ| ≤ e^{−Q/2}, and √Q is subadditive.
Suppose the theorem fails: there is a sequence with δ → 0 and W ≤ 2/π + ηS, where η → 0 along the sequence. Limits and o(1) refer to it, and I pass to subsequences freely.

## 1. A sawtooth function
ψ(u) = ½ − {u} for non-integer u; ψ² = ¼ − {u}(1 − {u}) is continuous, ψ² = 1/12 + Σ_{m≥1} cos(2πmu)/(π²m²).
For γ = (γ_i) with |γ_i| ≤ ¼, possibly infinite with Σγ_i² < ∞, for τ ≥ 0 and a parity h ∈ {0, 1}, let u = Σγ_iε_i + τG, G standard Gaussian, σ² = Σγ_i² + τ² and Ψ(λ) = Eψ(λu + h/2)². Then
Ψ(1) = 1/12 + Σ_m (−1)^{hm} A_m/(π²m²), A_m = e^{−2π²m²τ²} Πcos(2πmγ_i). (1)

**Lemma 1.** For 0 < γ ≤ ¼ let g(γ) = Σ_{m≥1} |cos 2πmγ|^{1/(8γ²)}/m². Then g(γ) ≤ π²/24, with equality only for γ = ¼, and g stays away from π²/24 when γ stays away from ¼.
Proof. Let c_m = cos(mφ), φ = 2πγ = π/2 − x, and C(y) = Σcos(my)/m² = π²/6 − πy/2 + y²/4 on [0, 2π]. From cos² = ½ + ½cos 2· and cos⁴ = 3/8 + ½cos 2· + ⅛cos 4·,
Σc_m²/m² = π²/24 + x²/2, Σc_m⁴/m² = π²/24 − πx/4 + x².
Let P = 1/(8γ²) = 2/(1 − 2x/π)² ≥ 2 + 8x/π.
- γ ≥ 1/√32: then P = 2 + q with 8x/π ≤ q ≤ 2, and |c|^{2+q} ≤ (1 − q/2)c² + (q/2)c⁴. So g ≤ π²/24 + x²/2 + (q/2)(x²/2 − πx/4). As x ≤ 0.47 < π/4 the bracket is negative, so g ≤ π²/24 + x²/2 + (4x/π)(x²/2 − πx/4) = π²/24 − x²/2 + 2x³/π, which is < π²/24 for 0 < x < π/4.
- 0.15 ≤ γ < 1/√32: P ≥ 4, g ≤ Σc_m⁴/m² = π²/24 − x(π/4 − x), and x lies in (0.45, 0.63), so this is smaller by at least 0.09.
- 1/8 < γ < 0.15: P ≥ 5, so |c|^P ≤ ¾c⁴ + ¼c⁸. The first sum is ≤ π²/24 as before (0 < x < π/4). For the second use the formula of the next item with C(2φ) ≤ −0.205, C(4φ) ≤ −0.72, C(6φ) ≤ 0.76, C(8φ) ≤ π²/6 (C extended with period 2π): it is ≤ 0.27. So g ≤ 0.38.
- 1/12 ≤ γ ≤ 1/8: P ≥ 8, g ≤ Σc_m⁸/m² = (35/128)(π²/6) + (7/16)C(2φ) + (7/32)C(4φ) + (1/16)C(6φ) + (1/128)C(8φ). All arguments lie in [0, 2π] and C is convex there, so the maximum over φ ∈ [π/6, π/4] is at an end: 0.394 at π/6 and 0.180 at π/4. Both are < 0.4112 = π²/24.
- γ < 1/12: for m ≤ 3 we have mφ ≤ π/2, so |c_m|^P ≤ e^{−m²φ²P/2} = e^{−π²m²/4}. So g ≤ e^{−π²/4} + e^{−π²}/4 + e^{−9π²/4}/9 + Σ_{m≥4}1/m² < 0.0849 + 0.2839 < 0.37. ∎

**Lemma 2.** Let σ² ≥ 1/8. Then Ψ(1) ≤ 1/8, with equality only if τ = 0, all nonzero γ_i are ±¼, and their number is even (*quarter case*). More generally, if objects with σ² ≥ 1/8 (also σ = ∞, meaning A_m bounded in modulus by the value for some finite sub-object with σ² ≥ 1/8) have Ψ(1) → 1/8, then A_m → 0 for each odd m and A_m → 1 for each even m.
Proof. |A_m| = exp(−∫ r_m dν) with ν = Σγ_i²δ_{γ_i} + τ²δ_0 of mass σ² and r_m(γ) = −γ^{−2} ln|cos 2πmγ|, r_m(0) = 2π²m². By Jensen, Σ|A_m|/m² ≤ σ^{−2}∫ Σ_m e^{−σ²r_m(γ)}/m² dν(γ) ≤ σ^{−2}∫ g dν ≤ π²/24, where g(0) := Σe^{−π²m²/4}/m² < 0.09. By (1), Ψ(1) ≤ 1/12 + 1/24. If Ψ(1) → 1/8, Lemma 1 forces the presence of some γ_i → ±¼, so A_m → 0 for odd m. Then Σ_{m even} A_m/m² → π²/24 = Σ_{m even} 1/m², so A_m → 1 for even m. For a fixed object A₂ = 1 gives cos 4πγ_i = ±1 for all i with an even number of −1, and τ = 0. ∎

**Lemma 3.** Let 0 < σ² ≤ 1/8.
(a) h = 1: Ψ(1) ≤ σ² , and Ψ(1) < 1/8 except in the quarter case.
(b) h = 0: let Θ = lim_{λ↑1} (Ψ(λ) − Ψ(1))/(1 − λ). Then Θ ≥ 0 and Ψ(1) − Θ²/(4σ²) ≤ (1 − κ²)/4 ≤ 1/8, κ = E|u|/σ. Equality with 1/8 only if τ = 0 and exactly two γ_i are nonzero, of equal size (*pair case*).
Proof. (a) ψ(u + ½)² is the squared distance from u to the nearest integer, at most u². For σ² = 1/8 use Lemma 2.
(b) Let k = ⌈|u|⌉ − 1 for u ≠ 0, J = (k + ½)sgn u. Just below λ = 1, ψ(λu) = J − λu, so Θ = 2E[u(J − u)]. As J² = ¼ + k(k + 1) and uJ = ½|u| + k|u|, EuJ ≥ ½κσ ≥ σ², because κ ≥ 1/√2 and σ ≤ 1/√8 give κ/σ ≥ 2. So Θ ≥ 0. Also Ψ(1) = E(J − u)², and expanding,
Ψ(1) − Θ²/(4σ²) = EJ² − (EuJ)²/σ² = ¼ + Ek(k + 1) − (κ/2 + Ek|u|/σ)² ≤ (1 − κ²)/4 + E[k(k + 1) − (κ/σ)k|u|] ≤ (1 − κ²)/4,
since k(k + 1) ≤ 2k² ≤ 2k|u| for k ≥ 1. Now use (K); it is strict if τ > 0 (approximate and use (R)). (Values u = 0 have ψ² = ¼ and add nothing to Θ; the formulas hold with J² = ¼, uJ = 0.) ∎

## 2. Fourier formula and location of the peaks
K = (2/π)∫₀^∞ (1 − φ)t^{−2}dt. For t ≤ 1/δ, φ = exp(−t²/2 − St⁴/12 + O(t⁶Σω_i⁶)) and Σω_i⁶ ≤ δ²S. So
K = √(2/π)(1 + S/12) + B + o(S), B = −(2/π)∫_{1/δ}^∞ φ(t)t^{−2}dt. (2)
Since K² ≤ W ≤ 2/π + o(S): −B ≥ √(2/π)(S/12)(1 − o(1)). (3)

For C > 0 let S_C = {t ≥ 1/δ : Q(t) ≤ C}. Let L = log(1/S), C₀ = 20L, C_{i+1} = (M + 1)²C_i for i < 14, M fixed for now. All these are O(log 1/δ). Let R denote any quantity O(√log(1/δ)), with constants depending on M.
- Coordinates with ω_i² ≤ 2S carry at least half of Σω_i² = 1. So Q(t) ≥ t²/2 for t ≤ c/√S, and S_{C_i} ⊂ [c/√S, ∞). For t ≤ π/(2δ), Q(t) = t². So if Q(t) ≤ C_i, then t ∈ S_{C_i} or t ≤ R.
- Off S_{C₀} (and t ≥ 1/δ), |φ| ≤ S^{10}, a contribution o(S) to B. So S_{C₀} ≠ ∅ by (3).
- *S from below.* Let t ∈ S_{C_i} and ε → 0 slowly. Coordinates with ω_i t ≤ ε have total ω_i²-mass ≤ C_i/t² = o(1). Those with ω_i t ∈ [ε, π − ε] number ≤ C_i/ε², mass ≤ δ²C_i/ε² = o(1). The others have ω_i ≥ (π − ε)/t. So S ≥ (π²/t²)(1 − o(1)). (4)
- *Area.* For t ∈ S_{C_i}: ∫_{|r|≤R}|φ(t + r)|dr ≤ √(2π)(1 + o(1)). Indeed write ω_i t ≡ α_i mod π, |α_i| ≤ π/2. The O(C_i) coordinates with |α_i| > π/2 − 1/10 have mass o(1); for the others ‖ω_i(t + r)‖ = |α_i + ω_i r|, and the sum of (α_i + ω_i r)² is a quadratic in r with leading coefficient 1 − o(1). (5) If the integral tends to √(2π), the minimum over r of that sum tends to 0 and no coordinate is near ±π/2.
- *Spacing.* The difference of two points of S_{C_i} is in S_{C_{i+1}} or ≤ R.

Let θ_i = min S_{C_i}, decreasing in i. If θ₀ ≥ 4θ₁₄, then by (5) and the spacing −B ≤ (2/π)√(2π)(1 + o(1))(θ₀^{−2} + (θ₀θ₁)^{−1}) ≤ 2√(2/π)·(5/16)θ₁₄^{−2}(1 + o(1)), while (3), (4) give −B ≥ √(2/π)(π²/12)θ₁₄^{−2}(1 − o(1)); but 0.625 < 0.822. Contradiction. As 0.9¹⁴ < 1/4, some i < 14 has θ_{i+1} > 0.9θ_i. Fix it; θ := θ_i, C := C_i. Then:
(6) −B = O(θ^{−2}), so S = O(θ^{−2}) by (3); with (4), S ≍ θ^{−2}, S ≥ (π²/θ²)(1 − o(1)), and θ^{−1} ≥ cδ² because S ≥ δ⁴.
(7) S_C ∩ [0, (M + ½)θ] lies within R of {θ, 2θ, …, Mθ}: if mθ is the nearest multiple to t, √Q(t − mθ) ≤ (M + 1)√C and |t − mθ| ≤ θ/2 < θ_{i+1}. The part t > (M + ½)θ contributes O(1/(Mθ²)) to B.
Moving θ by O(R) keeps all this with a new R. From now on M → ∞ so slowly that all o(1) above remain o(1), and errors O(1/M) become o(1).

## 3. The limit object
Write ω_iθ = πn_i + α_i, n_i ∈ ℤ, |α_i| ≤ π/2, γ_i = α_i/(2π). Let h ≡ Σn_i mod 2.
*Centring.* If Σα_i² is bounded, move θ to a local minimum of Q; then Σα_iω_i = 0 (minima of Q are not at its kinks, which are local maxima of the summands). The change is O(1).
Pass to a subsequence such that the decreasing rearrangement of |γ_i| converges entrywise to (γ_i*).

**Case I: Σα_i² bounded.** Let τ² = lim Σγ_i² − Σγ_i*², u and Ψ the object of Section 1. For each fixed m,
∫_{|r|≤R} φ(mθ + r)dr → √(2π)(−1)^{hm}A_m. (8)
Proof: finitely many coordinates have |α_i| ≥ ε, and there ω_i r → 0. For the others ln cos(mα_i + ω_i r) = −(mα_i + ω_i r)²/2 + O((mα_i + ω_i r)⁴), and Σα_iω_i over them tends to 0. ∎
By (2), (6), (7), (8), with Σ_{m≥1}(−1)^{hm}A_m/m² = π²(Ψ(1) − 1/12):
K ≥ √(2/π)(1 + π²/(12θ²)) − 2√(2/π)π²θ^{−2}(Ψ(1) − 1/12) + o(θ^{−2}), hence
K² ≥ 2/π + (8π/θ²)(1/8 − Ψ(1)) + o(θ^{−2}). (9)
**Case II: Σα_i² → ∞ on every choice of θ within R.** Then (9) holds with Ψ(1) replaced by 1/12 + limsup Σ_m|Ã_m|/(π²m²), where √(2π)Ã_m is the integral in (8). For every finite set I of coordinates |Ã_m| ≤ Π_{i∈I}|cos mα_i| + o(1) (argument of (5)). If for some finite I Σ_Iγ_i² ≥ 1/8 in the limit, Lemma 2 applies. Otherwise infinitely much of Σα_i² sits on coordinates tending to 0, the minimum over r of Σ(mα_i + ω_i r)² tends to ∞ for each m by the choice of θ, and all Ã_m → 0.

By (6), ηS = o(θ^{−2}). So by (0), (9) and W ≤ 2/π + ηS: 
liminf θ²‖χ_⊥‖² ≤ 8π(Ψ(1) − 1/8), in particular Ψ(1) ≥ 1/8, and Case II occurs only with Ã_m → 1 for even m, → 0 for odd m. (10)
The signs in (10): √(2π)Ã_m is the integral of φ itself, not of |φ|, and (9) holds with 1/12 + limsup ΣÃ_m/(π²m²). Then W ≤ 2/π + o(θ^{−2}) gives limsup ΣÃ_m/m² ≥ π²/24, while limsup of Σ|Ã_m|/m² is at most π²/24, the odd terms tend to 0 and Σ_{m even}1/m² = π²/24. So Ã_m → 1, not only |Ã_m| → 1.
By Lemmas 2 and 3 the following cases remain:
(A) Case I, h = 0, σ = 0 (then Ψ(1) = ¼);
(B) Case I, h = 0, 0 < σ² ≤ 1/8, not a pair case;
(P) Case I, h = 0, pair case (|γ_1| = |γ_2| = β ∈ (0, ¼], all other limits 0, τ = 0);
(Q) Ã_m → 1 for even and 0 for odd m, and not (P): there are infinitely many, or an even number ≥ 4, of coordinates with γ_i → ±¼ (for an even number of quarters, two of them is (P) after replacing (n_1, α_1) by (n_1 ± 1, α_1 ∓ π), which changes h if needed; note that h = 1 with two quarters becomes h = 0).

## 4. Lower bounds for χ_⊥
**(B), and first part of (P).** Let D = Σα_iε_i/θ, s_λ = s − (1 − λ)D, K(λ) = E|s_λ|. K(λ) is convex and E[D sgn s] = K′(1), so for fixed λ < 1, χ·(α/θ) ≥ (K(1) − K(λ))/(1 − λ). The coefficients of s_λ are ω_i − (1 − λ)α_i/θ, with squared norm 1 + (1 − λ)²|α|²/θ² (centring), sum of fourth powers S + o(θ^{−2}), and ω^λ_iθ = πn_i + λα_i. Sections 2 and 3 apply to s_λ with the same θ: √Q_λ(t) ≥ √Q(t) − |α|t/θ for t ≤ (M + 1)θ, and beyond that points of S_C for s_λ are ≥ 0.8θ apart, since a smaller difference would be a point of S_{C_{i+1}} below θ_{i+1}. So
K(1) − K(λ) = √(2/π)θ^{−2}(2π²(Ψ(λ) − Ψ(1)) − (1 − λ)²|α|²/2) + o(θ^{−2}).
Divide by (1 − λ)|α|/θ, |α| = 2πσ + o(1), and let λ ↑ 1 after the limit. As α ⊥ ω, with α̂ = α/|α|:
θ χ_⊥·α̂ ≥ √(2/π)·πΘ/σ − o(1), so θ²(χ_⊥·α̂)² ≥ 8π·Θ²/(4σ²) − o(1). (11)
In case (B) this and Lemma 3(b) contradict (10). In case (P) it gives (10) with equality, and one more orthogonal direction with θ|χ_⊥·t| ≥ c > 0 suffices.

**Pointwise inequality.** If s = s₀ + ℓ, then ℓ sgn(s) ≥ ℓ sgn(s₀) with sgn 0 = 0, and = |ℓ| where s₀ = 0. So
E ℓ sgn s ≥ E ℓ sgn(s₀) + E|ℓ|1_{s₀=0}. (12)

**(A).** Let R₁ = Σn_iε_i (even), s₀ = (π/θ)R₁, ℓ = D, α ⊥ ω. As σ = 0, |α| → 0; this is used in (13). Also α ≠ 0: otherwise s = s₀ vanishes with positive probability, which is excluded. For an even integer 2j, sgn j = (1/π)∫₀^π sin(jτ)cot(τ/2)dτ. With F(τ) = Πcos(n_iτ/2) and y = θτ/(2π) ∈ [0, θ/2],
E α̂·ε sgn R₁ = (1/π)∫₀^π Σα̂_i tan(n_iτ/2)F(τ)cot(τ/2)dτ.
Put Q₀(y) = Σ‖πn_iy/θ‖². √Q₀ and √Q differ by at most |α| = O(1) on this range. So a point with Q₀ ≤ C has Q ≤ C_{i+1}, and as y ≤ θ/2 < θ_{i+1} it lies in [0, R]. By Cauchy–Schwarz |Σα̂_i tan(x_i)Πcos x_j| ≤ (Σsin²x_iΠ_{j≠i}cos²x_j)^{1/2} ≤ const·e^{−Q₀/4}, so only y ≤ R matters. There πn_i/θ = ω_i − α_i/θ and Σα̂_iω_i = 0, so Σα̂_i tan(πn_iy/θ) = O(|α|y/θ + y³(Σω_i⁶)^{1/2}) = o(1/θ)(1 + y³) by (6). With cot(τ/2) ≤ θ/(πy) and dτ = (2π/θ)dy, the expectation is o(1/θ). (13)
Next p := P(R₁ = 0) = (1/π)∫₀^πF = (2/θ)∫₀^{θ/2}F dy = (√(2π)/θ)(1 + o(1)), and in the same way E cos(zα̂·ε)1_{R₁=0} = p(Πcos(zα̂_i) + o(1)) for fixed z, E(α̂·ε)²1_{R₁=0} = p(1 + o(1)). Since E|X| = (2/π)∫(1 − E cos zX)z^{−2}dz, dominated by min(z², 2)/z², E|α̂·ε|1_{R₁=0} = p(E|α̂·ε| + o(1)). So by (12), (13), with κ = lim E|α̂·ε|:
θ χ_⊥·α̂ ≥ √(2π)κ − o(1), θ²(χ_⊥·α̂)² ≥ 2πκ² − o(1) ≥ π − o(1).
(10) requires ≤ 8π(¼ − 1/8) = π. So κ = 1/√2, and by (R) α̂ → (±1, ±1, 0, …)/√2. This is like (P) with β = 0; again one more direction is needed.

**Second direction for (P) and for (A) with κ = 1/√2.** Replace ε₂ by −ε₂ if necessary (n₂, ω₂ also change sign) so that α₁, α₂ have the same sign. Now centre θ by Σ_{i≥3}α_iω_i = 0; this moves θ by o(1) and changes α̂ by o(1). Let ᾱ = (α₁ + α₂)/2,
s₀ = (π/θ)Σn_iε_i + ᾱ(ε₁ + ε₂)/θ, ℓ = (½(α₁ − α₂)(ε₁ − ε₂) + Σ_{i≥3}α_iε_i)/θ, t = coefficient vector of ℓ, normalised.
(ℓ ≠ 0, otherwise s has a zero, because P(s₀ = 0) > 0 below.) Then t₁ = −t₂, Σ_{i≥3}t_iω_i = 0, and t is orthogonal to (1, 1, 0, …), so t·α̂ → 0. I show θχ_⊥·t ≥ c.
Let R₃ = Σ_{i≥3}n_iε_i, d = n₁ − n₂.
- *Coordinates i ≥ 3.* Given ε₁, ε₂, s₀ = (π/θ)(R₃ + c) with c fixed. If ε₁ = −ε₂, c = ±d is an integer and R₃ + c is even; by the formula for sgn j in (A), E Σt_iε_i sgn(R₃ + c) = (1/π)∫₀^π cos(cτ/2)Σt_i tan(n_iτ/2)F₃(τ)cot(τ/2)dτ = o(1/θ), as in (13). If ε₁ = ε₂, c = ±(n₁ + n₂ + e) with e = 2ᾱ/π, 0 < |e| ≤ 1 (if ᾱ = 0 it is an integer again), and R₃ ± (n₁ + n₂) is even. So sgn(R₃ + c) = sgn(R₃ + c′) with c′ = ±(n₁ + n₂ + sgn e), and R₃ + c′ is odd. For odd k, sgn k = (1/π)∫₀^π sin(kτ/2)/sin(τ/2) dτ, so E Σt_iε_i sgn(R₃ + c′) = (1/π)∫₀^π cos(c′τ/2)Σt_i tan(n_iτ/2)F₃(τ)/sin(τ/2) dτ. As 1/sin(τ/2) ≤ π/τ = θ/(2y), the estimate of (13) applies and this is o(1/θ) too.
- *Coordinates 1, 2.* E t₁(ε₁ − ε₂)sgn s₀ = t₁E sgn(R₃ + d) = (t₁/π)∫₀^π sin(dτ/2)F₃cot(τ/2)dτ = t₁√(2π)(d/θ)(1 + O(δ²)) + o(1/θ). As |d|/θ = O(δ), the error is O(δ³) = o(1/θ) by (6). On the other hand K ω·t = K t₁(ω₁ − ω₂) = √(2/π)t₁(πd + α₁ − α₂)/θ + o(1/θ) = t₁√(2π)d/θ + o(1/θ).
So E(t·ε)sgn s₀ = K ω·t + o(1/θ). As χ·t = Kω·t + χ_⊥·t, (12) gives χ_⊥·t ≥ E|t·ε|1_T − o(1/θ), T = {ε₁ = −ε₂, R₃ + dε₁ = 0} ⊂ {s₀ = 0}.
- *Tie term.* X = t·ε. P(T) = ½·(2/θ)∫₀^{θ/2}cos(πdy/θ)F₃dy ≍ 1/θ. E X²1_T = P(T)(4t₁² + Σ_{i≥3}t_i² + o(1)) ≥ P(T)(1 − o(1)) (mixed terms: products of two factors Σt_i tan(n_iτ/2) = o(1), and one factor times sin(πdy/θ) = o(1)). E e^{|X|}1_T ≤ (const/θ)∫Π(cos²x_i + c t_i²)^{1/2}dy ≤ const/θ with x_i = πn_iy/θ, as Π(cos²x_i + ct_i²)^{1/2} ≤ C exp(−½Σsin²x_i) and sin²x ≥ (4/π²)‖x‖². So E X⁴1_T ≤ C/θ and by Hölder E|X|1_T ≥ (EX²1_T)^{3/2}(EX⁴1_T)^{−1/2} ≥ c/θ.
With (11) in case (P), and with the bound of (A) in case (A), θ²‖χ_⊥‖² exceeds the bound in (10) by c² − o(1), because t·α̂ → 0. Contradiction.

**(Q).** By (5) (last sentence) applied at 2θ, after moving to a nearby θ̂ = 2θ + O(R): ω_iθ̂ = πν_i + μ_i with Σμ_i² → 0, Σμ_iω_i = 0, and Σν_i even because Ã₂ → 1 with its sign (see (10)). The number N_o of odd ν_i is even, and ≥ 4. Take s₀ = (π/θ̂)Σν_iε_i, ℓ = Σμ_iε_i/θ̂, t = μ/|μ| ⊥ ω. Repeat (A) with y = θ̂τ/(2π) ∈ [0, θ̂/2]. Besides [0, R] there is now a window |y − θ̂/2| ≤ R where Q₀ ≤ C. There each odd coordinate has |cos x_i| = O(δR). In E t·ε sgn(s₀) one such factor may be replaced by a sine, in E(t·ε)²1_{s₀=0} two; as N_o ≥ 4, at least two small factors remain, and the window contributes o(1/θ). So E t·ε sgn s₀ = o(1/θ), P(s₀ = 0) ≍ 1/θ, E(t·ε)²1_{s₀=0} = P(s₀ = 0)(1 + o(1)), and E(t·ε)⁴1_{s₀=0} ≤ C/θ by the exponential-moment bound. So θχ_⊥·t ≥ c > 0. But here Ψ(1) = 1/8 in (10), which requires θ²‖χ_⊥‖² → 0 along a subsequence. Contradiction. ∎

## Remarks
- Size of c₀: for 2m equal weights plus a vanishing Gaussian tail, W = (2/π)(1 + (1/π − ¼)/m + O(m^{−2})) and Σω_i⁴ → 1/(2m), so c₀ ≤ (4/π)(1/π − ¼) ≈ 0.087. In 30000 random examples (20 to 51 equal weights, up to 5 others, a Gaussian tail) the smallest value of (W − 2/π)/Σω_i⁴ was 0.081, at 20 equal weights.
- In Case I the computation suggests θ²(W − 2/π) → 8π(1/8 − H) + (extra from S > π²/θ²), where H is the Fourier weight of ψ(u + h/2) on levels ≥ 2. I compared this with exact values for N equal weights plus up to 6 others, N = 400, 401, 1600, 1601: agreement to about three digits. The margin is not large: 1/8 against a largest observed H of 0.088.
- What is not covered: any LTF with a weight that is not small. For those see `proof.md`.
