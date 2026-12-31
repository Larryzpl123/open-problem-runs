# The error term for the frustration index of the hypercube

Notation follows L. Wang, arXiv:2611.14906. F_n is the frustration index of the fully frustrated n-cube, and F_n = (n − μ_n)2^{n−2}, where μ_n ≤ √n is the largest mean local field of a Boolean switching. Wang proves √n − μ_n ≤ C/√n for an absolute constant C, notes that C ≥ 2 − √2 is forced by n = 2, says that some C < 1 is admissible, and leaves open whether C = 2 − √2 is enough (last section of the paper).

Put L(n) = √n(√n − μ_n). The question is whether L(n) ≤ 2 − √2 = 0.5857… for every n.

**Theorem 1.** limsup L(n) = 1/2 along odd n, and 1/2 ≤ limsup L(n) ≤ 5/9 along even n.

So L(n) < 2 − √2 for all but finitely many n. The proof gives no practical bound on the exceptions.

**Theorem 2 (computation).** L(n) ≤ 2 − √2 for 2 ≤ n ≤ 2000, with one exact certificate for each n.

The range between 2000 and the threshold in Theorem 1 is not settled here.

The lower bound 1/2 in Theorem 1 is Wang's: μ_{r²+1} = r, so L(r²+1) = √n/(√n + r) → 1/2, and r²+1 takes both parities.

## 1. Refinement

Γ_1, …, Γ_d are the signed adjacency operators of the d-cube. They anticommute, Γ_i² = 1, and Γ_w = Σ w_iΓ_i satisfies Γ_w² = |w|². A *perfect* vector is a real unit vector û such that Γ_û f = f for some Boolean f (values ±1).

**Lemma 1 (Kesidis).** Let j ≥ 1, let a, b be real and c = (a − b)/2^j. If (a, b, rest) is perfect then so is (a − c, b + c, c, …, c, rest), with 2^{j+1} − 2 copies of c.

For j = 1 this is Wang's pair refinement. The lemma is due to C. Kesidis (Zenodo 10.5281/zenodo.25663124, Lemma 1), who also proves it with the Hamming code. A proof is included to keep this file self-contained.

*Proof.* Put ε = 2^{−j} and M = 2^{j+1} − 1. The new operator is aG_1 + bG_2, where
G_1 = (1 − ε)Γ_1 + εΓ_2 + εS, G_2 = εΓ_1 + (1 − ε)Γ_2 − εS, and S is the sum of the other M − 1 operators. We need a linear map T from functions on the 2-cube to functions on the (M+1)-cube of the form (Tf)(x) = ±f(φ(x)) with G_iT = TΓ_i for i = 1, 2 and with parity preserved. As in Wang's Lemma 2.1, T ⊗ 1 then handles the remaining coordinates.

First, G_1 has a Boolean eigenfunction u. Let H ⊂ {0,1}^M be the Hamming code, η its indicator, A the sum of the M signed adjacency operators of the M-cube, and g = Aη. Every point outside H has exactly one neighbour in H and points of H have none. So g = 0 on H and g = ±1 off H, and g ± η are Boolean. Also Ag = Mη. On the (M+1)-cube with first weight 2^j − 1 and the others 1, the operator sends (g + η, g − η) to (Mη + g + (2^j − 1)(g − η), (2^j − 1)(g + η) − Mη + g) = 2^j(g + η, g − η). Dividing by 2^j gives G_1u = u with u = (g + η, g − η).

Second, v = G_2u is Boolean. Since G_1 + G_2 = Γ_1 + Γ_2, at a point x we have v(x)u(x) = h_1 + h_2 − 1, where h_i = u(x)(Γ_iu)(x) = ±1. From G_1u = u, (2^j − 1)h_1 + h_2 + (M − 1 other signs) = 2^j. If h_1 = −1, all M other signs must be +1, so h_2 = +1. Hence h_1 and h_2 are not both −1, and v(x)u(x) = ±1.

G_1 and G_2 anticommute and square to 1, because the coefficient vectors are orthonormal: 2ε(1 − ε) − (M − 1)ε² = 0. So G_1u = u, G_1v = −v, G_2u = v, G_2v = u. On the 2-cube, Γ_1·1 = 1, Γ_1χ = −χ, Γ_2·1 = χ, Γ_2χ = 1 with χ(s, t) = (−1)^s. Let φ(x) = (s, t), where (−1)^s = v(x)u(x) and s + t has the parity of x, and put (Tf)(x) = u(x)f(φ(x)). Then T1 = u and Tχ = v, and T commutes with the parity operator P. As P anticommutes with all the Γ's, the relations G_iT = TΓ_i on 1 and χ give the same relations on P1 and Pχ. These four functions span all functions on the 2-cube. ∎

Changing the sign of a coordinate of a perfect vector, permuting coordinates, and adding a coordinate 0 keep it perfect. The sign change is conjugation by multiplication with (−1)^{x_i}.

**Lemma 2.** Let û be perfect and w an integer vector with |w|² = n whose nonzero entries have gcd a power of two. Then μ_n ≥ w·û.

*Proof.* Let Γ_ûf = f. As Γ_iΓ_û + Γ_ûΓ_i = 2û_i, we get ⟨f, Γ_if⟩ = û_i, so ⟨f, Γ_wf⟩ = w·û. If some w_i = 0, restrict f to the better of the two faces in direction i. Now all weights are nonzero, and after sign changes positive. Wang's Theorem 2.2 lifts f to the n-cube with the same mean local field. ∎

Write m = w·û and d² = n − m². Then L(n) ≤ √n·d²/(√n + m), so **L(n) ≤ d²/2 + o(1)** when d² is bounded.

## 2. Bookkeeping

Start with t = 2q even, a perfect û⁰ with tû⁰ integral, and an integer vector Δ. Apply the same refinements to û⁰, Δ and B⁰ = tû⁰ + Δ. The refinement map is a linear isometry. We only use a refinement when the difference in B⁰ is divisible by 2^j, so B = tû + D stays integral. Each coordinate carries a *row* (value, u, δ), with value = tu + δ. A coordinate may be used with the opposite sign, which negates its row. The odd part of the gcd of the values does not change.

At the end add 1 to c distinct signed coordinates x_1, …, x_c. With k = |Δ|² and ρ = Δ·û⁰ + Σu_{x_i}, the result w satisfies w·û = t + ρ and

n = |w|² = |B⁰|² + c + 2Σ value(x_i),  **d² = k + c + 2Σδ_{x_i} − ρ²**.  (2.1)

So n fixes the sum of the values that are needed. The rows determine d².

## 3. Making weights

**Lemma 3 (after Wang, Lemma 4.1).** From two coordinates of value q and log₂q + 2 coordinates of value 1, refinements produce a coordinate of any prescribed value a with 0 ≤ a ≤ q/2.

*Proof.* Wang's induction. For a = 0 use a zero coordinate, for a = 1 a coordinate of value 1. Otherwise keep one q and split the other into two copies each of ⌊q/2⌋ and ⌈q/2⌉ = v, using one 1 if q is odd. Let e be the element of {0, ⌊q/2⌋, q} nearest to 2a and b = |2a − e| ≤ v/2. If b > 0, make b from the two copies of v. If one of b, e is 0, the other is 2a and splits into four copies of a. If b = e then e = a. Otherwise b ≡ e (mod 2) and a is their half-sum or half-difference. Each level uses at most one 1. ∎

**Lemma 4 (supply).** Let S be a set of coordinates containing one of value H ≥ t/16 such that either
(i) H is even and the odd part of gcd(S) is 1, or
(ii) H is odd and S also contains two copies of an odd r ≠ H with gcd(H, r) = 1.
Fix p. If t is large in terms of p, S can be refined to contain a pair of equal values ≥ t/70, p further disjoint pairs with values ≥ c_pt, where c_p > 0, and as many 1's as p + 1 uses of Lemma 3 need, with one 1 to spare.

*Proof.* In case (i) split H into four copies of a = H/2, set two aside, and let R be everything else. In case (ii) refine (H, r) into two copies of a = (H + r)/2 or |H − r|/2, whichever is larger, which are set aside, and two copies of the other; again R is everything else. The odd part of gcd(R) is 1. In case (ii) R contains r and either (H − r)/2 or (H + r)/2, and gcd(H, r) = 1. By the argument for Wang's Theorem 2.2, R refines to coordinates all equal to 1. The sum of squares of R is at least 2(H/2)² in case (i). In case (ii) with r < H it is at least 2((H − r)/2)² + r² ≥ H²/3, and with r > H it is at least r². So there are at least t²/800 ones. Here a ≥ H/2 ≥ t/32. A pair (a, a) splits into two disjoint pairs, with values at least (a − 1)/2, using at most two 1's. One of them is ≥ t/70 and is kept. The other is split repeatedly. ∎

## 4. Steering

**Lemma 5.** Let Y, Z be signed coordinates with values of opposite signs, t/16 ≤ |Y|, |Z| ≤ 2t, and let the other coordinates include a set S as in Lemma 4. Fix 0 < τ, η < 1/2. If t is large in terms of τ, η, then for every integer T with (1 − τ)min(Y, Z) ≤ T ≤ (1 − τ)max(Y, Z) refinements produce a coordinate of value exactly T with δ = (1 − λ)δ_Y + λδ_Z + O(η), λ = (T − Y)/(Z − Y). A coordinate of value 1 outside it remains.

*Proof.* All rows have |u| ≤ 1 and |δ| ≤ |Δ|, which is at most √2 below. We use two moves.

*Correction.* Let κ be an integer and J ≥ 1. If b is a coordinate of value Y + 2^Jκ, refining (Y, b) with exponent J replaces Y by Y + κ. The row changes by O(2^{−J}).

*Contraction.* If Y ≡ Z (mod 2^j), refining (Y, Z) moves both towards each other by (Z − Y)/2^j. The gap is multiplied by 1 − 2^{1−j}.

Choose K with 2^{−K} ≤ min(τ/2, η), and put y* = T/(1 − 2^{−K}). By the condition on T and the opposite signs, y* lies between Y and Z. Exchange Y and Z if necessary so that y* is at least as close to Y as to Z. Without corrections, contractions with exponents j_1, …, j_s move Y the fraction (1 − g)/2 of the way to Z, where g = Π(1 − 2^{1−j_i}). Products of factors 1/2, 3/4, 7/8, … come within any fixed distance of any number in [0, 1], with a bounded number of factors and bounded exponents. To see this, multiply by 1/2 while the target ratio is at most 1/2. After that, if the ratio still needed is 1 − x with 2^{−k} ≤ x < 2^{−k+1} and k ≥ 2, the factor 1 − 2^{−k} leaves x' = (x − 2^{−k})/(1 − 2^{−k}) < 2x/3. So we can choose s and the exponents, bounded in terms of K, such that this process would bring Y within 2^{−K}t/400 of y*.

Before each contraction correct Y so that Y ≡ Z (mod 2^{j_i}). For this take κ ≡ Z − Y (mod 2^{j_i}). The required b is prescribed only modulo 2^{J+j_i}, so we may take |b| ≤ 2^{J+j_i}, which is bounded. Lemma 3 makes it from one of the smaller pairs of Lemma 4 when t is large. Each correction moves Y by O(2^{−J}t) and its row by O(2^{−J}). There are s of them, and J is chosen after s, so that their total effect is below 2^{−K}t/400 on the value and below η on the row.

Now |Y − y*| ≤ 2^{−K}t/200. Take a last correction with exponent K and κ = T − Y. It needs b = Y + 2^K(T − Y) = (2^K − 1)(y* − Y), so |b| ≤ t/200 < (t/70)/2. Lemma 3 makes b from the large pair. The row changes by O(2^{−K}) = O(η). The value is now T. All moves are affine in the rows, so δ is the stated interpolation up to O(η). ∎

## 5. Four constructions

t = 2q is even and o denotes the odd part of t. Errors O(η) in d² come from Lemma 5. Below, τ > 0 is small and fixed, and “except near the ends” means that a proportion τ of the range of T is left out at each end, as Lemma 5 requires. The ends are treated in §6.

**A.** Start from (t, 1), that is Δ is one unit vector on a zero coordinate, k = 1. Refining (t, 0) with 2^j = t/o gives (t − o, o, …, o) with 2t/o − 1 ≥ 3 copies of o. Its first coordinate has û-entry U = 1 − o/t ≥ 1/2. Refining (t − o, 1) with j = 1 gives two rows each of

h⁺ = (t − o + 1)/2, (U/2, 1/2)  and  h⁻ = (t − o − 1)/2, (U/2, −1/2).

*A1 (n even).* c = 1. The coordinate runs from −h⁺ to h⁻. Both ends have δ = −1/2, so d² = 1 − ρ² + O(η). By (2.1) n = t² + 2 + 2T, so A1 covers the even n with |n − t² − 1| ≤ t − o except near the ends.

*A2 (n odd).* c = 2. Fix x_1 = h⁻ and let x_2 run from −h⁺ to the other h⁻. Again d² = 1 + 2 − 2 − ρ² + O(η) = 1 − ρ² + O(η). Here n = t² + 3 + 2h⁻ + 2T, so this covers the odd n from t² + 1 to t² + 1 + 2(t − o) except near the ends. With x_1 = −h⁺ and x_2 running from the other −h⁺ to h⁻, it covers the odd n from t² + 1 − 2(t − o) to t² + 1 except near the ends.

*Supply.* A1 leaves h⁺, h⁻ and A2 leaves one of them, together with at least three copies of o. gcd(h^±, o) divides gcd(t − o ± 1, o) = 1. So Lemma 4 applies with H = h^± and r = o.

**B (n odd).** B⁰ = (q, q, q + 1, q + 1), û⁰ = (1/2)⁴, k = 2, c = 1. The coordinate runs from −(q + 1), row (−1/2, −1), to q, row (1/2, 0). With T at fraction λ, δ = −(1 − λ) and ρ = 1/2 + λ, so d² = 3 − 2(1 − λ) − (1/2 + λ)² = 3/4 + λ − λ² ≤ 1, up to O(η). Here n = t² + 2t + 3 + 2T, so B covers the odd n from t² + t + 1 to t² + 3t + 3 except near the ends. *Supply:* q and q + 1 remain, and the even one is H.

**C (n even, q odd).** B⁰ = (q, q, q, q + 1), k = 1, c = 1. Split q + 1 into four copies of h = (q + 1)/2 with rows (1/4, 1/2). The coordinate runs from −h to q: δ = −(1 − λ)/2, ρ = 1/4 + 3λ/4, and

d² = 2 − (1 − λ) − ρ² = 1 + λ − (1 + 3λ)²/16 ≤ 10/9,

with equality at λ = 5/9. n = t² + t + 2 + 2T covers the even n from t² + q + 1 to t² + 2t + 2, except near the ends. *Supply:* q, q, h, h, h remain. Take H = q and r the odd part of h, after splitting h if it is even.

**D (n even, q even).** B⁰ as in C. Split one q repeatedly into quarters down to o; the row of o is (o/t, 0) with o/t ≤ 1/4. One of q + 1 − o, q + 1 + o is divisible by 4, since they differ by 2o. Let s = ±1 be such that 4 divides q + 1 − so, and refine (q + 1, so) with j = 2. This turns q + 1 into y = q + 1 − g, g = (q + 1 − so)/4, with row (α, 3/4), α = 3/8 + s·o/(4t) ∈ [5/16, 7/16], and creates six copies of g. The coordinate runs from −y to q. With μ = 1 − λ and a = α + 1/2 ≤ 15/16, δ = −3μ/4 and ρ = 1 − aμ, so

d² = 2 − 3μ/2 − (1 − aμ)² = 1 + (2a − 3/2)μ − a²μ² ≤ 1 + (1 − 3/(4a))² ≤ 26/25.

(If 2a < 3/2 the maximum over μ ≥ 0 is 1.) n = t² + t + 2 + 2T covers the even n from t² + t + 2 − 2y to t² + 2t + 2 except near the ends. As y ≥ (3q + 3 − o)/4 and o ≤ q/2, the lower end is at most t² + 3q/4 + 1. *Supply:* a second q, at least three copies of o and six of g remain. H = q is even, and an odd divisor of o and g divides q + 1 and q, so it is 1.

*Mirror images.* With q − 1 in place of q + 1 and all signs reversed, C covers the even n from t² − 2t + 2 to t² − q + 1, and D covers those from t² − 2t + 2 to a number that is at least t² − 3q/4. The bounds for d² are the same. The rows are the negatives of those above, up to replacing û by −û, and the supply is checked in the same way.

## 6. The ends of the ranges

**6.1. Two coordinates with nearly opposite values.** Suppose x_1 and x_2 are signed coordinates with values v and −(v + 1), v ≥ t/8, and δ_1 + δ_2 = −1, and that a supply as in Lemma 4 remains. Fix J. Correct x_2 with κ_2 and x_1 with −κ_1, both with exponent J. The first needs b_2 = −(v + 1) + 2^Jκ_2, the second needs b_1 = v − 2^Jκ_1. Choose b_1 ≡ v (mod 2^J) with |b_1| ≤ 2^J. For any integer K, put κ_2 = K + κ_1. Then b_2 = 2^JK − 1 − b_1, which Lemma 3 can make if |K| ≤ 2^{−J}t/200 and t is large. So the sum of the two values can be made −1 + K for every such K, and δ_1 + δ_2 = −1 + O(2^{−J}).

(a) In A2 take x_1 = h⁻ and x_2 = −h⁺. Then n = t² + 1 + 2K and d² = 1 + 2 − 2 − ρ² + O(2^{−J}) ≤ 1 + O(2^{−J}). One h⁺, one h⁻ and the copies of o remain as supply.

(b) In B⁰ = (q, q, q + 1, q + 1) take c = 2, x_1 = q with row (1/2, 0) and x_2 = −(q + 1) with row (−1/2, −1). Then k = 2, n = (t² + 2t + 2) + 2 + 2(−1 + K) = (t + 1)² + 1 + 2K and d² = 2 + 2 − 2 − ρ² + O(2^{−J}) with ρ = 1 + O(2^{−J}), so d² ≤ 1 + O(2^{−J}). One q and one q + 1 remain as supply.

**6.2. q odd, going beyond h^±.** Here o = q, so in construction A the coordinates are h⁺, h⁺, h⁻, h⁻, q, q, q, with h⁻ = (q − 1)/2, and q has row (1/2, 0). In A1, or in A2 for the second coordinate, let the end h⁻ first be corrected to be ≡ q (mod 2^J), and then refined with one of the q's with exponent J. Its value becomes h⁻ + (q − h⁻)/2^J + o(t) ≥ (1 + 2^{−J})h⁻, and its row changes by O(2^{−J}). Now apply Lemma 5 with this coordinate in place of h⁻. If τ is small in terms of J, this reaches every T from h⁻(1 − 2τ) to h⁻(1 + 2τ), with d² = 1 − ρ² + O(2^{−J}) + O(η). Two copies of q and at least one of h⁺, h⁻ remain as supply: if that one is even use Lemma 4(i), otherwise use Lemma 4(ii) with r = q. The end −h⁺ is treated in the same way with −q. So for q odd, A1 covers the even n with |n − t² − 1| ≤ (1 + τ)q and A2 covers the odd n from t² + 1 to t² + 1 + (1 + τ)t, except near t² + 1, and symmetrically below t² + 1.

## 7. End of the proof

Fix ε > 0. Choose the J's of §6 so that the errors O(2^{−J}) are below ε/2, then τ small in terms of them, then η with O(η) < ε/2. Let n be large.

*n odd.* It is enough to cover t² + 1 ≤ n ≤ (t + 2)² + 1 for every even t.
- From t² + 1 to t² + t + 1 and a little beyond: 6.1(a) near t² + 1, then A2. For q even, 2(t − o) ≥ 3t/2, so t² + t + 1 is well inside the range. For q odd use 6.2 near t² + t + 1.
- From there to a little before t² + 3t + 3: B.
- t² + 3t + 3 = (t + 2)² + 1 − (t + 2). From a little before this to (t + 2)² + 1: the same as the first item, below (t + 2)² + 1, with t + 2 in place of t.

In each case d² ≤ 1 + ε.

*n even.* It is enough to cover t² + 1 ≤ n ≤ (t + 1)² + 1 and, by the mirror images, (t + 1)² + 1 ≤ n ≤ (t + 2)² + 1.
- A1 covers |n − t² − 1| ≤ t − o except near the ends.
- For q even D starts at or before t² + 3q/4 + 1, while t − o ≥ 3q/2, so the ranges overlap well. For q odd A1 ends and C starts at t² + q + 1, and 6.2 covers a neighbourhood of this point.
- C and D reach up to near (t + 1)² + 1, and 6.1(b) covers a neighbourhood of that point.

In each case d² ≤ 10/9 + ε.

By Lemma 2, L(n) ≤ d²/2 + o(1), so L(n) ≤ 1/2 + ε for odd n and L(n) ≤ 5/9 + ε for even n, when n is large. The final vector has an entry 1, so its gcd condition holds. With Wang's values at n = r² + 1 this proves Theorem 1. ∎

## 8. The computation for n ≤ 2000

`search.cpp` searches random chains of the refinements in Lemma 1, starting from (1), and rounds multiples of the resulting û to integer vectors w with |w|² = n. The certificates are in `certificates.txt`, one line for each n. `verify.py` recomputes each one with integers only. It checks |û| = 1, |w|² = n, that the gcd is a power of two, and that w·û ≥ √n − (2 − √2)/√n after squaring twice. By Lemmas 1 and 2 each certificate proves L(n) ≤ 2 − √2. For n = 2 there is equality.

`construct.py` carries out the constructions A to D of §5 step by step for a given large n, with exact arithmetic. It checks |û| = 1, |w|² = n and the gcd, and prints d². It skips an n that lies within one percent of an end of its range. `edges.py` does the same for the cases of §6. Both are checks on the proof and not part of it.
