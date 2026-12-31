# A lower bound of order n^(2/3) for the CTLN threshold q\*(n)

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 31 December 2026. Part 2 is a computer algebra check. Not formalised in Lean, and no mathematician has read it. A second run of Claude re-derived it and found no error.**

**Theorem.** Let B ≥ 50 be even and 6B³+4B²+6B+2 ≤ n < 6(B+2)³+4(B+2)²+6(B+2)+2. Then q\*(n) ≥ B²/10 − 1. Hence q\*(n) ≥ 0.027·n^(2/3) for all n ≥ 760302, and liminf q\*(n)/n^(2/3) ≥ 1/(10·6^(2/3)) ≈ 0.0302.

## Reduction (proved in Lean: `CTLN.reduction`, `lean/Ctln/Red2.lean`)

Let N be an n×n 0/1 matrix with zero diagonal, N ≠ 0, and t > 2. Suppose

- (P) (N + 1/t)x = 1 has a solution x > 0;
- (S) whenever Nu = zu + μ1, 1ᵀu = 0 and u ≠ 0, we have Re z > −1/t.

Then q\*(n) ≥ t − 1. Below, "a → b" means N_ab = 1. We use t = B²/10.

## The network

Put M = 2B³ and ℓ = B²/4, an integer. Then M/ℓ = 8B. The neurons fall into six classes.

- **v**: the elements of Z_M.
- **b0, b1, b2**: for level i = 0, 1, 2, tree τ = 0, 1 and copy c = 0, 1, one neuron for each block {x : ⌊((x+τ) mod M)/(2Bⁱ)⌋ = j}, which has size 2Bⁱ. The class b_i has 2M/Bⁱ neurons. The class b0 also gets e extra neurons, 0 ≤ e < n(B+2) − n(B), where n(B) = 6B³+4B²+6B+2.
- **p**: 2B neurons. **r**: 2 neurons.

Arcs:

- Each block neuron → the members of its block. An extra b0 neuron copies the row of an ordinary b0 neuron. Nothing points to an extra neuron.
- x ∈ v → each block neuron whose block is a sibling of the block of x. At level i, the siblings are the other B − 1 blocks of size 2Bⁱ inside the same block of size 2Bⁱ⁺¹ (for i = 2 that is all of Z_M). This gives 4(B−1) arcs to each b_i.
- x ∈ v → every multiple of ℓ (a "hub"), except that a hub h points to h+1 instead of to itself. This gives 8B arcs.
- v → B fixed neurons of p. b0 → 2 fixed neurons of p and both of r. b1 → both of r.
- p → B³ fixed ordinary neurons of b0.
- r → B² fixed neurons of v, 2B fixed neurons of b2, B fixed neurons of p.

Here "fixed" means the same targets for every neuron of the class. Every neuron of a class has the same number of arcs into each class. With the order v, b0, b1, b2, p, r these numbers and the class sizes are

```
R =  8B    4(B-1) 4(B-1) 4(B-1) B  0        s = 2B³
     2     0      0      0      2  2            4B³ + e
     2B    0      0      0      0  2            4B²
     2B²   0      0      0      0  0            4B
     0     B³     0      0      0  0            2B
     B²    0      0      2B     B  0            2
```

The total is n = 6B³+4B²+6B+2+e.

## Splitting condition (S)

Let U be the space of vectors that are constant on classes. N maps U to itself and 1 ∈ U. Let u, z be as in (S).

- If u ∈ U, then with class values y we have Ry = zy + μ1 and sᵀy = 0, y ≠ 0. So f(z) := −det[[z−R, 1],[sᵀ, 0]] = 0.
- If u ∉ U, then z is an eigenvalue of N on Cⁿ/U. So there is w ≠ 0 with wᵀN = zwᵀ and with sum zero over each class.

## Part 1: u ∉ U

**Claim.** |Re z| ≤ 2√2·sinh( ln(1+√2)/(ℓ−½) ).

If z = 0 there is nothing to show. Let z ≠ 0. Look at the column of a neuron in p, in r, or of an extra b0 neuron. Within each class all rows have the same entry there, so wᵀN is 0 at that neuron and w is 0 there. The same reasoning removes the arcs p → b0, r → v and r → b2 from all other columns. Write w also for its restriction to v, let S be the shift on Z_M, and combine the equations for the v columns and the block columns:

z²w_x = −z Σ_h w_h([x=h] − [x=h+1]) + Σ_{x'} K_{x'x} w_{x'}.

Here K_{x'x} counts the block neurons that contain x and are pointed to by x'. In each tree and each copy, exactly one level has the block of x' as a sibling of the block of x, unless x and x' lie in the same block of size 2. So K = 2(2J − 2I − S − S⁻¹), where J is the all-ones matrix. Since w has sum zero on v,

(1) [z² + 2(2 + S + S⁻¹)] w = −z Σ_h w_h (e_h − e_{h+1}).

If w = 0 on v, the block columns give w = 0 everywhere, so w ≠ 0 on v. The solution space of (1) is invariant under S^ℓ, so we may take w_{x+ℓ} = ηw_x with |η| = 1. If w_0 = 0, the right side is 0, so z² is an eigenvalue of −2(2+S+S⁻¹), which is ≤ 0, and Re z = 0.

Let w_0 ≠ 0. Choose s with s + 1/s = −(z²+4)/2 and |s| ≤ 1. If |s| = 1 then z² is real and ≤ 0, so Re z = 0. Let |s| < 1. The operator on the left of (1) is inverted by a Green's function: with κ = 1/(2(s − 1/s)), G_x = κ Σ_k ηᵏ s^|x−kℓ| satisfies [z²+2(2+S+S⁻¹)]G = Σ_k ηᵏ e_{kℓ}. So w_x = −z w_0 (G_x − G_{x−1}). At x = 0:

(2) 1 = −zκ Σ_k ηᵏ ( s^|kℓ| − s^|kℓ+1| ).

Let r = |s|^(1/2). The terms with k ≥ 0 have total modulus at most |1−s|/(1−r^{2ℓ}). The terms with k < 0 have total modulus at most |1−s| r^{2ℓ−2}/(1−r^{2ℓ}). From z² = −2(1+s)²/s we get |z| = √2|1+s|/r, so |zκ(1−s)| = |z| r²/(2|1+s|) = r/√2. Thus (2) gives

√2(1 − r^{2ℓ}) ≤ r + r^{2ℓ−1}.

Put Q = r^{2ℓ−1}. Since r < 1, √2(1−Q) ≤ 1+Q, so Q ≥ (√2−1)². That is ln(1/r) ≤ ln(1+√2)/(ℓ−½).

Finally z = ±i√2(√s + 1/√s). With √s = r·e^{iβ}, |Re z| = √2(1/r − r)|sin β| ≤ 2√2 sinh(ln(1/r)). ∎

With ℓ = B²/4 and B ≥ 50 the bound is below 10/B² = 1/t. In fact B²·2√2 sinh(ln(1+√2)/(B²/4−½)) decreases in B, and at B = 50 it is about 9.98.

## Part 2: u ∈ U, and condition (P)

`two_thirds_bound.py` shows, for all real B ≥ 50 and 0 ≤ e ≤ n(B+2) − n(B) − 1:

- every root of f, a polynomial of degree 5, has positive real part. The coefficients of f(−z) and its second and fourth Hurwitz determinants are positive (Liénard–Chipart criterion);
- (R + 10/B²)y = 1 has a solution with positive entries. Taking the entries of y as class values gives (P).

The check substitutes B = 50 + y and e = E·w/(1+w) and clears denominators. It finds that every coefficient of the resulting polynomials is positive. This covers 0 ≤ e < E. The endpoint e = E is the limit w → ∞, that is the coefficient of the highest power of w, which is checked to be present and so is positive too. The arithmetic is exact.

As B → ∞ the fixed point on (v, b0, b1, b2, p, r) is asymptotic to (1/(2B²), 1/B³, 1/(8B), 1/(4B²), 1/(2B), 1/2).

## Numerical comparison

For B = 4, 6 and 8 the full matrix was built and its row sums agree with R. For B = 8 (n = 3378, too small for Part 2) the eigenvalues of the full matrix in floating point are the five roots of f together with others whose real part is at least −0.1476. The bound of Part 1 is −0.1609.

## Limits

- For n ≥ 760302 this is better than the bound 0.248√n − 1.9 of `constant_row_sums.pdf`. For smaller n it proves nothing.
- It says nothing about whether the true order is larger. The known upper bound for all networks is o(n).
