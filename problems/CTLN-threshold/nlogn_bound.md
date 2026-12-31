# A lower bound of order n/log n for the CTLN threshold q\*(n)

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 31 December 2026. Part 2 is a computer algebra check. The theorem is also proved in Lean (`CTLN.qstar_nlogn` in `lean/Ctln/NMain.lean`), without that script. A second run of Claude re-derived the written proof and found no error; no mathematician has read it.**

**Theorem.** Let k ≥ 12, M = 2^(k+1) and 5M+16 ≤ n ≤ 10M+16. Then q\*(n) ≥ 3M/(64(k−1)) − 1. Hence q\*(n) ≥ n/(214·log₂ n) for all n ≥ 40976.

The known upper bound for all networks is o(n) (bigdog69-lab, Left to Solve PR 387934). So q\*(n) = n^(1−o(1)).

## Reduction (proved in Lean: `CTLN.reduction`, `lean/Ctln/Red2.lean`)

Let N be an n×n 0/1 matrix with zero diagonal, N ≠ 0, and t > 2. Suppose

- (P) (N + 1/t)x = 1 has a solution x > 0;
- (S) whenever Nu = zu + μ1, 1ᵀu = 0 and u ≠ 0, we have Re z > −1/t.

Then q\*(n) ≥ t − 1. Below, "a → b" means N_ab = 1. We use t = 3M/(64(k−1)).

## The network

Let H be the largest power of 2 with H ≤ (17/2)(k−1). Then H > (17/4)(k−1). Put ℓ = M/H, a power of 2. The neurons fall into the following classes.

- **v**: the elements of Z_M.
- **b_i** for i = 0, …, k−1: for each tree τ = 0, 1 and copy c = 0, 1, one neuron for each block {x : ⌊((x+τ) mod M)/2^(i+1)⌋ = j}. The block has 2^(i+1) elements, and b_i has 4·2^(k−i) neurons. The class b_0 also gets e extra neurons, 0 ≤ e ≤ 5M.
- **p**: 16 neurons. **r**: 8 neurons.

Arcs:

- Each block neuron → the members of its block. An extra b_0 neuron copies the row of an ordinary b_0 neuron. Nothing points to an extra neuron.
- x ∈ v → the four neurons of each b_i whose block is the sibling of the block of x (the other half of the block one level up; for i = k−1, the other half of Z_M).
- x ∈ v → every multiple of ℓ (a "hub"), except that a hub h points to h+1 instead of to itself. This gives H arcs.
- v → 2 fixed neurons of p. Every b_i → all of r.
- p → M/4 fixed ordinary neurons of b_0.
- r → all of v, 2 fixed ordinary neurons of each b_i, and M/4 more fixed ordinary neurons of b_0.

"Fixed" means the same targets for every neuron of the class. Every neuron of a class has the same number of arcs into each class:

| from \ to | v | b_i | p | r |
|---|---|---|---|---|
| v | H | 4 | 2 | 0 |
| b_i | 2^(i+1) | 0 | 0 | 8 |
| p | 0 | M/4 for i = 0, else 0 | 0 | 0 |
| r | M | 2 + M/4 for i = 0, else 2 | 0 | 0 |

The total is n = M + Σ_i 4·2^(k−i) + e + 24 = 5M + 16 + e.

## Splitting condition (S)

Let U be the space of vectors that are constant on classes. N maps U to itself and 1 ∈ U. Let u, z be as in (S). If u ∉ U, then z is an eigenvalue of N on Cⁿ/U, so there is w ≠ 0 with wᵀN = zwᵀ and with sum zero over each class.

## Part 1: u ∉ U

**Claim.** |Re z| ≤ 2√2·sinh( ln(1+√2)/(ℓ−½) ).

If z = 0 there is nothing to show. Let z ≠ 0. Look at the column of a neuron in p, in r, or of an extra b_0 neuron. Within each class all rows have the same entry there, so wᵀN is 0 at that neuron and w is 0 there. The same reasoning removes the arcs from p and r from all other columns. Write w also for its restriction to v, let S be the shift on Z_M, and combine the equations for the v columns and the block columns:

z²w_x = −z Σ_h w_h([x=h] − [x=h+1]) + Σ_{x'} K_{x'x} w_{x'}.

Here K_{x'x} counts the block neurons that contain x and are pointed to by x'. In each tree and each copy, exactly one level has the block of x' as the sibling of the block of x, unless x and x' lie in the same block of size 2. So K = 2(2J − 2I − S − S⁻¹), where J is the all-ones matrix. Since w has sum zero on v,

(1) [z² + 2(2 + S + S⁻¹)] w = −z Σ_h w_h (e_h − e_{h+1}).

If w = 0 on v, the block columns give w = 0 everywhere, so w ≠ 0 on v. The solution space of (1) is invariant under S^ℓ, so we may take w_{x+ℓ} = ηw_x with |η| = 1. If w_0 = 0, the right side is 0, so z² is an eigenvalue of −2(2+S+S⁻¹), which is ≤ 0, and Re z = 0.

Let w_0 ≠ 0. Choose s with s + 1/s = −(z²+4)/2 and |s| ≤ 1. If |s| = 1 then z² is real and ≤ 0, so Re z = 0. Let |s| < 1. With κ = 1/(2(s − 1/s)), the function G_x = κ Σ_m ηᵐ s^|x−mℓ| satisfies [z²+2(2+S+S⁻¹)]G = Σ_m ηᵐ e_{mℓ}. So w_x = −z w_0 (G_x − G_{x−1}). At x = 0:

(2) 1 = −zκ Σ_m ηᵐ ( s^|mℓ| − s^|mℓ+1| ).

Let ρ = |s|^(1/2). The terms with m ≥ 0 have total modulus at most |1−s|/(1−ρ^{2ℓ}). The terms with m < 0 have total modulus at most |1−s| ρ^{2ℓ−2}/(1−ρ^{2ℓ}). From z² = −2(1+s)²/s we get |z| = √2|1+s|/ρ, so |zκ(1−s)| = |z| ρ²/(2|1+s|) = ρ/√2. Thus (2) gives

√2(1 − ρ^{2ℓ}) ≤ ρ + ρ^{2ℓ−1}.

Put Q = ρ^{2ℓ−1}. Since ρ < 1, √2(1−Q) ≤ 1+Q, so Q ≥ (√2−1)². That is ln(1/ρ) ≤ ln(1+√2)/(ℓ−½).

Finally z = ±i√2(√s + 1/√s). With √s = ρe^{iβ}, |Re z| = √2(1/ρ − ρ)|sin β| ≤ 2√2 sinh(ln(1/ρ)). ∎

**The bound is below 1/t = 64(k−1)/(3M).** We have ℓ ≥ 2M/(17(k−1)), and M/(k−1) ≥ 8192/11 for k ≥ 12, so ℓ > 87. Then 2√2 sinh(ln(1+√2)/(ℓ−½)) < 21.32·(k−1)/M, since 2√2·ln(1+√2)·17/2 < 21.19 and the corrections from ℓ−½ and from sinh are factors below 1.0058 and 1.0001. And 64/3 > 21.33.

## Part 2: u ∈ U, and condition (P)

**Fewer variables.** Let u ∈ U have class values y_v, y_i, y_p, y_r and let z ≠ 0 (z = 0 is harmless in (S)). The rows of b_i give z·y_i = 2^(i+1) y_v + 8y_r − μ. So y_i = α + γ2^i with zα = 8y_r − μ and zγ = 2y_v. In the coordinates y' = (y_v, α, γ, y_p, y_r) the conditions become R'y' = zy' + μ1' and s'ᵀy' = 0 with 1' = (1, 1, 0, 1, 1),

```
R' =  H   4k        4(2^k-1)         2  0        s' = M
      0   0         0                0  8             4M - 8 + e
      2   0         0                0  0             2kM + e
      0   M/4       M/4              0  0             16
      M   2k + M/4  2(2^k-1) + M/4   0  0             8
```

and y' ≠ 0. So f(z) := −det[[z−R', 1'],[s'ᵀ, 0]] = 0, a polynomial of degree 4.

In the same way, a solution of (R' + 1/t)x' = 1' gives a solution of (N + 1/t)x = 1 that is constant on classes, with value α + γ2^i on b_i. These values lie between those for i = 0 and i = k−1.

**The check.** `nlogn_bound.py` shows, for all real k ≥ 12, M ≥ 4k³, (17/4)(k−1) ≤ H ≤ (17/2)(k−1) and 0 ≤ e ≤ 5M:

- every root of f has positive real part. The coefficients of f(−z) and its third Hurwitz determinant are positive;
- the solution x' for 1/t = 64(k−1)/(3M) exists, and the values on v, b_0, b_(k−1), p and r are positive.

It substitutes k = 12 + K, M = 4k³ + m, H = (k−1)(17/4 + (17/2)Y)/(1+Y), e = 5MW/(1+W), clears denominators, and finds that every coefficient in K, m, Y, W is positive. The endpoints Y = ∞ and W = ∞ are covered because the top coefficients are present. The arithmetic is exact.

For our network M = 2^(k+1) ≥ 4k³ for k ≥ 12, because 8192 ≥ 6912 and 2^(k+1)/k³ increases. ∎

## From the theorem to n/(214 log₂ n)

Every n ≥ 40976 lies in [5M+16, 10M+16] for some k ≥ 12. There M ≥ (n−16)/10, and k−1 = log₂(M/4). Since M/log₂(M/4) increases, q\*(n) ≥ 3(n−16)/(640·log₂((n−16)/40)) − 1, which is more than n/(214·log₂ n).

## Where the choice of t comes from

For large k the fixed point has activity about 1/8 on r, about 1/2 on p and about 4/M on b_0. Subtracting the rows of p and r gives a condition that fixes t·k/M up to a relative error of about 1/k. So t cannot be chosen freely in this family. Stability needs t < M/(2.5H), and Part 2 needs H above about 4k. The window for H is wider than a factor 2, so it contains a power of 2.

## Direct check of two full networks

The matrices for k = 9 (n = 5136, H = 64) and k = 10 (n = 10256, H = 64) were built from the description above and checked in floating point. These k are below the range of the theorem, but the same formulas work.

| n | t | smallest entry of x | lowest Re z | bound of Part 1 | −1/t |
|---|---|---|---|---|---|
| 5136 | 6 | 1.0·10⁻⁶ | −0.1476 | −0.1609 | −0.1667 |
| 10256 | 10.667 | 1.3·10⁻⁷ | −0.0757 | −0.0792 | −0.0938 |

So stable fixed points with all neurons active exist there at q just below 5 and 9.67.

## The Lean version

It proves the same bound for the same network, with two changes. The number of hubs is the largest power of 2 up to 8(k−1), which leaves more room in Part 1. And it works with the vectors u of (S) directly, so it does not split into u ∈ U and u ∉ U: the ring equation shows that u is constant on v, and then on every class.

## Limits

- The bound is better than 0.248√n − 1.9 for all n ≥ 327696.
- There is still a gap: n/log n from below, o(n) from above.
