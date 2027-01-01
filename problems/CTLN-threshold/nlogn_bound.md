# A lower bound of order n/log n for the CTLN threshold q\*(n)

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 31 December 2026. The theorem is also proved in Lean (`CTLN.NGraph.step` and `CTLN.qstar_nlogn` in `lean/Ctln/NMain.lean`), and so are the main steps of the proof (`lean/Ctln/NPaper.lean`). A second run of Claude re-derived an earlier version, which differs in the number of hubs and in how the claim of Part 1 is stated, and found no error. No mathematician has read it. Correction, 1 January 2027: an earlier version wrote 2^k for M/2 in R' and stated the positivity in the check of Part 2 too broadly; the theorem and the Lean proof are unchanged.**

**Definition of q\*(n).** Let N be an n×n 0/1 matrix with zero diagonal and N ≠ 0 (N_ab = 1 marks a non-edge of the graph, so N ≠ 0 means that the graph is not a clique). For 0 < ε < 1 and δ > 0 with ε < δ/(1+δ), put A = εI + (1−ε)J + (δ+ε)N, where J is the all-ones matrix, and q = δ(1−ε)/ε. Consider the triples (N, ε, δ) with q > 1 for which

- Ax = 1 has a solution x > 0, and every eigenvalue of A has positive real part (a stable fixed point with all n neurons active);
- the network is nondegenerate: every principal submatrix of A has nonzero determinant, also after any one of its columns is replaced by 1.

Then q\*(n) is the supremum of these q, and q\*(n) = 1 if there are none.

**Theorem.** Let k ≥ 12 be an integer, M = 2^(k+1) and 5M+16 ≤ n ≤ 10M+16. Then q\*(n) ≥ 3M/(64(k−1)) − 1. Hence q\*(n) ≥ n/(214·log₂ n) for all n ≥ 40976.

The known upper bound for all networks is o(n) (bigdog69-lab, Left to Solve PR 387934). So q\*(n) = n^(1−o(1)).

## Reduction (in Lean: `CTLN.reduction_qstar`)

Let N be an n×n 0/1 matrix with zero diagonal, N ≠ 0, and t > 2. Suppose

- (P) (N + 1/t)x = 1 has a solution x > 0;
- (S) whenever Nu = zu + μ1, 1ᵀu = 0 and u ≠ 0, we have Re z > −1/t.

Then q\*(n) ≥ t − 1. Below, "a → b" means N_ab = 1. We use t = 3M/(64(k−1)).

## The network

Let H be the largest power of 2 with H ≤ 8(k−1). Then H > 4(k−1). Put ℓ = M/H, a power of 2. The neurons fall into the following classes.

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

**Claim (in Lean: `CTLN.NGraph.part1_claim`).** Let Nu = zu + μ1 with Re z < 0, and suppose that u is not constant on every class. Then (1 + |Re z|/(2√2))^(2ℓ−1) < 6.

Take w as above; its existence does not use 1ᵀu = 0. Since Re z < 0, z ≠ 0. Look at the column of a neuron in p, in r, or of an extra b_0 neuron. Within each class all rows have the same entry there, so wᵀN is 0 at that neuron and w is 0 there. The same reasoning removes the arcs from p and r from all other columns. Write w also for its restriction to v, let S be the shift on Z_M, and combine the equations for the v columns and the block columns:

z²w_x = −z Σ_h w_h([x=h] − [x=h+1]) + Σ_{x'} K_{x'x} w_{x'}.

Here K_{x'x} counts the block neurons that contain x and are pointed to by x'. In each tree and each copy, exactly one level has the block of x' as the sibling of the block of x, unless x and x' lie in the same block of size 2. So K = 2(2J − 2I − S − S⁻¹), where J is the all-ones matrix. Since w has sum zero on v,

(1) [z² + 2(2 + S + S⁻¹)] w = −z Σ_h w_h (e_h − e_{h+1}).

If w = 0 on v, the block columns give w = 0 everywhere, so w ≠ 0 on v. The solution space of (1) is invariant under S^ℓ, so we may take w_{x+ℓ} = ηw_x with |η| = 1. If w_0 = 0, the right side is 0, so z² is an eigenvalue of −2(2+S+S⁻¹), which is ≤ 0, and Re z = 0, a contradiction.

Let w_0 ≠ 0. Choose s with s + 1/s = −(z²+4)/2 and |s| ≤ 1. If |s| = 1 then z² is real and ≤ 0, so Re z = 0 again. Hence |s| < 1. With κ = 1/(2(s − 1/s)), the function G_x = κ Σ_m ηᵐ s^|x−mℓ| satisfies [z²+2(2+S+S⁻¹)]G = Σ_m ηᵐ e_{mℓ}. So w_x = −z w_0 (G_x − G_{x−1}). At x = 0:

(2) 1 = −zκ Σ_m ηᵐ ( s^|mℓ| − s^|mℓ+1| ).

Let ρ = |s|^(1/2). The terms with m ≥ 0 have total modulus at most |1−s|/(1−ρ^{2ℓ}). The terms with m < 0 have total modulus at most |1−s| ρ^{2ℓ−2}/(1−ρ^{2ℓ}). From z² = −2(1+s)²/s we get |z| = √2|1+s|/ρ, so |zκ(1−s)| = |z| ρ²/(2|1+s|) = ρ/√2. Thus (2) gives

√2(1 − ρ^{2ℓ}) ≤ ρ + ρ^{2ℓ−1}.

Put Q = ρ^{2ℓ−1}. Since ρ < 1, √2(1−Q) ≤ 1+Q, so Q ≥ (√2−1)², that is (1/ρ)^(2ℓ−1) ≤ (1+√2)² < 6.

Finally z = ±i√2(√s + 1/√s). With √s = ρe^{iβ}, |Re z| = √2(1/ρ − ρ)|sin β| ≤ 2√2(1/ρ − 1), because 2 ≤ ρ + 1/ρ. So 1 + |Re z|/(2√2) ≤ 1/ρ, and the claim follows. ∎

**The bound is below 1/t (in Lean: `CTLN.NGraph.part1_below`).** For k ≥ 12 and 1/t = 64(k−1)/(3M), (1 + (1/t)/(2√2))^(2ℓ−1) ≥ 6. With the claim, this gives |Re z| < 1/t.

Proof. Put a = (1/t)/(2√2). We have ℓ = M/H ≥ M/(8(k−1)), so ℓa ≥ 8/(6√2) > 0.942. Also M/(k−1) ≥ 8192/11 for k ≥ 12, so a < 0.0102. Since ln(1+a) ≥ a/(1+a), the logarithm of the left side is at least (2ℓa − a)/(1+a) > 1.85, and ln 6 < 1.80. ∎

## Part 2: u ∈ U, and condition (P)

**Fewer variables.** Let u ∈ U have class values y_v, y_i, y_p, y_r and let z ≠ 0 (z = 0 is harmless in (S)). The rows of b_i give z·y_i = 2^(i+1) y_v + 8y_r − μ. So y_i = α + γ2^i with zα = 8y_r − μ and zγ = 2y_v. In the coordinates y' = (y_v, α, γ, y_p, y_r) the conditions become R'y' = zy' + μ1' and s'ᵀy' = 0 with 1' = (1, 1, 0, 1, 1) (here 2^k = M/2, because M = 2^(k+1)),

```
R' =  H   4k        4(M/2-1)         2  0        s' = M
      0   0         0                0  8             4M - 8 + e
      2   0         0                0  0             2kM + e
      0   M/4       M/4              0  0             16
      M   2k + M/4  2(M/2-1) + M/4   0  0             8
```

and y' ≠ 0. So f(z) := −det[[z−R', 1'],[s'ᵀ, 0]] = 0, a polynomial of degree 4.

In the same way, a solution of (R' + 1/t)x' = 1' gives a solution of (N + 1/t)x = 1 that is constant on classes, with value α + γ2^i on b_i. These values lie between those for i = 0 and i = k−1.

**The check (in Lean: `CTLN.part2_stable` and `CTLN.part2_positive`).** Let k ≥ 12, M ≥ 4k³, M ≥ 8192, 4(k−1) ≤ H ≤ 8(k−1) and 0 ≤ e ≤ 5M be real numbers.

- If Re z < 0, then R'y' = zy' + μ1' and s'ᵀy' = 0 hold only for y' = 0.
- For 1/t = 64(k−1)/(3M), the system (R' + 1/t)x' = 1' has a solution for which the values on v, on p and on r are positive, and α + γy > 0 for every real y ≤ M/4. For our network the value on b_i is α + γ2^i, and 2^i ≤ 2^(k−1) = M/4, so it is positive.

`nlogn_bound.py` checks the same two facts with computer algebra, in exact arithmetic and independently of Lean. The first one is the Hurwitz criterion for the degree 4 polynomial f(−z). The method is described at the top of the script.

For our network M = 2^(k+1) ≥ 8192, and 2^(k+1) ≥ 4k³ for k ≥ 12, because 8192 ≥ 6912 and 2^(k+1)/k³ increases. So (S) and (P) hold, and the reduction gives the first part of the Theorem. ∎

## From the theorem to n/(214 log₂ n)

Every n ≥ 40976 lies in [5M+16, 10M+16] for some k ≥ 12. There M ≥ (n−16)/10, and k−1 = log₂(M/4). Since M/log₂(M/4) increases, q\*(n) ≥ 3(n−16)/(640·log₂((n−16)/40)) − 1, which is more than n/(214·log₂ n).

## The Lean version

It proves the same bound for the same network. It works with the vectors u of (S) directly instead of the left vectors w: an equation on the ring shows that u is constant on v, and then on every class.

## Comparison with the √n bound

The first part of the Theorem is better than the bound 0.248√n − 1.9 (`CTLN.qstar_lower` in `lean/Ctln/TriMain.lean`) for all n ≥ 327696.

Proof. Such an n lies in [5M+16, 10M+16] for some k ≥ 15. There 3M/(64(k−1)) − 1 is at least 218 for k = 15, while 0.248√(10M+16) − 1.9 is at most 199. When k grows by 1, the quotient of M/(k−1) by √M grows by the factor √2·(k−1)/k > 1.3, so the inequality stays true. ∎

There is still a gap: n/log n from below, o(n) from above.
