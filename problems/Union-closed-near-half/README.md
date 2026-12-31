# Union-closed families with maximum frequency close to 1/2

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Status.** Partial result towards the structure question below. Written proof, not formalized. It was developed and checked with AI assistance; no mathematician has checked it. It relies on a preprint of others ([SP] below). We re-checked its computer certificates and the lemmas we use, but we did not run its Lean proof.

## The question

A family F of subsets of [n] is *union-closed* if A, B ∈ F implies A ∪ B ∈ F. Frankl's conjecture says that some element lies in at least half of the members (if F has a nonempty member). The known families in which every element has frequency at most 1/2 are the *block families*: all unions of a set of disjoint blocks, with any remaining elements unused.

If the maximum frequency is only slightly above 1/2, must F be close to a block family?

The *density* of F is |F|/2^n. The *distance* of two families is |F △ G|/2^n.

A bound independent of n is impossible: for odd n the family of all sets with more than n/2 elements has density 1/2 and maximum frequency 1/2 + O(1/√n), and is far from every block family. The right scale is log n / n.

## Result

**Theorem 1.** There is an absolute constant ε > 0, and for every η > 0 a constant c(η) > 0, such that the following holds. Let n ≥ 2 and let F ⊆ 2^[n] be union-closed with density at least 1/3 − ε and distance at least η from every block family. Then some element has frequency at least 1/2 + c(η)·(log n)/n.

**Theorem 2.** The same conclusion holds, with some c(η) > 0, for all union-closed F of density at least 1/16 and distance at least η from every block family.

Theorem 2 contains Theorem 1. We keep both because the proof of Theorem 1 is much shorter and does not use the computer-verified certificates in [SP], apart from quoting the classification in Section 1 (4). The constants ε and c(η) come from a compactness argument and are not explicit. The order (log n)/n cannot be improved, also at densities just below 1/2 (Section 6).

**What is new and what is not.**

- For density above 1/2 this is not new. [Asaka] proves a stronger statement there, with explicit constants for each fixed density margin, and also gives a counterexample of the kind mentioned above.
- We found no earlier version for densities at or below 1/2, where block families other than the full power set are close enough to matter. Our search on 31 December 2026 used arXiv, OpenAlex (whose results included Zenodo and Hexagon records), web and GitHub search, and the contents list of openai/math. We also read two related Zenodo papers in full. Aguilera (doi 10.5281/zenodo.25533532) proves that Frankl's conjecture, if true for all families, implies that equality at 1/2 holds only for block families; this is conditional and has no stability statement. Gebendorfer (Zenodo record 21118055) conjectures that a family in which every element has frequency exactly 1/2 is a block family, and verifies it for at most 5 elements; it also has no stability statement.
- The classification of the equality case at density at least 1/16, and the redistribution inequality used in Sections 3 and 7, are due to [SP]. Section 8 follows the layer argument of [SP] step by step.

## 1. Notation and tools

μ is the uniform measure on a finite cube or on {0,1}^ℕ. Sets are identified with their indicator vectors. For a (measurable) family F and a coordinate i let

- u_i = μ{x ∈ F : i ∈ x, x−i ∉ F}, v_i = μ{x ∉ F : i ∈ x, x−i ∈ F}, d_i = u_i − v_i;
- Inf_i = 2(u_i + v_i), the measure of the x whose membership in F changes when coordinate i is flipped.

Then d_i = ∫ 1_F(x)(2x_i − 1) dμ, and the frequency of i in F is 1/2 + d_i/(2μ(F)). For a family on finitely many coordinates the *score* is S(F) = Σ_i d_i.

**(1)** If F is union-closed, then Σ_i v_i ≤ 1 − μ(F). Indeed if x ∉ F, there is at most one i ∈ x with x−i ∈ F, since two such sets have union x. (Compare [Karpas].)

**(2)** *Friedgut's junta theorem* [Friedgut]. A subset of a finite cube with total influence I is, for every η > 0, at distance at most η from a set depending on at most exp(C·I/η) coordinates. The same holds on {0,1}^ℕ when I < ∞: take conditional expectations on the first m coordinates, round, and let m → ∞.

**(3)** *Links and redistribution* [SP, Lemmas "links" and "Redistribution"]. Let B and H be families on a finite set L, with B union-closed and X ∪ Y ∈ B for all X ∈ B, Y ∈ H. For k ∈ L the link Γ_k(H) is the family of X ⊆ L−k such that k ∈ Y ⊆ X+k for some Y ∈ H. If every link has measure at least v in 2^(L−k), then S(B) ≥ −(1−λ)/2, where λ = min(1, 2v/(1−v)). In particular S(B) ≥ 0 if v ≥ 1/3.

**(4)** *Equality case* [SP]. A union-closed family of density at least 1/16 in which every element has frequency at most 1/2 is a block family.

## 2. Limit objects

A *limit object* is a measurable F ⊆ {0,1}^ℕ such that

- (a) for all disjoint finite S, T, the set of x ⊇ S ∪ T with x∖S ∈ F, x∖T ∈ F, x ∉ F is null;
- (b) d_i(F) ≤ 0 for all i.

By (a) with one-element sets, (1) holds for F, so by (b) its total influence is at most 4(1 − μ(F)). A block family with finitely many unused elements and finitely many blocks of size at least 2 gives a limit object, with the remaining coordinates free.

**Lemma 1.** Let F_k ⊆ 2^[n_k] be union-closed, n_k → ∞, and max_i d_i(F_k) ≤ δ_k with δ_k = o(log n_k / n_k). After passing to a subsequence and permuting coordinates, the F_k, viewed as subsets of {0,1}^ℕ, converge in L¹ to a limit object. The same is true for a sequence of limit objects.

*Proof.* By (1), the total influence of F_k is 2Σd_i + 4Σv_i ≤ o(log n_k) + 4. Let 0 < η < 1. By (2) there is a set J of n_k^{o(1)} coordinates and a J-measurable set at distance at most η from F_k. Let f = E[F_k | J]. Then E min(f, 1−f) ≤ η and E|F_k − f| ≤ 2η. Also Σ_{i∈J} Inf_i(F_k) ≤ 2|J|·max(δ_k, 0) + 4 ≤ 5 for large k.

For t ∈ [1/4, 3/4] let G_t = {f ≥ t}. For i ∈ J, the integral of Inf_i(G_t) over t is at most the mean of |f(x) − f(x^i)|, where x^i is x with coordinate i flipped, and this is at most Inf_i(F_k). Averaging over t, some G_t has total influence at most 10. Moreover |f − 1_{G_t}| ≤ 3 min(f, 1−f), so F_k is at distance at most 5η from G_t. Apply (2) to G_t: F_k is at distance at most 6η from a set depending on at most M(η) coordinates, where M(η) does not depend on k.

Do this for η = 1/2, 1/3, 1/4, … and permute coordinates so that the corresponding coordinate sets come first, one after the other. Then for each r there is L_r, independent of k, such that for all large k the family F_k is within 12/r in L¹ of its conditional expectation on the first L_r coordinates. A diagonal argument gives a subsequence converging in L¹. The limit is again an indicator function. The quantities d_i and the measures in (a) are continuous in L¹, so (a) and (b) pass to the limit.

For a sequence of limit objects the total influences are bounded by 4, and one application of (2) replaces the first two paragraphs. ∎

## 3. Sections

Let F be a limit object with p = μ(F). For finite J and b ⊆ J let F_{J,b} be the section of F at x ∩ J = b, a subset of the cube on the coordinates outside J. Put S(F_{J,b}) = Σ_{i∉J} d_i(F_{J,b}). This converges absolutely, since the total influence of F_{J,b} is at most 2^|J| times that of F. Let

h(J) = μ(F_{J,∅}), s = sup_J h(J) ≥ h(∅) = p.

Assume s > 1/3, or s = p = 1/3. Call J *good* if 2h(J) − s > 1/3, or if s = h(J) = 1/3. Good sets exist: take h(J) close to s in the first case and J = ∅ in the second.

**Lemma 2.** If J is good, then S(F_{J,b}) = 0 for every b ⊆ J.

*Proof.* Let H = F_{J,∅}. For k ∉ J the density of H on {x_k = 0} is h(J∪{k}) ≤ s, so its density on {x_k = 1} is at least 2h(J) − s ≥ 1/3.

Fix the coordinates z beyond the first m, where m ≥ max J, and write H^z and F_{J,b}^z for the resulting families on [m]∖J. By (a), for almost every z these families are union-closed and X ∪ Y ∈ F_{J,b}^z whenever X ∈ F_{J,b}^z, Y ∈ H^z. The link Γ_k(H^z) contains the part of H^z on {x_k = 1}. We claim that for every τ > 0, with probability tending to 1 as m → ∞, all links of H^z have measure at least 1/3 − 2τ.

Choose M with Σ_{k>M} Inf_k(H) small. By Markov's inequality, outside a set of z of small probability, Inf_k(H^z) ≤ τ for all k with M < k ≤ m. For these k the density of H^z on {x_k = 1} is at least μ(H^z) − τ. By reverse martingale convergence and the 0–1 law, μ(H^z) → h(J) ≥ 1/3 almost surely. For each of the finitely many k ≤ M the density of H^z on {x_k = 1} converges almost surely to that of H, which is at least 1/3. This proves the claim.

For such z, (3) bounds S(F_{J,b}^z) below by a quantity that tends to 0 as τ → 0. For the other z we have S(F_{J,b}^z) ≥ −Σv_i ≥ −1 by (1). The mean of S(F_{J,b}^z) over z is Σ_{i≤m, i∉J} d_i(F_{J,b}). Let m → ∞ and then τ → 0 to get S(F_{J,b}) ≥ 0. Finally, the mean of S(F_{J,b}) over b ⊆ J is Σ_{i∉J} d_i(F) ≤ 0, so all these numbers vanish. ∎

**Lemma 3.** If J is good and k ∉ J, then d_k(F_{J,∅}) = 0, and J∪{k} is good with h(J∪{k}) = h(J).

*Proof.* Let H = F_{J,∅}. We have h(J∪{k}) = h(J) − d_k(H). Suppose d_k(H) ≤ 0. Then h(J∪{k}) ≥ h(J), so J∪{k} is good (in the case s = 1/3 we have h(J∪{k}) ≤ s = h(J), hence equality). By Lemma 2 for J∪{k}, both halves of H in direction k have score 0. By Lemma 2 for J, S(H) = 0. Since S(H) is d_k(H) plus the mean of the scores of the two halves, d_k(H) = 0.

So d_k(H) ≥ 0 for every k ∉ J. Their sum is S(H) = 0, so all of them vanish. ∎

**Proposition 4.** If F is a limit object with s > 1/3 or s = p = 1/3, then F_{J,∅} is the full cube, up to a null set, for some finite J. If moreover p ≥ 1/16, then F is a block family up to a null set.

*Proof.* Let J be good. By Lemma 3, every finite K ⊇ J is good, h(K) = h(J), and d_k(F_{K,∅}) = 0 for k ∉ K. We claim that d_k(F_{K,b}) = 0 for K = J ∪ L with L disjoint from J, b ⊆ L and k ∉ K. Use induction on |b|; the case b = ∅ is done. If i ∈ b, let K′ = K−i and b′ = b−i. Then

d_k(F_{K′,b′}) = ½ ( d_k(F_{K,b′}) + d_k(F_{K,b}) ),

and the left side and the first term on the right vanish by induction. So the claim holds. Hence H = F_{J,∅} has the same density h(J) on every cell given by finitely many coordinates. By martingale convergence its indicator function is almost surely equal to h(J). Since h(J) > 0, H is the full cube.

Now by (a) every F_{J,b} is an up-set up to null sets, so d_i(F_{J,b}) ≥ 0 for i ∉ J. The mean over b is d_i(F) ≤ 0, so all these numbers vanish. An up-set with d_i = 0 does not depend on i. By the 0–1 law each F_{J,b} is null or full. So F depends only on J, and by (a) it is a union-closed family on J. All its frequencies are at most 1/2 and its density is p ≥ 1/16. By (4) it is a block family. ∎

In particular every limit object of density at least 1/3 is a block family.

## 4. Slightly below 1/3

**Lemma 5.** There is ε with 0 < ε ≤ 1/24 such that no limit object has density in the open interval (1/3 − 2ε, 1/3).

*Proof.* Otherwise there is a sequence of limit objects with densities tending to 1/3 from below. By Lemma 1 a subsequence converges to a limit object of density 1/3. By Proposition 4 it is a block family. But the density of a block family is 1 or a negative integer power of 2, a contradiction. ∎

## 5. Proof of Theorem 1

Take ε from Lemma 5 and suppose Theorem 1 fails for some η. Then there are union-closed F_k ⊆ 2^[n_k] of density at least 1/3 − ε, at distance at least η from every block family, in which every element has frequency below 1/2 + (1/k)(log n_k)/n_k.

If the n_k are bounded along a subsequence, one family occurs infinitely often. All its frequencies are at most 1/2 and its density is at least 1/3 − ε > 1/16, so it is a block family by (4), a contradiction.

Otherwise we may assume n_k → ∞. Since d_i(F_k) is 2μ(F_k) times the excess of the frequency of i over 1/2, Lemma 1 applies. The limit object F has density at least 1/3 − ε, hence at least 1/3 by Lemma 5. By Proposition 4 it is a block family up to a null set. It depends on finitely many coordinates only, so for large k the same condition on those coordinates defines a block family on [n_k] whose distance from F_k tends to 0 along the subsequence. This contradicts the lower bound η. ∎

**Remark.** Lemmas 2 and 3 use s > 1/3 and not p > 1/3. So a limit object of density at least 1/16 that is not a block family satisfies μ(F_{J,∅}) ≤ 1/3 for every finite J.

## 6. The order log n / n is best possible

Fix a small θ > 0. Split n−1 elements into groups of size r with about θ·2^r groups, and let T be the family of all sets that meet every group. T is an up-set, so it is union-closed. As r → ∞ its density tends to e^(−θ), and each element has frequency 2^(r−1)/(2^r − 1) = 1/2 + O(2^(−r)) = 1/2 + O_θ((log n)/n). This construction (dual tribes) is also the one used in [Asaka].

Now let F consist of the same sets, regarded as subsets of [n] that omit the element n. Its density tends to e^(−θ)/2, which is just below 1/2, and the frequencies are unchanged. Its distance from the block family {A : n ∉ A} tends to (1 − e^(−θ))/2 > 0. Any other block family is at distance at least 1/4 from {A : n ∉ A}, so for small θ it is at distance at least 1/8 from F.

## 7. Large links

For a measurable B ⊆ {0,1}^ℕ let up B be the set of y such that y∖T ∈ B for some finite T. For a finite family, up B is the up-set it generates. For a limit object F, a finite set K, H = F_{K,∅} and j ∉ K, let U_j(H) be the set of X, on the coordinates outside K∪{j}, with (X∪{j})∖T ∈ H for some finite T not containing j. This is the analogue of the link Γ_j. For finite M let up_M B be the set of y with y∖T ∈ B for some T ⊆ [M].

**Lemma 6 (uniform links).** Let v > 0 and let B be a section F_{K,b} with μ(up B) ≥ v. For every τ > 0 there is M′ such that, with probability tending to 1 over the coordinates z beyond the first m as m → ∞, for every j with M′ < j ≤ m the set of X with X∪{j} ∈ up(B^z ∩ {j ∈ y}) has measure at least v − τ. Here B^z is the section on the first m coordinates.

*Proof.* Choose M with μ(up_M B) ≥ v − τ/4. For j > M, every y ∈ up_M B with j ∈ y has a witness y∖T ∈ B with T ⊆ [M], so j ∈ y∖T. Hence the set in question contains the part of up_M B on {y_j = 1}, and for m ≥ M this also holds in the sections. Moreover Inf_j(up_M B) ≤ 4^M Inf_j(B), which is summable over j. By Markov's inequality there is M′ such that, outside a set of z of small probability, all j with M′ < j ≤ m have influence at most τ/4 on the section of up_M B. By reverse martingale convergence the measure of that section tends to μ(up_M B). ∎

For a fixed j, the links of H^z increase with m to U_j(H), and their measures converge almost surely to μ(U_j(H)). (Bound them from below by the sets with T ⊆ [M] and from above by U_j(H), and use reverse martingales.)

**Lemma 7.** For a finite union-closed B on a set L, let A_j be the complement of Γ_j(B) in 2^(L−j), let p_j = μ(A_j), and let λ_j be the larger of log₂(1/p_j) and the constant min(1, 2v/(1−v)) with v = 1 − p_j. For y ∈ up B let I(y) be the largest member of B contained in y, and let M(y) be the number of y′ ∈ up B with I(y′) = I(y). For X ⊆ L−j put w_j(X) = 1/M(X∪{j}) if X∪{j} ∈ up B and j ∉ I(X∪{j}), and w_j(X) = 0 otherwise. Then

S(B) ≥ 2^(1−|L|) Σ_j (λ_j − 1) Σ_X w_j(X) + 2^(−|L|) Σ′ 1/M(y),

where Σ′ runs over the cube edges from a point outside up B to a point y ∈ up B.

*Proof.* This is the proof of the redistribution lemma of [SP] with two terms kept. The function w_j vanishes on Γ_j(B). A down-set of density x ≤ p_j has edge boundary at least x·log₂(1/x) ≥ x·log₂(1/p_j) by the edge-isoperimetric inequality, so the smoothing lemma of [SP] applies to w_j with constant λ_j. It is used there for each j separately, so different constants are allowed. The edges entering up B contribute the nonnegative increments 1/M(y), which [SP] drops. ∎

**Proposition 8.** Let F be a limit object. Suppose that for some finite K the section H = F_{K,∅} has μ(U_j(H)) ≥ 1/3 for all j ∉ K. Then F_{K′,∅} is the full cube for some finite K′ ⊇ K, and F agrees, up to a null set, with a union-closed family depending on finitely many coordinates.

*Proof.* If X ∈ U_j(H), then X∪{j} ∈ up H. So up H has density at least 1/3 on {y_j = 1} for every j ∉ K. As j → ∞ this density tends to μ(up H), because the degree-one Fourier coefficients of an L² function tend to 0. Hence μ(up H) ≥ 1/3. By Lemma 6 for large j, and by the convergence stated after it for the remaining finitely many j, for every τ > 0 all links of H^z have measure at least 1/3 − τ with probability tending to 1. As in Lemma 2, this gives S(F_{K,b}) = 0 for all b ⊆ K. In particular S(H) = 0.

*Cores in the limit.* For y ∈ up H let I_m(y) be the core of y in the section on the first m coordinates. It increases with m, and y∖I_m(y) is finite once it is defined, so I_m(y) is eventually constant. Call the limit I(y). It lies in H, and y∖I(y) is finite. Let M_m be the multiplicity function of Lemma 7 at level m. The fibres are disjoint, so ∫_H M_m ≤ 1 and μ{X ∈ H : M_m(X) > R} ≤ 1/R for all m and R. The map y ↦ I(y) is given by finite modifications on countably many pieces, so the distribution of I(y) is absolutely continuous with respect to μ restricted to H. Hence the functions M_m(y) on up H are tight, uniformly in m.

*Two consequences.* Apply Lemma 7 to H^z, take the mean over z and let m → ∞. The left side tends to S(H) = 0. The loss from constants λ_j < 1 tends to 0. So both sums on the right, restricted to nonnegative terms, tend to 0.

First, μ(up H) = 1. Otherwise, since μ(up H) > 0, the 0–1 law shows that up H is not invariant under finite modifications, so for some i the set of y ∉ up H with y∪{i} ∈ up H has positive measure. By tightness, these edges contribute a positive amount to the second sum in the limit, a contradiction.

Second, p_j = 1 − μ(U_j(H)) is either 0 or at least 1/2, for every j ∉ K. If 0 < p_j < 1/2, then λ_j stays above 1 by a fixed amount. For X outside U_j(H) and X∪{j} ∈ up H, which is almost every such X, we have j ∉ I(X∪{j}). So by tightness the mean of w_j does not tend to 0, a contradiction.

*End of the proof.* For almost every X, X ∉ U_j(H) holds if and only if j ∈ y∖I(y) for y = X∪{j}. Since y∖I(y) is finite for almost every y, dominated convergence gives p_j → 0. So only finitely many p_j are nonzero. Let J₀ be the set of these j. Then y∖I(y) ⊆ J₀ for almost every y. This also holds for y₀ = y∖J₀, for almost every y, since finite modifications preserve null sets. But y₀∖I(y₀) is disjoint from J₀, so y₀ = I(y₀) ∈ H. Thus F_{K∪J₀,∅} is the full cube. The last paragraph of the proof of Proposition 4 now shows that F depends on finitely many coordinates only and is union-closed on them. ∎

## 8. Proof of Theorem 2

As in Section 5 it is enough to show that every limit object F of density p ≥ 1/16 is a block family. Suppose F is not.

For every finite K there is j ∉ K with μ(U_j(F_{K,∅})) < 1/3. Otherwise F is, by Proposition 8, a union-closed family on finitely many coordinates, and it is a block family by (4).

Fix a small ε > 0. Choose q_1, q_2, … one after the other. With K_i = {q_1, …, q_i}, let q_i be such that v_i = μ(U_{q_i}(F_{K_{i−1},∅})) is less than 1/3 and at most ε above the infimum over all j ∉ K_{i−1}. Let B_i be the section of F_{K_{i−1},∅} at q_i = 1. Then μ(up B_i) = v_i. Put b_i = μ(B_i) ≤ v_i and s_i = S(B_i).

*The estimates for one layer.* [SP, Proposition "estimates"] bounds b and s for a finite union-closed B with v = μ(up B) < 1/3 and a family H′ with X ∪ Y ∈ B for X ∈ B, Y ∈ H′, whose links all have measure at least v. We use it for sections of B_i and of H′ = F_{K_i,∅} ∪ B_i. The link of H′ in direction x is the section at q_i = 1 of U_x(F_{K_{i−1},∅}). That set is an up-set of measure at least v_i − ε, so the link has measure at least v_i − ε. For large x the bound holds uniformly in the sections by Lemma 6 for B_i. The hypothesis enters the proof in [SP] only through the constant λ in the transfer inequality, and lowering λ to λ′ changes the bounds by at most (λ−λ′)/2. In the sections, the measures of B_i and of up B_i converge in probability to b_i and v_i, and the remaining z have probability tending to 0 and bounded contributions. So the estimates hold for b_i, s_i, v_i up to an error O(ε).

*The cuts.* For i ≥ 2 let T_i = 2^(−(i−1)) S(F_{K_{i−1},∅}). The proof of [SP, Lemma "cut"] uses that the scores of the sections F_{K_{i−1},C} have sum at most 0, that the links of F_{K_{i−1},∅} have measure at least v_i (here v_i − ε), and that the sets up F_{K_{i−1},C}, over all C with first element q_j, have total measure at most 2^(i−1−j) v_j. All this holds here, so T_i ≤ 2^(−i) κ_i (1/3 − v_i) + O(ε) with κ_i = ¾(2^i − 2).

*Adding up.* Let 𝒟 = (3/2)p − S_*, where S_* is the sum of d_i(F) over all i ≠ q_1. Then S_* ≤ 0 and 𝒟 ≥ (3/2)p ≥ 3/32. Split F by the first q_i in x for i ≤ w, as in the formulas (layers) and (cutsum) of [SP]. The part of F with x ∩ K_w = ∅ contributes at most 2^(−w)(w + 3/2) to 𝒟, because its score is at least −1, and its contributions to the finitely many T_i that are used also tend to 0 as w → ∞. Use the multipliers α_4, …, α_10 of [SP, table "alphas"] and v_i < 1/3. The computation in [SP] for w ≥ 13, without its last term, gives

𝒟 ≤ 1477/32000 + (1/3) Σ_{i≥5} 2^(−i) C_i + O(ε) = 17983/192000 + O(ε) < 18000/192000 = 3/32

for small ε, a contradiction. ∎

## 9. What is open

- Densities below 1/16. Proposition 8 has no density assumption, so a layer argument of the kind in [SP] that works at a lower density might carry over in the same way. A limit object obtained from a finite counterexample to Frankl's conjecture has the same density as the counterexample, so the statement at all densities would contain the conjecture.
- Explicit values of ε and c(η).

## Check

`python3 check_small.py` takes about a second and uses only the standard library. It confirms (4) for families of 8 sets on 4 points, and the case v = 1/3 of (3) for all pairs of families on 3 points and for random pairs on 4 points. It does not check the proof above.

## References

- [Asaka] Asaka-Astronage, *Stability near half frequency in union-closed families*, [folder half-frequency-classification/stability](https://github.com/Asaka-Astronage/frankl-union-closed/tree/67ce55143e8f9a94578b4789b6f6187d0a7ffa81/half-frequency-classification/stability), December 2026.
- [Friedgut] E. Friedgut, *Boolean functions with low average sensitivity depend on few coordinates*, Combinatorica 18 (1998). [doi:10.1007/PL00009809](https://doi.org/10.1007/PL00009809)
- [Karpas] I. Karpas, *Two results on union-closed families*, 2017. [arXiv:1708.01434](https://arxiv.org/abs/1708.01434)
- [SP] S. Premkrishna, *Union-closed families of density at least one sixteenth*, 22 December 2026. [Repository](https://github.com/shrishpremkrishna/union-closed-sixteenth). The author states that the main theorem is proved in Lean; we have not run that proof. We checked the lemmas used in (3) and in Sections 7 and 8 against the text. The certificates for the one-layer estimates were re-checked in rational arithmetic with a separate program written from the text of the paper (at commit 73c35ad), and all 105 cases pass.
