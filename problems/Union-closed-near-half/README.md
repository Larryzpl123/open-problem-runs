# Union-closed families with maximum frequency close to 1/2

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Status.** Partial result towards the structure question below. Theorem 4 is a conditional equivalence; Frankl's conjecture itself is not proved here. Written proof, not formalized. It was developed and checked with AI assistance; no mathematician has checked it. It relies on a preprint of others ([SP] below), and Theorems 16 and 18 on research drafts of others ([Huang]). We re-checked the computer certificates of both and the lemmas we use, but we did not run their Lean proofs.

## The question

A family F of subsets of [n] is *union-closed* if A, B ∈ F implies A ∪ B ∈ F. Frankl's conjecture says that some element lies in at least half of the members (if F has a nonempty member). The known families in which every element has frequency at most 1/2 are the *block families*: all unions of a set of disjoint blocks, with any remaining elements unused.

If the maximum frequency is only slightly above 1/2, must F be close to a block family?

The *density* of F is |F|/2^n. The *distance* of two families is |F △ G|/2^n.

A bound independent of n is impossible: for odd n the family of all sets with more than n/2 elements has density 1/2 and maximum frequency 1/2 + O(1/√n), and is far from every block family. The right scale is log n / n.

## Result

**Theorem 1.** There is an absolute constant ε > 0, and for every η > 0 a constant c(η) > 0, such that the following holds. Let n ≥ 2 and let F ⊆ 2^[n] be union-closed with density at least 1/3 − ε and distance at least η from every block family. Then some element has frequency at least 1/2 + c(η)·(log n)/n.

**Theorem 2.** The same conclusion holds, with some c(η) > 0, for all union-closed F of density at least 1/16 and distance at least η from every block family.

**Theorem 3.** There is an absolute constant C such that every union-closed F ⊆ 2^[n], n ≥ 2, of density at least 1/16 is at distance at most

C · nε / log(n + 1/ε)

from some block family, where 1/2 + ε is the maximum frequency in F, assumed to be above 1/2.

Theorem 3 makes the dependence on the distance explicit. Near a block family it holds at every density, with computable constants (Theorem 10). The constant C itself is not explicit, because families far from all block families are handled by Theorem 2.

**Theorem 16.** Theorems 2 and 3 also hold with density at least 1/18 in place of 1/16. The proof is in [`density_one_eighteenth.md`](density_one_eighteenth.md). It uses a recent finite theorem by others, whose certificates we re-checked.

**Theorem 18.** Theorems 2 and 3 also hold with density at least 1/25. The proof is in [`density_one_twentyfifth.md`](density_one_twentyfifth.md). It uses a stronger finite theorem from the same source, whose proof we read; we re-checked the certificates it needs with our own programs.

**Theorem 4.** The following statements are equivalent.

- (i) Frankl's conjecture holds for all finite families.
- (ii) For all p₀ > 0 and η > 0 there is c > 0 such that every union-closed F ⊆ 2^[n], n ≥ 2, of density at least p₀ and at distance at least η from every block family has an element of frequency at least 1/2 + c·(log n)/n.
- (iii) For every p₀ > 0 there is C such that every union-closed F ⊆ 2^[n], n ≥ 2, of density at least p₀ and maximum frequency 1/2 + ε is a block family if ε ≤ 0, and is at distance at most C·nε/log(n + 1/ε) from some block family if ε > 0.

Theorem 4 is conditional. It does not prove Frankl's conjecture, and it does not extend the range of densities in Theorems 1 to 3. It says that the stability statement at all densities is not harder than the conjecture itself.

Theorem 2 contains Theorem 1. We keep both because the proof of Theorem 1 is much shorter and does not use the computer-verified certificates in [SP], apart from quoting the classification in Section 1 (4). The constants ε and c(η) come from a compactness argument and are not explicit. The order (log n)/n cannot be improved, also at densities just below 1/2 (Section 6), and the same examples show that Theorem 3 is of the right order when the distance is bounded below.

**What is new and what is not.**

- For density above 1/2 this is not new. [Asaka] proves a bound of the form of Theorem 3 there, D ≤ C·rε/log(2 + r) with r the number of different columns (elements lying in the same members count once), with explicit constants for each fixed density margin, and also gives a counterexample of the kind mentioned above.
- We found no earlier version for densities at or below 1/2, where block families other than the full power set are close enough to matter. Our search on 31 December 2026 used arXiv, OpenAlex (whose results included Zenodo and Hexagon records), web and GitHub search, and the contents list of openai/math. We also read two related Zenodo papers in full. [Aguilera] shows that Frankl's conjecture, if true for all families, implies that equality at 1/2 holds only for block families; this is conditional and has no stability statement. [Long] proves independently, by finite sampling, that Frankl's conjecture is equivalent to its strict version and to the same classification of the equality case; the part of it that we read has no stability statement. Gebendorfer (Zenodo record 21118055) conjectures that a family in which every element has frequency exactly 1/2 is a block family, and verifies it for at most 5 elements; it also has no stability statement.
- Theorem 4 builds on [Aguilera], who proves that Frankl's conjecture implies the exact statement (ε = 0); [Long] proved this independently. Lemma 13 follows two lemmas there. We checked these arguments and give them in full. The step added here is the correction of small frequency errors in Lemma 12, which is needed to pass to the limit.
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

## 9. A quantitative form

This section proves Theorem 3. It uses finite families only. The first part, Theorem 10, needs neither limits nor the classification (4), and it holds at every density.

For a finite union-closed B on a set L write S(B) for the score, normalized as in Section 1. Besides (3) we use the *transfer inequality* [SP, Proposition "transfer", with t = g = h = 1], and the identity behind it. For X ∈ B let M_X be the number of y ∈ up B whose largest member of B inside y is X, and let e_X be the sum of |y∖X| over these y. Let U_j be the set of y ∈ up B that belong to such a fibre with M_X ≤ j. Let Bd_j be the number of boundary edges of U_j divided by 2^|L|, and put

G = Σ_{j≥1} Bd_j/(j(j+1)), E = 2^(−|L|) Σ_X 2e_X/M_X.

Then S(B) = G − E. If A is a family with X ∪ Y ∈ B for all X ∈ B, Y ∈ A, and if every down-set W in 2^(L−k) disjoint from Γ_k(A) has at least λ|W| boundary edges, for every k ∈ L, then λE ≤ G. Here λ ≥ 0 may be larger than 1.

**Lemma 9.** Let A and B be union-closed families on L with X ∪ Y ∈ B for all X ∈ B, Y ∈ A. Let β = 1 − μ(A) and γ = μ(B). Then

- (a) Σ_i v_i(B) ≤ β;
- (b) if β ≤ 1/3, then S(B) ≥ 0;
- (c) if β ≤ 1/32, then S(B) ≥ (3/5)γ(1−γ).

*Proof.* (a) Let y ∉ B and y−i ∈ B. If y ∈ A, then y = (y−i) ∪ y ∈ B, a contradiction. So y ∉ A, and by the argument for (1) each y occurs for at most one i.

If X∪{k} ∈ A, then X ∈ Γ_k(A). So the complement of Γ_k(A) has measure at most 2β in 2^(L−k). This and (3) give (b).

(c) A down-set W disjoint from Γ_k(A) has density at most 2β ≤ 1/16, so by the edge-isoperimetric inequality it has at least 4|W| boundary edges. Hence E ≤ G/4 and S(B) ≥ (3/4)G. Let γ′ be the measure of the set of X ∈ B with M_X ≥ 2. The sets y∖X, for y in the fibre of X, form a down-set containing ∅, and e_X is its number of internal edges. It is connected, so e_X ≥ M_X − 1 and 2e_X/M_X ≥ 1 if M_X ≥ 2. Therefore γ′ ≤ E ≤ G/4. The set U_1 consists of the X ∈ B with M_X = 1 and has measure γ − γ′. By the Poincaré inequality Bd_1 ≥ 2(γ−γ′)(1−γ+γ′), so G ≥ Bd_1/2 ≥ γ(1−γ) − γ′ ≥ γ(1−γ) − G/4. Thus G ≥ (4/5)γ(1−γ), and (c) follows. ∎

**Theorem 10.** For every m ≥ 0 there is a computable constant C_m with the following property. Let B be a block family of density 2^(−m) on [n], n ≥ 2, and let F ⊆ 2^[n] be union-closed with 0 < D ≤ 4^(−m)/64, where D = μ(F △ B). Let δ be the largest of the numbers d_i(F). Then δ > 0 and

D ≤ C_m · nδ / log(n + 1/δ).

*Proof.* Let J consist of the unused elements of B and of the elements in blocks of size at least 2, and let T = [n]∖J. An unused element lowers the density by a factor 2, and a block of size s by a factor 2^(s−1). So |J| ≤ 2m, and B = {x : x∩J ∈ B_J} for some B_J containing ∅. For b ⊆ J let F_b be the section of F at x∩J = b, a family on T, and let γ_b = μ(F_b). Put e_b = 1 − γ_b if b ∈ B_J and e_b = γ_b otherwise. Then D = 2^(−|J|) Σ_b e_b, and every e_b is at most 4^m D ≤ 1/64. Lemma 9 applies to the pair F_∅, F_b, with β = e_∅ ≤ 4^m D.

*Step 1.* By Lemma 9 (c) and γ_b(1−γ_b) ≥ e_b/2,

Σ_{i∈T} d_i(F) = 2^(−|J|) Σ_b S(F_b) ≥ (3/10)D > 0.

So δ > 0. By Lemma 9 (a), Σ_{i∈T} v_i(F) ≤ 4^m D. Hence I_T = Σ_{i∈T} Inf_i(F) satisfies 0 < I_T ≤ 2nδ + 4^(m+1) D.

*Step 2.* Let κ = 4^(−m) 2^(−15), τ = κD, r = I_T/τ, k = ⌈r⌉ and θ = 9^(−k−2m) r^(−2). Let J₁ be the set of i ∈ T with Inf_i(F) ≥ θ. Then |J₁| ≤ I_T/θ ≤ τ r³ 9^(r+1+2m). Let f be the indicator function of F, and let R be the sum of the squares of its Fourier coefficients f̂(W) over all W with W∩T ⊄ J₁. We claim R ≤ τ/2, following the proof of (2). Since Σ_W |W∩T| f̂(W)² = I_T/4, the W with |W∩T| > k contribute at most I_T/(4k) ≤ τ/4. The other W have at most k + 2m elements and contain some i ∈ T∖J₁. The function (f(x with x_i = 1) − f(x with x_i = 0))/2 has absolute value 1/2 with probability Inf_i(F) and is 0 otherwise. By the Bonami inequality from L^(4/3) to L², the W containing i with |W| ≤ k + 2m contribute at most 3^(k+2m) Inf_i(F)^(3/2)/4. The sum over i ∈ T∖J₁ is at most 3^(k+2m) θ^(1/2) I_T/4 = τ/4.

*Step 3.* For z ⊆ T∖J₁ let F_b^z be the section of F_b at z, a family on J₁, and let γ_b^z = μ(F_b^z) and β^z = 1 − γ_∅^z. For fixed z the families F_∅^z and F_b^z again satisfy the hypothesis of Lemma 9. If β^z ≤ 1/32 we use Lemma 9 (c), and otherwise S(F_b^z) ≥ −1, which follows from (1). So

Σ_{i∈J₁} d_i(F) = 2^(−|J|) Σ_b E_z S(F_b^z) ≥ (3/5) 2^(−|J|) Σ_b E_z γ_b^z(1−γ_b^z) − 2 P(β^z > 1/32).

Here E_z γ_b^z(1−γ_b^z) = γ_b(1−γ_b) − Var_z γ_b^z. The variance is the sum of the squared Fourier coefficients of F_b over the nonempty W ⊆ T∖J₁. By Parseval in the coordinates of J, the mean of these variances over b is at most R. In particular Var_z β^z ≤ 4^m R. The mean of β^z is at most 1/64, so P(β^z > 1/32) ≤ 2^12 4^m R by Chebyshev's inequality. Together,

|J₁|δ ≥ Σ_{i∈J₁} d_i(F) ≥ (3/10)D − R − 2^13 4^m R ≥ (3/10)D − 2^14 4^m κD/2 = D/20.

*Step 4.* Insert the bound for |J₁| and cancel D: 1/20 ≤ δ κ r³ 9^(r+1+2m). So log(1/δ) ≤ C(1 + r), and with the bound for I_T this gives log(1/δ) ≤ C′(1 + nδ/D), where C′ ≥ 1 depends only on m.

If log(1/δ) < 2C′, then nδ/log(n + 1/δ) is bounded below by a positive constant, and D ≤ 1. Suppose log(1/δ) ≥ 2C′. Then D ≤ 2C′ nδ/log(1/δ). If δ ≤ n^(−1/2), then n + 1/δ ≤ 2/δ² ≤ δ^(−4), and the claim follows. If δ > n^(−1/2), then nδ/log(n + 1/δ) ≥ √n/log(2n), which is again bounded below. ∎

*Proof of Theorem 3.* Since δ ≤ 2ε and x/log(n + 1/x) increases with x, we may replace δ by ε in Theorem 10 at the cost of a constant factor. If some block family has distance less than 2^(−14) from F, its density is above 1/32, so m ≤ 4, and Theorem 10 applies (or the distance is 0). Otherwise Theorem 2 gives ε ≥ c·(log n)/n with an absolute constant c > 0. Then nε/log(n + 1/ε) is bounded below by a positive constant, while every distance is at most 1. ∎

## 10. All densities, assuming Frankl's conjecture

Write (FC) for Frankl's conjecture for all finite families. This section proves Theorem 4. It does not use [SP]. The ideas of the following construction and of Lemma 14 are from [Aguilera]; we give complete proofs. Lemma 14 was also proved independently in [Long].

**Product construction.** Let D_1, …, D_N be nonempty intersection-closed families on a finite set I, repetitions allowed. Let f_r be the mean of log₂|∧_{l∈R} D_l| over the r-element sets R ⊆ [N], where ∧ denotes the family of all intersections with one member from each. If f_1 > 0, if f_r < f_1 for 2 ≤ r ≤ N, and if for every i ∈ I the mean over l of the frequency of i in D_l is above 1/2, then (FC) is false.

*Proof.* Take a copy of I for each permutation σ of [N] and let P_l be the product of the D_{σ(l)} over all σ. Each P_l is intersection-closed, and log₂|∧_{l∈R} P_l| = N!·f_{|R|} for every nonempty R ⊆ [N]. Take the union over l of the h-th powers P_l^h, close it under intersection and add ∅. Let A = 2^(N! f_1), and let A′ < A be the largest of the numbers 2^(N! f_r) with r ≥ 2. The powers have A^h members each. Every set that is added by the closure, and every set that lies in two of the powers, belongs to ∧_{l∈R} P_l^h for some R with at least two elements. There are at most 2^N·A′^h such sets. So as h → ∞, all frequencies tend to those obtained by counting the N powers separately. In the copy of i belonging to σ this is the mean over l of the frequency of i in D_{σ(l)}, which is above 1/2. For large h the complements form a union-closed family with a nonempty member in which every element has frequency below 1/2. ∎

**Setting.** Let F be a limit object with p = μ(F) > 0 and let D = {x : 1−x ∈ F}. By (a), if x, x′ ∈ D differ in finitely many coordinates, then x∩x′ ∈ D, up to null sets. For x uniform in D let q_i be the probability of x_i = 1 and c_ij the covariance of x_i and x_j. By (b), q_i ≥ 1/2. Let Z be the set of i with q_i = 1, which has at most log₂(1/p) elements, and let V be the set of all other coordinates.

For m ≥ 1 let z denote the coordinates beyond the first m, and let D^z be the section of D, a family on [m]. It is intersection-closed for almost every z. Quantities with a superscript z refer to D^z. As m → ∞ we have μ(D^z) → p, q_i^z → q_i and c_ij^z → c_ij in probability, for fixed i, j.

**Lemma 11 (row sums).** (a) Σ_{j≠i} |c_ij| is finite for every i and tends to 0 as i → ∞. (b) For every κ > 0 there is M such that for all large m, with probability at least 1 − κ, we have Σ_{j≤m, j≠i} |c_ij^z| ≤ κ and |q_i^z − 1/2| ≤ κ for all i with M < i ≤ m. (c) For every i and κ > 0 there is M such that for all large m, with probability at least 1 − κ, Σ_{M<j≤m} |c_ij^z| ≤ κ.

*Proof.* Let g be the indicator function of D and let Δ_i g(x) be the difference of g at x and at x with coordinate i flipped. Let s(x) be the number of i with Δ_i g(x) ≠ 0. Its mean is the total influence, which is finite, so s is integrable. In terms of Fourier coefficients, 4c_ij = ± ĝ({i,j})/p − ĝ({i})ĝ({j})/p², and |ĝ({i})| ≤ Inf_i/2. The coefficient ĝ({i,j}) is, up to sign, one quarter of the mean of Δ_iΔ_j g multiplied by a sign. If Δ_iΔ_j g(x) ≠ 0, then among the four points obtained from x by flipping i and j there is one where both Δ_i g and Δ_j g are nonzero, since a 2×2 table with entries 0 and 1 in which every entry agrees with a neighbour is constant or has two equal rows or columns. Since |Δ_iΔ_j g| ≤ 2,

|ĝ({i,j})| ≤ 2 P(Δ_i g ≠ 0, Δ_j g ≠ 0), and Σ_{j≠i} |ĝ({i,j})| ≤ 2 E[s · 1(Δ_i g ≠ 0)].

As i → ∞, Inf_i = P(Δ_i g ≠ 0) → 0, and (a) follows because s is integrable. For (b), note that the function s of D^z is at most s(x, z). Choose R such that E[s · 1(s > R)] is small, then M such that Σ_{i>M} Inf_i is small compared with 1/R, and apply Markov's inequality in z to both quantities. For (c) use Σ_{j>M} P(Δ_j g ≠ 0) = Σ_{j>M} Inf_j. ∎

Let θ_i^z = max(0, 1/2 − q_i^z) + 2^(−m) for i ∈ V, i ≤ m. Then Σ_i θ_i^z → 0 in probability: each term tends to 0, and the terms with i > M are at most Σ_{i>M} Inf_i(D^z)/μ(D^z) + m2^(−m) in total, with small mean if M is large. Let T_i = {x ∈ D^z : x_i = 1}. The frequency of j in T_i is q_j^z + c_ij^z/q_i^z.

**Lemma 12 (cheap correction).** With probability tending to 1 there are numbers ρ_i ≥ 0 for i ∈ V, i ≤ m, such that Σ_i ρ_i c_ij^z/q_i^z ≥ θ_j^z for all j ∈ V, j ≤ m, and Σ_i ρ_i → 0.

*Proof.* Put ρ_i = q_i^z ρ′_i, so that Σρ_i ≤ Σρ′_i. Minimizing Σρ′_i subject to Σ_i ρ′_i c_ij^z ≥ θ_j^z and ρ′ ≥ 0 is a linear program. Its dual is to maximize Σ_j θ_j^z y_j subject to y ≥ 0 and Σ_j c_ij^z y_j ≤ 1 for all i. If the lemma fails, there are ν > 0 and a sequence of pairs (m, z) with m → ∞ and dual feasible y with Σ_j θ_j^z y_j ≥ ν, along which Σθ_j^z → 0, the convergences above hold, and the bounds in Lemma 11 (b), (c) hold from some point on for each κ from a sequence tending to 0. Let Y = max y_j. Then Y ≥ ν/Σθ_j^z → ∞. The vector w = y/Y has entries in [0, 1] and maximum 1, and Σ_j c_ij^z w_j ≤ 1/Y for all i.

If w_i = 1, then c_ii^z ≤ 1/Y + Σ_{j≠i} |c_ij^z|. For large i the left side is close to 1/4 and the right side is small. So i stays bounded, and after passing to a subsequence it is a fixed i₀ and w converges in every coordinate to some w̄ with w̄_{i₀} = 1. By Lemma 11 (c) we may take limits: Σ_j c_ij w̄_j ≤ 0 for all i ∈ V.

We claim that Σ w̄_i is finite. Take M such that c_ii ≥ 1/5 and Σ_{j≠i} |c_ij| ≤ 1/20 for i > M. For these i,

w̄_i ≤ b_i + Σ_{j>M, j≠i} 5|c_ij| w̄_j, where b_i = 5 Σ_{j≤M} |c_ij| w̄_j,

and Σ b_i is finite by Lemma 11 (a). The symmetric matrix with entries 5|c_ij| (i ≠ j, both above M) has row and column sums at most 1/4. So it has norm at most 1/4 on bounded and on summable sequences. Iterating the inequality, and using that w̄ is bounded, we find that w̄ is dominated beyond M by a summable sequence.

Hence L(x) = Σ_j w̄_j x_j converges absolutely, and its variance on D is Σ_i w̄_i Σ_j c_ij w̄_j ≤ 0. So L is constant on D up to a null set. If x, x′ ∈ D differ in finitely many coordinates, then outside a null set x∩x′ ∈ D and L(x∩x′) = L(x) = L(x′), so x and x′ agree wherever w̄_j > 0. In particular x_{i₀} = x′_{i₀}. But i₀ ∈ V, so both D∩{x_{i₀} = 0} and D∩{x_{i₀} = 1} have positive measure, and by the 0–1 law some finite modification maps a part of positive measure of one into the other. This is a contradiction. ∎

**Lemma 13.** Assume (FC). Then q_i ∈ {1/2, 1} for all i, and c_ij ≥ 0 for all i ≠ j.

*Proof.* Suppose not. Take m large and z typical, and let L = log₂|D^z|. We build a list of subfamilies of D^z and apply the product construction. All intersections stay in D^z, so their logarithmic sizes are at most L. Let H_i = {x ∈ D^z : x_i = 0}. Any intersection involving H_i is contained in H_i.

The list has proportion ρ_i of the family T_i for each i, with ρ from Lemma 12, and proportion 1 − Σρ_i of a *main list* chosen below. In the main list the mean frequency of every j will be exactly q_j^z. So in the whole list the mean frequency of j ∈ V is at least 1/2 + 2^(−m), and that of j ∈ Z is 1. As these are strictly above 1/2, we may change the proportions slightly to rational ones. Repeat the list k times and let k → ∞ with m and z fixed. Then the families in any fixed number of random distinct positions become independent. Since Σθ_i^z → 0, for typical z we have q_i^z ≥ 1/4 for all i ∈ V, i ≤ m, so |T_i| ≥ |D^z|/4. Hence the corrections lower f_1 by at most 2Σρ_i, which tends to 0 as m → ∞. The rational proportions and the limit k → ∞ are taken after m and z have been fixed.

*Case A: 1/2 < q_i < 1 for some i.* The main list has H_i in proportion 1 − q_i^z and T_i in proportion q_i^z. Write q = q_i, a = log₂(1/(1−q)) and b = log₂(1/q), so a > b. Up to o(1), f_1 = L − (1−q)a − qb. Fix t. If r ≥ t, then with probability at least 1 − q^t − o(1) one of the first t families is H_i, so f_r ≤ L − (1−q^t)a + o(1). Since a > (1−q)a + qb, some fixed t gives a gap f_1 − f_r bounded below. If 2 ≤ r < t, then with probability 1 − o(1) no correction occurs among the r families. The intersection is then contained in H_i if H_i occurs and equals T_i otherwise, so f_r ≤ L − (1−q^r)a − q^r b + o(1), and the gap is at least (q − q^r)(a − b) − o(1).

*Case B: all q_i are 1/2 or 1, and c_ij < 0 for some i ≠ j.* Then i, j ∈ V and q_i = q_j = 1/2. Let u be the probability of x_i = x_j = 0, which is also that of x_i = x_j = 1. Then u < 1/4. Also u > 0, because for typical z the families H_i and H_j are nonempty and the intersection of two of their members lies in D^z and omits i and j. The main list has H_i, T_i, H_j, T_j in proportions (1−q_i^z)/2, q_i^z/2, (1−q_j^z)/2, q_j^z/2, all of which tend to 1/4. So f_1 = L − 1 + o(1). For r = 2, if both families belong to the same coordinate, the logarithmic size is at most L − 1 + o(1). If they belong to different coordinates, it is at most L − log₂(1/u) + o(1) for two families H, at most L − 1 + o(1) for exactly one, and at most L otherwise. So f_2 ≤ L − 1 − (1/8) log₂(1/(4u)) + o(1). For r ≥ 3 look at the first three families. The logarithmic size is at most L minus the number of different families among H_i, H_j that occur, up to o(1), since log₂(1/u) > 2. The mean of this number tends to 2(1 − (3/4)³) = 37/32. So f_r ≤ L − 37/32 + o(1).

In both cases f_1 − f_r is bounded below by a positive constant that does not depend on m and r, up to o(1) as m → ∞. So for large m and typical z the product construction contradicts (FC). ∎

**Lemma 14 (rigidity; [Aguilera, Theorem 1], and independently [Long]).** Assume (FC). Then a nonempty union-closed family F on a finite set, in which every element has frequency at most 1/2, is a block family.

*Proof.* Remove the unused elements, and keep one element from each class of elements that lie in the same members. This changes neither the number of members nor the frequencies, and it is enough to show that the new family is the full cube on its ground set I. Let D be the family of complements in I. It is intersection-closed, no element lies in all its members, and different elements lie in different subfamilies. We show by induction on |I| that these properties, together with q_i ≥ 1/2 for all i, imply that D is the full cube. For I = ∅ this is clear.

The product of F with the full cube on infinitely many further coordinates is a limit object. So by Lemma 13, q_i = 1/2 for all i ∈ I and c_ij ≥ 0 for i ≠ j. The intersection of all members of D is ∅, so ∅ ∈ D. Let i ∈ I. The intersection of all members of D that contain i is again in D. If it contained some j ≠ i, then j would lie in every member that contains i, and since q_i = q_j the two elements would lie in the same members. So {i} ∈ D for every i ∈ I.

Fix i ∈ I. Let D₁ be the family of all x−i with i ∈ x ∈ D, and D₀ the family of all x ∈ D with i ∉ x. Both are intersection-closed on I−i, contain ∅, and have |D|/2 members. In D₁ every j ≠ i has frequency q_j + c_ij/q_i ≥ 1/2. Its family of complements therefore again gives a limit object, and Lemma 13 together with ∅ ∈ D₁ shows that these frequencies are exactly 1/2. Taking the mean, every j ≠ i has frequency 1/2 in D₀ too. Moreover D₀ contains ∅ and all {j} with j ≠ i, so different elements lie in different subfamilies of D₀. By induction D₀ is the full cube on I−i. Since |D₁| = |D₀|, so is D₁. Hence D is the full cube. ∎

**Proposition 15.** Assume (FC). Then every limit object of positive measure is a block family up to a null set.

*Proof.* If F is a limit object with μ(F) > 0, then so is $F_{\{i\},\varnothing}$ for every i. It corresponds to the part x_i = 1 of D, its measure is 2q_i μ(F) > 0, and the numbers q_j become q_j + c_ij/q_i ≥ 1/2 by Lemma 13. By induction every F_{K,∅} with K finite is a limit object of positive measure. By Lemma 13 its measure stays the same or doubles when one element is added to K. So there is K for which μ(F_{K,∅}) is largest. Then for every finite K′ ⊇ K and k ∉ K′ we have μ(F_{K′,∅}) = μ(F_{K,∅}) and d_k(F_{K′,∅}) = 0. This is all that the proof of Proposition 4 uses to show that F_{K,∅} is the full cube, and that F depends on K only, is union-closed there, and has all frequencies at most 1/2. By Lemma 14, F is a block family. ∎

*Proof of Theorem 4.* (i) ⇒ (ii): This is the argument of Section 5, with Proposition 15 in place of Proposition 4 and Lemma 5, and with Lemma 14 in place of (4).

(ii) ⇒ (i): Let F₀ be a counterexample to (FC) and let F be the product of F₀ with the full cube on one new element. The maximum frequency in F is exactly 1/2. The family F is not a block family, because some element has frequency strictly between 0 and 1/2. So its distance from all block families is positive, which contradicts (ii).

(i), (ii) ⇒ (iii): If ε ≤ 0, use Lemma 14. If ε > 0, argue as in the proof of Theorem 3, with (ii) in place of Theorem 2; now m ≤ log₂(1/p₀) + 1 in Theorem 10.

(iii) ⇒ (ii): If the distance is at least η, then ε > 0 and nε/log(n + 1/ε) ≥ η/C, which gives ε ≥ c(log n)/n because x/log(n + 1/x) increases with x. ∎

## 11. What is open

- Densities below 1/25, without assuming Frankl's conjecture (for 1/25 to 1/16 see Theorems 16 and 18). By Theorem 10 only families far from every block family remain. Proposition 8 has no density assumption, so a layer argument that works at a lower density might carry over in the same way, as it did for 1/18 and 1/25. By Theorem 4 the statement at all densities is equivalent to Frankl's conjecture.
- Explicit values of the constants in Theorems 1, 2 and 3.

## Check

`python3 check_small.py` takes about a second and uses only the standard library. It confirms (4) for families of 8 sets on 4 points, and the case v = 1/3 of (3) for all pairs of families on 3 points and for random pairs on 4 points. It does not check the proof above.

`recheck_18.py` re-checks the certificates behind the finite theorem used for Theorem 16; see `density_one_eighteenth.md`. `recheck_25.py`, `recheck_25_leaf.cpp` and `recheck_25_small.cpp` do the same for Theorem 18; see `density_one_twentyfifth.md`.

## References

- [Huang] shenhuang343, [frankl](https://github.com/shenhuang343/frankl/tree/4972173/boundary), December 2026 (used for Theorem 16), and at commit [ea9dbea](https://github.com/shenhuang343/frankl/tree/ea9dbea/envelope) (used for Theorem 18; preprint [Hexagon 2612.10095v1](https://hexagonmath.org/2612.10095v1)).
- [Aguilera] A. Aguilera, *From Frankl's conjecture to strict majorities and weighted rigidity*, 22 December 2026. [doi:10.5281/zenodo.25533532](https://doi.org/10.5281/zenodo.25533532)
- [Long] C. D. Long, *Frankl's conjecture and the equality case for union-closed families*, Hexagon 2612.06645v1, 23 December 2026. An earlier version of the argument, dated 13 December 2026, is in [the author's repository](https://github.com/long-mathematics/frankl-union-closed-sets/tree/main/tensor/amplification/descent).
- [Asaka] Asaka-Astronage, *Stability near half frequency in union-closed families*, [folder half-frequency-classification/stability](https://github.com/Asaka-Astronage/frankl-union-closed/tree/67ce55143e8f9a94578b4789b6f6187d0a7ffa81/half-frequency-classification/stability), December 2026.
- [Friedgut] E. Friedgut, *Boolean functions with low average sensitivity depend on few coordinates*, Combinatorica 18 (1998). [doi:10.1007/PL00009809](https://doi.org/10.1007/PL00009809)
- [Karpas] I. Karpas, *Two results on union-closed families*, 2017. [arXiv:1708.01434](https://arxiv.org/abs/1708.01434)
- [SP] S. Premkrishna, *Union-closed families of density at least one sixteenth*, 22 December 2026. [Repository](https://github.com/shrishpremkrishna/union-closed-sixteenth). The author states that the main theorem is proved in Lean; we have not run that proof. We checked the lemmas used in (3) and in Sections 7 and 8 against the text. The certificates for the one-layer estimates were re-checked in rational arithmetic with a separate program written from the text of the paper (at commit 73c35ad), and all 105 cases pass.
