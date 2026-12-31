# Density down to 1/18

Notation, the numbered facts (1)–(4), limit objects, Lemma 1, Lemma 6 and Proposition 8 are in [`README.md`](README.md). This proof was found and written by an AI system and checked by a second AI session. No mathematician has checked it. It relies on a finite theorem of others, quoted in Section 1.

Put ρ = 31079/560000 = 0.05549… < 1/18.

**Theorem 16.** For every η > 0 there is c(η) > 0 such that every union-closed F ⊆ 2^[n], n ≥ 2, of density at least 1/18 and at distance at least η from every block family has an element of frequency at least 1/2 + c(η)·(log n)/n.

**Corollary 17.** Theorem 3 holds for density at least 1/18 in place of 1/16, with another constant C.

The number 1/18 can be replaced by any fixed number above ρ, with constants that depend on it. The constants are not explicit.

*Proof of Corollary 17.* In the proof of Theorem 3 the density is used twice: to bound m in Theorem 10, and to apply Theorem 2 to families far from all block families. For the second use Theorem 16. ∎

## 1. The finite theorem

**(4′)** *[Huang, folder `boundary/`]. Let F be union-closed with |F ∪ {∅}| ≥ ρ·2^n, where n ≥ 1 is the size of the union of F. Then some element has frequency strictly above 1/2, unless F is a block family.*

The source is dated 27 December 2026 and calls itself a research draft; its text is signed OpenAI Codex. It continues work of Aguilera and of Long. We did not see those two papers and worked from the full proofs in the repository. We read these proofs line by line and found no error. The numerical certificates were re-checked with the separate program `recheck_18.py`.

For the proof below we need the inside of that argument, in the language of complements. Let D be an intersection-closed family on finitely many points, with density α, and let t_i be the integral of 1_D(x)(2x_i − 1), so t_i = −d_i for the family of complements. For real a put S(a) = a·α + Σ_i t_i. For a family E let ↓E be the family of all subsets of its members. For y ∈ ↓D let x(y) be the smallest member of D that contains y, let J(y) be the number of y′ with x(y′) = x(y), and let z_r be the measure of {y : J(y) ≤ r}.

**(5)** *[Huang, `boundary/`, Lemma 2]. Suppose that for every j there is an increasing event F_j on the face y_j = 0 of measure at most 1 − b, whose intersection with ↓D consists of the y with j ∈ x(y). Let φ be the edge-isoperimetric profile of the cube and let 0 ≤ c ≤ 1 with φ(z) ≥ cz for 0 ≤ z ≤ 1 − b. Then for all integers 1 ≤ ℓ ≤ q < 2ℓ and m ≥ 0*

S(a) ≤ Σ_{j≥1} (z_j − z_{j−1}) A_j − Σ_{r≥ℓ} (φ(z_r) − 2z_r − G_m(z_r))/(r(r+1)),

*where G_m(z) = 2Σ_{i=1}^m max(0, z − 2^(−i)) and A_j = A_j(a, c, ℓ, q, m) are explicit bounded numbers that depend continuously on c.*

Two consequences are used.

- **(5a)** If b ≤ μ(↓D) ≤ h for an interval [b, h] of the certificates and the events F_j have measure at most 1 − b, then S(a) is at most the cap in this table. The certificates prove this for every real sequence 0 ≤ z_1 ≤ z_2 ≤ … ≤ h, by a convex combination of finitely many instances of (5). Their intervals cover [0, 1/3].

| a | 4/3 | 1/3 | 1 | 2 |
|---|---|---|---|---|
| cap | 0.0275 | 0.0092 | 0.0185 | 0.0755 |

- **(5b)** With ℓ = q = 1, c = m = b = 0: S(a) ≤ (a − 2)·μ(↓D) if a ≥ 3 and μ(↓D) ≤ 1/3. Without the last condition S(a) is still at most a constant depending only on a.

## 2. The proof for limit objects

By the compactness argument of Section 5 of the README, with (4′) in place of (4), it is enough to show: *a limit object of density p ≥ 1/18 is a block family up to a null set.*

Suppose F is a limit object of density p ≥ 1/18 and not a block family. Let D be the set of complements. It has density p, all t_i ≥ 0, and Σ t_i converges absolutely. By (a) in Section 2 of the README, D is intersection-closed for finite modifications: up to null sets, if S and T are finite and x ∪ S, x ∪ T ∈ D, then x ∪ (S ∩ T) ∈ D. For a finite set A of coordinates let D_A be the section of D at x_i = 1 for all i ∈ A, and for j ∉ A let

K_j^A = {y ∌ j : y ∪ T ∈ D_A for some finite T with j ∉ T},

measured in the cube without A and j. This is the family of complements of U_j(F_{A,∅}).

**Step 1: the order never stops.** For every finite A some j ∉ A has μ(K_j^A) < 1/3. Otherwise, by Proposition 8, F is a union-closed family on finitely many coordinates of density at least 1/18 > ρ with all frequencies at most 1/2, so it is a block family by (4′).

Fix ε > 0. Choose q_1, q_2, … one after the other. With A_s = {q_1, …, q_s}, let q_s ∉ A_{s−1} be such that κ_s = μ(K_{q_s}^{A_{s−1}}) is less than 1/3 and at most ε above the infimum over all j ∉ A_{s−1}. Let E_s be the section of D_{A_{s−1}} at x_{q_s} = 0. Let ↓E_s consist of all y with y ∪ T ∈ E_s for some finite T. Then μ(↓E_s) = κ_s.

**Step 2: finite sections of E_s.** Order the coordinates outside A_s, and fix the coordinates z beyond the first m of them. Let E_s^z be the resulting family on the first m. For almost every z it is intersection-closed. We claim that for every τ > 0, with probability tending to 1 as m → ∞, the following hold.

- *(i)* |μ(↓E_s^z) − κ_s| ≤ τ.
- *(ii)* For every j ≤ m there is an event F_j as in (5) for E_s^z, of measure at most 1 − κ_s + ε + τ.

(i) The sets ↓E_s^z, for all z together, form a set that increases with m to ↓E_s. So their measures converge in probability to κ_s, by reverse martingale convergence.

(ii) Consider D_{A_{s−1}} on the coordinate q_s and the first m others, with z fixed. This is an intersection-closed family D^z. Let L_j be the set of y with y_j = y_{q_s} = 0 that are contained in a member of D^z omitting j. It is decreasing. Let F_j be its complement in the face. If y ∈ ↓E_s^z, y_j = 0 and y ∈ L_j, then a member of D^z that contains y and omits j can be intersected with a member that contains y and omits q_s. So some member of E_s^z contains y and omits j. The converse is clear. Hence F_j has the property required in (5). It remains to bound μ(L_j) from below. It is not enough to look at subsets of members of E_s here, because L_j may contain points outside ↓E_s.

- *Large j.* For finite M let ↓_M E_s consist of the y with y ∪ T ∈ E_s for some T among the first M coordinates. Choose M with μ(↓_M E_s) ≥ κ_s − τ/4. If j > M, y ∈ ↓_M E_s and y_j = 0, the witness y ∪ T also omits j. So for m ≥ M the set L_j contains the part of ↓_M E_s on {y_j = 0}. The influences of ↓_M E_s are at most 4^M times those of E_s (it is a union of 2^M modifications of E_s, one for each T), hence summable. As in Lemma 6, there is M′ such that with probability close to 1 all j with M′ < j ≤ m satisfy μ(L_j) ≥ κ_s − τ.
- *The finitely many j ≤ M′.* As m grows, L_j increases to the part of K_j^{A_{s−1}} on {y_{q_s} = 0}. Since K_j^{A_{s−1}} is decreasing up to null sets, this part has relative measure at least μ(K_j^{A_{s−1}}) ≥ κ_s − ε. Reverse martingale convergence gives the claim.

**Step 3: the score bounds hold for E_s up to o(1).** Put S_s(a) = a·μ(E_s) + Σ_{i∉A_s} t_i(E_s). It is the limit, as m → ∞, of the mean over z of the scores of E_s^z.

Let κ_s lie in the interval [b, h] of a certificate. For the typical z of Step 2 the assumptions of (5) hold with b − ε − τ in place of b, and z_r ≤ h + τ. The constant c can be taken as the minimum of 1 and the certificate's lower bound for φ(z)/z on (0, min(1, 1 − b + ε + τ)], and this is continuous at ε = τ = 0. Multiply the sequence (z_r) by h/(h + τ). The right side of (5) changes by an amount that tends to 0 with τ, because the coefficients A_j are bounded and φ and G_m are uniformly continuous, and the certificate then bounds it by the cap. The remaining z have probability tending to 0, and their scores are bounded above by (5b). So S_s(a) is at most the cap plus an error o(1) that tends to 0 with ε. In the same way, after rescaling (z_r) so that it stays at most 1/3, (5b) gives S_s(s−2) ≤ (s−4)κ_s + o(1) ≤ (s−4)/3 + o(1) for s ≥ 5. These errors depend on s and ε only.

**Step 4: adding up.** Consider

T = (7/6)p + (5/6)t_{q_2} + Σ t_i, where the sum runs over all i other than q_1 and q_2.

All t_i are ≥ 0, so T ≥ (7/6)p. Split D by the first q_s with x_{q_s} = 0, for s ≤ w. The part s has weight 2^(−s) and lies in E_s. Its contribution to T is

- for s = 1: at most ½·S_1(4/3), because the missing 1/6 of t_{q_2} costs at most μ(E_1)/6;
- for s = 2: ¼·S_2(7/6 − 5/6) = ¼·S_2(1/3);
- for s ≥ 3: 2^(−s)·S_s(7/6 + 5/6 + (s−3) − 1) = 2^(−s)·S_s(s−2).

The part with x_{q_s} = 1 for all s ≤ w contributes at most 2^(−w)(w + C) with an absolute constant C, by (5b) applied to its finite sections. Let ε → 0 and then w → ∞:

(7/6)p ≤ 0.0275/2 + 0.0092/4 + 0.0185/8 + 0.0755/16 + Σ_{s≥5} (s−4)/(3·2^s) = 31079/480000 = (7/6)ρ.

So p ≤ ρ < 1/18, a contradiction. ∎

## 3. Going lower

The repository [Huang] also contains statements at lower densities, down to below 1/25. We did not verify them. [Another repository](https://github.com/long-mathematics/frankl-union-closed-sets/tree/main/research/frequency/nested-shadows) (Long, December 2026) claims density 1/20 by a different method; we have not read that proof. Steps 1 to 4 use only that the bound for each layer comes from finitely many continuous inequalities like (5) and that the series converges. So we expect that the improvements in [Huang] carry over in the same way, but this is not proved here. By Theorem 4 the statement at every fixed density is equivalent to Frankl's conjecture.

## 4. Check

`recheck_18.py` reads the certificates of [Huang] only as data. It checks, in rational arithmetic with outward rounding, the four caps in (5a) (875 leaves), the final sum, the finite corrections for n ≥ 8, the case n = 7 of the finite theorem (2714 lists), and the induction step of the isoperimetric lemma up to dimension 7. It needs only the standard library and takes about 10 seconds. It does not check the written proof.

```
git clone https://github.com/shenhuang343/frankl
git -C frankl checkout 4972173
python3 recheck_18.py frankl/boundary/sections
```

## Reference

- [Huang] shenhuang343, [frankl](https://github.com/shenhuang343/frankl/tree/4972173/boundary), folders `boundary/`, `density/` and `audit/`, December 2026, at commit 4972173.
