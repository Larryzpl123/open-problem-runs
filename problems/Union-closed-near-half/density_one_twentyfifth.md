# Density down to 1/25

Notation, the numbered facts (1)–(4), limit objects, Lemma 1, Lemma 6 and Proposition 8 are in [`README.md`](README.md). The argument for density 1/18 is in [`density_one_eighteenth.md`](density_one_eighteenth.md); this file can be read without it. This proof was found and written by an AI system, and Sections 2 and 3 were re-derived by hand by a second AI session (see Section 4). No mathematician has checked it. It relies on a finite theorem of others, quoted in Section 1.

Put ρ = 127947/3200000 = 0.0399834375 < 1/25.

**Theorem 18.** For every η > 0 there is c(η) > 0 such that every union-closed F ⊆ 2^[n], n ≥ 2, of density at least 1/25 and at distance at least η from every block family has an element of frequency at least 1/2 + c(η)·(log n)/n.

**Corollary 19.** Theorem 3 holds for density at least 1/25 in place of 1/16, with another constant C.

The number 1/25 can be replaced by any fixed number above ρ, with constants that depend on it. The constants are not explicit.

*Proof of Corollary 19.* In the proof of Theorem 3 the density is used twice: to bound m in Theorem 10, and to apply Theorem 2 to families far from all block families. For the second use Theorem 18. ∎

## 1. The finite theorem

**(4″)** *[Huang, folder `envelope/`]. Let F be union-closed with |F ∪ {∅}| ≥ ρ·2^n, where n ≥ 1 is the size of the union of F. Then some element has frequency strictly above 1/2, unless F is a block family.*

The source is dated 27 December 2026, also appeared as Hexagon preprint 2612.10095v1, and calls itself a research draft without independent peer review; its text is signed OpenAI Codex. We read the proof chain and found no error; Section 4 says exactly what was derived and what was computed.

The proof needs the inside of that argument. Let G be an intersection-closed family on a finite set whose first w elements are named 1, …, w, with w ≥ 9. All members have weight 1. For r ≤ w let G_r be the family of members that contain 1, …, r−1 and omit r, with the first r coordinates deleted. Let ↓G_r be the family of all subsets of its members, and τ_r = μ(↓G_r). For y ∈ ↓G_r let x(y) be the smallest member of G_r containing y, let J(y) be the number of y′ with x(y′) = x(y), and let z^r_j be the measure of {y : J(y) ≤ j}. Put b_r = z^r_1. For j outside [r−1] let K^r_j be the set of y, on the coordinates outside [r−1] ∪ {j}, such that [r−1] ∪ y is contained in a member of G that omits j. So K^r_r = ↓G_r. Let t_i be the integral of 1_G(x)(2x_i − 1), and let S_r(a) be a·μ(G_r) plus the sum of these integrals for G_r. Finally let M_i be the measure of the part of G_r with x_i = 1, and

Q_1 = S_1(13/8) − (5/8)(M_2 + M_3), Q_2 = S_2(5/8) − (5/8)M_3, Q_3 = S_3(1), Q_r = S_r(r − 21/8) for r ≥ 4.

The source proves the following facts.

- **(6) Local inequality** *[`multiple/`, (3)]*. Suppose μ(K^r_j) ≥ l for all j > r and, for finitely many v, μ(K^r_j) ≥ l_v for all but the first v of these j. Then for every admissible choice of finitely many coefficients, Q_r ≤ Σ_j (z^r_j − z^r_{j−1})·A_j − Σ_{m,j} d_{mj}·(P_m(z^r_j) − 2z^r_j). Here A_j depends continuously on l and on the constants c(l) and c(l_v), where c(u) is the minimum of 1 and ψ(z)/z over 0 < z ≤ 1 − u; ψ and the P_m are fixed continuous piecewise linear functions; the d_{mj} ≥ 0 have Σ_m d_{mj} ≤ 1/(j(j+1)); and from some index on, A_j is bounded by a constant U ≥ 0 if l and l_v are at least the values used in the certificate. "Admissible" is a finite list of inequalities between the coefficients that involves neither l, l_v nor the z^r_j.
  In the source every nonempty family G_r contains the empty set, because its order is exactly minimal. An approximately minimal order does not guarantee this. The derivations of (6), (7) and (8) do not use it, and they do not use that the columns are different. Both facts enter only in small dimensions and in the equality case.
- **(7) Two downsets** *[`envelope/lines.md`]*. For r ≥ 6, Q_r ≤ ½(τ_r + M(a, τ_r) + M(a−1, b_r)) with a = r − 21/8 and M(q, h) = sup{qz − φ(z) : 0 ≤ z ≤ h}, φ being the edge-isoperimetric profile. If τ_r ≤ 1/3, also Q_r ≤ (a−2)τ_r.
- **(8) Projections** *[`projection/`, (1) and (2)]*. For r < s and d = s − r − 1: z^r_{2^d} ≥ ½τ_r b_s, and b_r ≥ ½τ_r b_s · Π μ(K^r_i), the product over r < i < s.

In the source the last inequality is stated as b_r ≥ ½τ_r^(d+1) b_s, for an order in which μ(K^r_i) ≥ τ_r. The proof there gives the form above: the events used are down-sets, and they enter only through their measures.

- **(9) Certificates.** Let numbers τ_1, …, τ_8 ∈ [0, 1/3] and b_5, b_6, b_7 with b_r ≤ τ_r be given. The source divides the space of these parameters into finitely many closed cells. In each cell and for each r ≤ 8 it names a bound q_r. It proves Q_r ≤ q_r from (6), (7) and (8), when μ(K^s_j) ≥ τ_s for all s and all j outside [s−1]. For the bounds from (6), the space of the (z_j)_{j<K} is divided into finitely many closed regions, each with its own coefficients, and the right side of (6) with U in place of the A_j, j ≥ K, is at most q_r in the region. In every cell

  Σ_{r≤8} q_r/2^r + Σ_{r≥9} (r − 37/8)/(3·2^r) ≤ ρ.

## 2. A version with small errors

In a limit object we can only choose the order up to an error. The next lemma allows for this.

**Lemma 20.** For every w ≥ 9 and θ > 0 there is ε > 0 with the following property. Let G be as above, and suppose

- (H1) τ_r ≤ 1/3 + ε for all r ≤ w;
- (H2) μ(K^r_j) ≥ τ_r − ε for all r ≤ w and all j outside [r−1].

Then Σ_{r≤w} Q_r/2^r ≤ ρ + θ.

*Proof.* Otherwise there is a sequence G^(k) with errors ε_k → 0 for which the sum exceeds ρ + θ. The sizes of the ground sets may grow. After passing to a subsequence, all numbers τ_r and z^r_j, for r ≤ w and j ≥ 1, converge. Denote the limits by a star. Then τ*_r ≤ 1/3 and b*_r ≤ τ*_r, so the limit parameters lie in one of the closed cells of (9). Fix this cell and its bounds q_r.

Let r ≤ 8 and suppose that q_r comes from (6). By (8) and (H2), the limits satisfy the lower bounds on z*_1 and z*_{2^d} that the certificate uses. The upper bounds z*_j ≤ τ*_r and the bound on b*_r hold as well. So (z*_j)_{j<K} lies in one of the finitely many regions. Take the coefficients of this region and apply (6) to G^(k). The lower bounds for the measures of the sets K^r_j in G^(k) are those of the certificate up to an error o(1): by the inclusion K^r_j ⊇ {y : y∖[s−1] ∈ K^s_j} for r < s and j outside [s−1], we have μ(K^r_j) ≥ μ(K^s_j) ≥ τ_s − ε_k, and τ_s ≥ b_s. The function c is continuous. The sum over j ≥ K of the first terms in (6) is at most (U + o(1))(τ_r − z^r_{K−1}). The certificate requires P_m(z) ≥ 2z on the range of z whenever d_{mj} > 0 for some j ≥ K, so the second sum over j ≥ K is at least −o(1). The other terms are finitely many and continuous. Hence lim sup Q_r(G^(k)) is at most the value of the certificate's bound at the limit point, which is at most q_r.

If q_r comes from (7), then lim sup Q_r(G^(k)) ≤ q_r because M(q, h) is continuous in h. The second part of (7) holds up to o(1) if only τ_r ≤ 1/3 + o(1), because φ(z) ≥ 2z on [0, 1/3] and φ is continuous. For the same reason lim sup Q_r(G^(k)) ≤ (r − 37/8)/3 for 9 ≤ r ≤ w. Adding up, the lim sup of the sum is at most ρ, a contradiction. ∎

## 3. The proof for limit objects

By the compactness argument of Section 5 of the README, with (4″) in place of (4), it is enough to show: *a limit object of density p ≥ 1/25 is a block family up to a null set.*

Suppose F is a limit object of density p ≥ 1/25 and not a block family. Let D be the set of complements. It has density p, all t_i ≥ 0, and Σ t_i converges absolutely. By (a) in Section 2 of the README, D is intersection-closed for finite modifications: up to null sets, if S and T are finite and x ∪ S, x ∪ T ∈ D, then x ∪ (S ∩ T) ∈ D. For a finite set A of coordinates let D_A be the section of D at x_i = 1 for all i ∈ A, and for j ∉ A let

K_j^A = {y ∌ j : y ∪ T ∈ D_A for some finite T with j ∉ T},

measured in the cube without A and j. This is the family of complements of U_j(F_{A,∅}).

**Step 1: the order never stops.** For every finite A some j ∉ A has μ(K_j^A) < 1/3. Otherwise, by Proposition 8, F is a union-closed family on finitely many coordinates of density at least 1/25 > ρ with all frequencies at most 1/2, so it is a block family by (4″).

Fix w ≥ 9 and θ > 0. Let ε₀ > 0 be the number from Lemma 20 for w and θ, and put ε = ε₀/2. Choose q_1, …, q_w one after the other. With A_r = {q_1, …, q_r}, let q_r ∉ A_{r−1} be such that κ_r = μ(K_{q_r}^{A_{r−1}}) is less than 1/3 and at most ε above the infimum over all j ∉ A_{r−1}.

**Step 2: finite sections.** Order the coordinates so that q_1, …, q_w come first. Fix the coordinates z beyond the first m, and let D^z be the resulting family on the first m. For almost every z it is intersection-closed. We claim that for every τ > 0, with probability tending to 1 as m → ∞, the family G = D^z satisfies, for all r ≤ w,

- *(i)* |τ_r − κ_r| ≤ τ;
- *(ii)* μ(K^r_j) ≥ κ_r − ε − τ for every j ≤ m outside A_{r−1}.

For a fixed j the sets K^r_j, for all z together, increase with m to K_j^{A_{r−1}}. So their measures converge in probability to μ(K_j^{A_{r−1}}) ≥ κ_r − ε, by reverse martingale convergence. For j = q_r this is (i), and it gives (ii) for any finite number of indices j.

For large j put A = A_{r−1}, and let ↓D_A be the set of y with y ∪ T ∈ D_A for some finite T. The part of ↓D_A on {y_j = 0} contains K_j^A, so its relative measure is at least κ_r − ε for every j ∉ A. As j → ∞ this relative measure tends to μ(↓D_A), because the degree-one Fourier coefficients of an L² function tend to 0. Hence μ(↓D_A) ≥ κ_r − ε. For finite M let ↓_M D_A consist of the y with y ∪ T ∈ D_A for some T among the first M coordinates. Choose M with μ(↓_M D_A) ≥ κ_r − ε − τ/4. If j > M, y ∈ ↓_M D_A and y_j = 0, then the witness y ∪ T also omits j. So for m ≥ M the set K^r_j contains the part of the section of ↓_M D_A on {y_j = 0}. The influences of ↓_M D_A are at most 4^M times those of D_A, hence summable. As in Lemma 6, there is M′ such that with probability close to 1 all j with M′ < j ≤ m satisfy (ii). The finitely many j ≤ M′ were treated above.

**Step 3: adding up.** Consider

T = p + (11/16)(t_{q_2} + t_{q_3}) + Σ t_i, where the sum runs over all i other than q_1, q_2, q_3.

All t_i are ≥ 0, so T ≥ p. Let T(D^z) be the same expression for D^z. Its mean over z tends to T as m → ∞. Split D^z by the first r with x_{q_r} = 0, for r ≤ w. The part r has weight 2^(−r). Its members have the first r − 1 coordinates equal to 1 and the r-th equal to 0, so its contribution to T(D^z) is exactly Q_r/2^r:

- r = 1: the coefficient is 1, and the missing 5/16 of the signs of q_2 and q_3 gives (5/8)μ(G_1) − (5/8)(M_2 + M_3);
- r = 2: the coefficient is 1 − 11/16 = 5/16, and the missing part for q_3 gives (5/16)μ(G_2) − (5/8)M_3;
- r = 3: the coefficient is 1 + 11/16 − 11/16 = 1;
- r ≥ 4: the coefficient is 1 + 11/8 + (r − 4) − 1 = r − 21/8.

In an intersection-closed family on finitely many points the sum of the t_i is at most 1, by (1) for the complements. So the part with x_{q_r} = 1 for all r ≤ w contributes at most 2^(−w)(w + 1). For the same reason T(D^z) ≤ 4 for every z.

Apply Step 2 with τ = ε₀/4. With probability tending to 1 the family D^z satisfies (H1) and (H2) with ε₀ in place of ε, because κ_r < 1/3 and κ_r − ε − τ ≥ τ_r − ε − 2τ = τ_r − ε₀. So p ≤ T ≤ ρ + θ + 2^(−w)(w + 1). The number T depends on w and θ through the choice of the q_r, but p does not. Letting θ → 0 and w → ∞ gives p ≤ ρ < 1/25, a contradiction. ∎

## 4. What was checked, and how

*Derived step by step, by an AI system, with no error found:* the pairing identity and the restoration lemma, the finite tests and their continuation to infinity (`paired/`), the version with two marked directions (`multiple/`), the bound for designated directions (`joint/`), the two projection inequalities (`projection/`), the two-downset estimate and its nine values (`envelope/lines.md`), the recurrence for the exit functions, the hand arguments in dimensions 7 to 10 (`small/`, `multiple/`), and the stopping and equality argument (`boundary/`, `audit/`). Lemma 20 and Section 3 are ours.

*Read again by a second AI session, by hand, with no mathematical error found:* Sections 1 to 3 of this file, and in the source the derivations of (6), (7) and (8). It did not rerun any program or certificate, and it did not check the hand arguments in small dimensions or the stopping and equality argument step by step.

*Computed with our own programs*, which take only the statements of the bounds and the certificates from the source:

- `recheck_25.py` with `recheck_25_leaf.cpp`: the 93 tables of the form (6) that the final sum may use (15,855 regions), in integer arithmetic with outward rounding; the recurrences for the exit functions; the final sum over its own division into cells, which gives exactly ρ; and the corrections for finite n ≥ 10. The source has further auxiliary tables, for sections 2 and 3. They turned out not to be needed for ρ, and we did not re-check them with our program.
- `recheck_25_small.cpp`: the lists of class sizes used in dimensions 7 to 10 (2,714, 259,891 and 161,994,113 lists), in floating point with a safety margin of 10^(−7).

*Only rerun:* the source's own checker `envelope/verify.py`, which passed on all its 19,401 regions. We did not run the Lean files of the source. They cover selected steps and not the whole theorem.

```
git clone https://github.com/shenhuang343/frankl
git -C frankl checkout ea9dbea
g++ -O2 -std=c++17 -o recheck_25_leaf recheck_25_leaf.cpp
python3 recheck_25.py frankl
g++ -O3 -o recheck_25_small recheck_25_small.cpp && ./recheck_25_small
```

This takes about two minutes on four cores and needs Python 3.10 or later and a C++ compiler.

[Another repository](https://github.com/long-mathematics/frankl-union-closed-sets/tree/main/research/frequency/nested-shadows) (Long, December 2026) claims the finite theorem at density 1/20 by a different method. Since 1/20 > ρ, that statement is contained in (4″). We did not read its proof.

By Theorem 4 the statement of Theorem 18 at every fixed density is equivalent to Frankl's conjecture.

## Reference

- [Huang] shenhuang343, [frankl](https://github.com/shenhuang343/frankl/tree/ea9dbea/envelope), folders `envelope/`, `projection/`, `multiple/`, `joint/`, `paired/`, `small/`, `boundary/` and `audit/`, December 2026, at commit ea9dbea. Preprint: [Hexagon 2612.10095v1](https://hexagonmath.org/2612.10095v1).
