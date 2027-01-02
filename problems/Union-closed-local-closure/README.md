# Union-closed families: closure only for members that are close to each other

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

Frankl's union-closed sets conjecture says that a finite family of sets that contains X ∪ Y whenever it contains X and Y, and has a nonempty member, has a point in at least half of its members. Many elementary arguments use only unions of members that differ in few points: local moves, neighbourhoods of a member, or sections with few free points. This page determines, up to a factor tending to 1, how much such arguments can give.

**Status.** Both directions are proved by hand below. No mathematician has checked the proof. This is not progress on Frankl's conjecture itself.

## Statement

A family F of subsets of [n] is *d-local* if X ∪ Y ∈ F for all X, Y ∈ F with |X △ Y| ≤ d. Equivalently, whenever all but d points are fixed in any way, what is left is union-closed. An n-local family is a union-closed family.

For 0 < a < 1 let f(a) be the supremum of all p such that every d-local family on n points with d ≥ a·n and with enough members (more than a number depending on a and p) has a point in at least a share p of its members.

**Theorem.** f(a) = (1 + o(1))·a/2 as a → 0. In addition f(a) ≥ 0.618·a/(2 + 1.619·a) for every a.

So an argument that uses only unions of members at distance at most d cannot give a better constant than about d/(2n), and nothing at all when d = o(n). It makes no difference if the argument also uses that the family has one maximal member and is connected by steps of one point.

## Upper bound: an example

Let h ≥ 2, n = h·r, and split [n] into blocks R_1, …, R_h of r points, indices modulo h. F consists of

1. all subsets of a single block with at least r/2 points;
2. for each j, a chain from R_j up to [n] that adds the blocks R_{j−1}, R_{j−2}, …, R_{j+1} in this order, one point at a time.

**F is (r − 1)-local.** Take two members.
- Two sets of type 1 in the same block: the union is of type 1. In different blocks: their distance is at least r.
- S of type 1 in R_j and T in chain j: S ⊆ T, so the union is T. If T is in another chain l, then T contains R_l and S misses it: distance at least r.
- Two members of one chain: one contains the other.
- T_j in chain j and T_l in chain l, j ≠ l. Let P_j, P_l be the sets of missing points. P_j starts with points of R_{j+1}, continues with R_{j+2}, and so on, and never contains a point of R_j. If |P_j| and |P_l| are both smaller than r, then P_j ⊂ R_{j+1} and P_l ⊂ R_{l+1} are disjoint and the union is [n]. Otherwise let |P_j| ≥ r, so P_j contains R_{j+1}. If l = j + 1, P_l contains no point of R_{j+1}. If l ≠ j + 1, P_l contains a point of R_{j+1} only if it contains all of R_j, which P_j misses. In every case |P_j △ P_l| ≥ r.

**F is connected by steps of one point**, and [n] is its only maximal member: in a block every set of type 1 grows to R_j, and the chain goes on to [n].

**Frequencies.** The chains have fewer than h·n members, each block has at least 2^(r−1) sets of type 1. For fixed h and r → ∞ every point has frequency at most (1 + o(1))/(2h), while (r − 1)/n → 1/h. For given a < 1/2 take the largest integer h with 1/h > a. Then h ≥ 1/a − 1 and f(a) ≤ 1/(2h) ≤ a/(2(1 − a)).

`local_family.py h r k` builds F and checks that it is connected and k-local, over all pairs. For h = 4, r = 10: 40 points, 2,669 members, 9-local, not 10-local, largest frequency 0.176.

## Lower bound: entropy

Entropies are natural; h(x) is the binary entropy function. Let every point have frequency at most p, let X, Y be independent uniform members, N = |F|, U = X ∪ Y, and δ = P(|X △ Y| > d). The expectation of |X △ Y| is Σ 2p_i(1 − p_i) ≤ 2pn, so Markov's inequality gives δ ≤ 2p/a.

1. If |X △ Y| ≤ d then U ∈ F. Adding the indicator of this event to U gives H(U) ≤ ln 2 + (1 − δ) ln N + δ·2 ln N.
2. By the chain rule H(U) ≥ Σ_i E h(x + y − xy), where x, y are the conditional probabilities of point i given the two pasts. They are independent with the same law and mean at most p, and Σ_i E h(x) = ln N.
   - For every p: the inequality of Alweiss, Huang and Sellke, h(x + y − xy) ≥ ((1 − x)h(y) + (1 − y)h(x))/(2φ) with φ = (√5 − 1)/2, gives H(U) ≥ ((1 − p)/φ) ln N.
   - For p → 0: H(U) ≥ (2 − o(1)) ln N. Put t = √p, so P(y > t) ≤ t. If x, y ≤ t, then h(x + y − xy) ≥ (1 − o(1))(h(x) + h(y)), since h(s) = (1 + o(1)) s ln(1/s) and h(x) + h(y) ≤ 2h((x + y)/2). If y ≤ t < x, then x + y − xy = (1 − y)x + y·1 and concavity gives h(x + y − xy) ≥ (1 − t)h(x). Adding the cases gives at least 2(1 − o(1))·P(y ≤ t)·E h(x).
3. Together: for N → ∞, 2 − o(1) ≤ 1 + δ ≤ 1 + 2p/a as p → 0, so p ≥ (1 − o(1))a/2. If p does not tend to 0 along a sequence a → 0, this is trivially true. The first inequality gives (1 − p)/φ ≤ 1 + 2p/a, that is p ≥ (1/φ − 1)·a/(2 + a/φ), with 1/φ = 1.6180….

## What is not known

The value of f(a) for a given a > 0. For a close to 1 the statement is not simply "a/2": the family {∅, A, B} with A, B complementary and nonempty is (n − 1)-local with largest frequency 1/3, but it has only three members.

## Earlier work

- The same notion with bounded distance: SauersML/group-approximation (GitHub, `research/frankl-local-union-closure-barrier.md` and `research/frankl-local-closure-density-bounds.md`, December 2026). There: families closed under unions up to a fixed distance R need not have a point in half of the members, even if they fill a fixed share of the cube.
- Chase and Lovett, *Approximate union closed conjecture*, arXiv:2211.11689: closure for almost all pairs; the constant becomes (3 − √5)/2. Typical pairs are far apart; here only the close pairs count.
- Gilmer, arXiv:2211.09055 (the entropy method); Alweiss, Huang, Sellke, arXiv:2211.11731 (the inequality in step 2).
- Searched on 2 January 2027: GitHub code search and alphaXiv. The linear scale and the constant a/2 were not found.

## Files

| File | Purpose |
|---|---|
| `local_family.py` | builds the example and checks it (integers only) |
