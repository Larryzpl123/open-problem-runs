# Every pair is missed by a power of N, and what is open for pairs

[← Breadth at most 3](README.md) · [Pairs of points missed by few members](pair_tools.md)

**Partial result, 2 January 2027. Frankl's conjecture for breadth at most 3 is still open, and this note does not settle it. No mathematician has checked the proofs.**

This note continues [pair_tools.md](pair_tools.md) and uses its notation.

- **Theorem G (any breadth; by hand, from a published entropy inequality).** In a counterexample with N members every two points are missed together by at least about N^0.618 members, as N grows.
- **What is open** at breadth at most 3, in three forms.
- **Which shortcuts fail**, each with a family that shows it.

## Setting

F is a finite union-closed family of nonempty sets with N members, and f(c) is the number of members containing c. F is a counterexample if f(c) ≤ N/2 for every point c. For two points p and q: T = the members missing both, together with the empty set; A = the members with p and not q; B = the members with q and not p; D = the members with both. Then f(p) + f(q) = N + |D| − (|T| − 1), so |D| ≥ |T| gives Frankl's conjecture for F. The best pair has |T| smallest, and among those |D| largest.

Let g = (1 + √5)/2, so 1/g = g − 1 = 0.618…, and let h(x) = −x log x − (1 − x) log(1 − x). Logarithms are to base 2.

## G. An entropy bound

**Lemma 3 (two union-closed families).** Let X and Y be finite union-closed families with at least two members each. Let αᵢ and βᵢ be the shares of the members of X and of Y that contain the point i. Suppose αᵢ + βᵢ ≤ 1 + ε for every i, where 0 ≤ ε < 1 − 1/g. Then the family X ∨ Y = {x ∪ y : x ∈ X, y ∈ Y} satisfies

|X ∨ Y| ≥ (|X|·|Y|)^((g/2)(1 − 1/g − ε)).

For ε = 0 this gives |X ∨ Y| ≥ min(|X|, |Y|)^(1/g).

*Proof.* Take a uniform in X and b uniform in Y, independent of each other. Write Hᵢ(a) = H(aᵢ | a₁, …, aᵢ₋₁), and the same for b. We use the inequality h(xy) ≥ (g/2)(x h(y) + y h(x)) for x, y in [0, 1] (Chase and Lovett, Corollary 3.2; it rests on a one-variable inequality that Alweiss, Huang and Sellke prove with a computer calculation).

*Step 1* (as in Chase and Lovett, Claim 4.1). Let Pᵢ be the conditional probability, given a₁, …, aᵢ₋₁, that a misses i, and let Qᵢ be the same for b. Pᵢ and Qᵢ are independent, with means 1 − αᵢ and 1 − βᵢ. By the chain rule

H(a ∪ b) ≥ Σᵢ E h(PᵢQᵢ) ≥ (g/2) Σᵢ [(1 − αᵢ) Hᵢ(b) + (1 − βᵢ) Hᵢ(a)].

*Step 2.* Apply this to two independent copies b and b′. The union b ∪ b′ lies in Y, so

H(b) = log |Y| ≥ H(b ∪ b′) ≥ g Σᵢ (1 − βᵢ) Hᵢ(b).

So Σᵢ βᵢ Hᵢ(b) ≥ (1 − 1/g) H(b). In the same way Σᵢ αᵢ Hᵢ(a) ≥ (1 − 1/g) H(a).

*Step 3.* By assumption 1 − αᵢ ≥ βᵢ − ε and 1 − βᵢ ≥ αᵢ − ε. Steps 1 and 2 give

log |X ∨ Y| ≥ H(a ∪ b) ≥ (g/2)(1 − 1/g − ε)(log |X| + log |Y|). ∎

**Theorem G (any breadth).** Let F be a counterexample, p and q two points that are not twins, and M = N/2 − |T| + 1. Suppose M > 1, and put ε = (|T| − 2)/M. If 0 ≤ ε < 1 − 1/g, then

|T| − 1 ≥ |D| ≥ M^(1/g − gε).

*Proof.* As f(p), f(q) ≤ N/2, we have |D| ≤ |T| − 1. The members missing q and the empty set are A and T, so |A| = N + 1 − f(q) − |T| ≥ M, and |B| ≥ M in the same way. Let i be another point. The largest member of F contains i and lies in D, so |Aᵢ| + |Bᵢ| ≤ f(i) − 1 ≤ N/2 − 1. So the shares of i in A and in B add up to at most (N/2 − 1)/M = 1 + ε. For i = p and i = q they add up to 1. All sets a ∪ b are in D. So Lemma 3 with X = A and Y = B gives |D| ≥ M^(g(1 − 1/g − ε)), and g(1 − 1/g − ε) = g − 1 − gε = 1/g − gε. ∎

If |T| is at most N^0.7, then ε tends to 0 as N grows. So in every counterexample every two points are missed together by at least N^(0.618 − o(1)) members. For a counterexample with the fewest members, Theorem E of pair_tools.md adds the bound k, the number of points.

The theorem excludes these values of |T| (the empty set counted):

| N | 100 | 358 | 1000 | 5000 | 10000 | 100000 |
|---|---|---|---|---|---|---|
| \|T\| up to | 6 | 13 | 26 | 81 | 131 | 635 |

**Limit of the method.** Suppose every point has share 0.382 in A and 0.618 in B. Independent coordinates then give a union with share 0.764, and h(0.764)/h(0.382) is about 0.82. So an argument that looks only at the shares of single points and at the entropy cannot reach an exponent above about 0.82.

## What is open at breadth at most 3

Each of these would be enough, or would leave a smaller problem. None is proved.

1. **Target U.** For the best pair some third point s has at least |T| paid members in A^s and B^s together (section C of pair_tools.md). This would settle breadth at most 3. The evidence is numerical: about 100 million steps of climbing searches, and searches in families with a rotation symmetry on 7 to 15 points, found no failure. In the searches aimed directly at U the smallest quotient (paid members)/|T| was 1.2.
2. **Conjecture S.** For the best pair |T|² ≤ N + 1. Together with Theorem G it would settle breadth at most 3 for all N ≥ 2402, and leave the smaller N open. The evidence is numerical: about 35 million steps. The largest quotients |T|²/(N + 1) found are 49/58 (example E2 of pair_tools.md) and 36/46. A weaker bound |T| ≤ N^c with a fixed c < 0.618 would also do for all large N, with another starting point. For large N the conjecture at bounded breadth is already claimed by [Martín Salvador](https://github.com/marcosmartinsalvador/conjecture-proofs) (December 2026, AI-assisted, not checked by us); new would be a moderate explicit starting point.
3. **Case h ≥ 2.** By Theorem F, in a smallest counterexample of breadth at most 3 at least two members of T are not of the form phi(d). Such families exist (example E5), so this case is not empty for general families. We have no argument for it.

*Why 2402.* Let |T|² ≤ N + 1. For N from 2402 to 10000 the program below checks that M^(1/g − gε) ≥ |T| for the largest allowed |T|. For a smaller |T| the left side is larger, so this holds for every |T| ≥ 2, and it contradicts |T| − 1 ≥ |D|. (|T| = 1 is impossible in a counterexample, as D contains the largest member.) For N ≥ 10000 we have M ≥ 0.49N and ε ≤ 0.021, so the exponent is at least 0.58. Then M^0.58 ≥ 0.66·N^0.58 > √(N + 1).

## Shortcuts that fail

The examples E1 to E6 in pair_tools.md already refute several reductions. Here are three more, all about the choice of s in target U. All three families have breadth 3. In all of them other points s work, and some point lies in well over half of the members, so they are not close to a counterexample to Frankl's conjecture.

| Rule for choosing s | Example |
|---|---|
| Take s with the fewest members of D missing s | E7: 61 members, 9 points, \|T\| = 4. The point s is unique and there are 0 paid members |
| Take s with \|A^s\| + \|B^s\| largest | E8: 70 members, 9 points, \|T\| = 6. There are two best pairs; the rule gives 4 and 2 paid members |
| Take s with \|T_s\| largest; then A^s or B^s has at least \|T_s\| paid members | E9: 81 members, 10 points, \|T\| = 6, \|T_s\| = 4. There are 3 + 3 paid members |

In E9 the rule "|T_s| largest" gives exactly |T| paid members. We know no failure of this rule for U, but it has no room left.

```
python3 pair_entropy_check.py        # under 1 second, standard library only
```

The program recomputes E7 to E9 from the definitions, the table and the number 2402. It also tests the two-variable inequality on a grid and Lemma 3 on random small families; these two tests are checks, not proofs.

## Earlier work

- J. Gilmer, [arXiv 2211.09055](https://arxiv.org/abs/2211.09055) (2022): the entropy method for one family.
- R. Alweiss, B. Huang and M. Sellke, [arXiv 2211.11731](https://arxiv.org/abs/2211.11731) (2022): the constant (3 − √5)/2, and a proof, with a computer calculation, of the one-variable inequality behind it.
- Z. Chase and S. Lovett, [arXiv 2211.11689](https://arxiv.org/abs/2211.11689) (2022): the two-variable inequality (Corollary 3.2), and a lower bound for H(A ∪ B) for two independent random sets with different laws (Claim 4.1). Step 1 of Lemma 3 is their argument. Steps 2 and 3 use it a second time inside each family, so that only the sum αᵢ + βᵢ has to be bounded.
- [arXiv 2612.17059](https://arxiv.org/abs/2612.17059) (December 2026) samples the members with and without a fixed point with different weights, inside one family. We read only its abstract.

arXiv, alphaXiv and the web were searched on 2 January 2027 for entropy bounds on X ∨ Y for two different union-closed families and for bounds on the number of members missing a pair. Lemma 3 and Theorem G were not found. The search was short and went by titles and abstracts, so work in other terms may have been missed.
