# Local maxima on the cube

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** A strict local maximum of f on {0,1}^n is a point where every single bit flip lowers f. Holzman conjectured, and Spink proved ([arXiv:1310.1570](https://arxiv.org/abs/1310.1570)), that a real polynomial of degree 2 has at most C(n, ⌊n/2⌋) of them. These points are the stable states of a classical Hopfield network, and in biology they are the peaks of a fitness landscape with pairwise epistasis. What is the bound for degree d (d-body interactions, or epistasis of order up to d)? What if the maxima must be far apart, or must survive several flips? No earlier source that asks for bounds of this kind was found, so this extends a solved problem and is not a listed open problem.

**Results.** Here "order" means up to a constant factor.

| maxima counted | largest number | upper bound | attained |
|---|---|---|---|
| all, degree d with 2 ≤ d ≤ n | order min(d/√n, 1) · 2^n | Lean | Lean |
| pairwise distance ≥ 2ρ+1, fixed degree ≥ 2 | order 2^n/n^(ρ+1/2) | Lean | Lean, already for degree 2 |
| surviving any ≤ k flips, fixed degree ≥ 2 | order 2^n/n^(⌊k/2⌋+1/2) | Lean | Lean, already for degree 2 |

- The second upper bound also holds for fixed points of networks with asymmetric couplings, provided that each input is a polynomial of bounded degree and no neuron acts on itself.
- Sphere packing alone gives the order 2^n/n^ρ, which Hamming codes reach for ρ = 1. So a network of any fixed interaction order stays a factor √n below a perfect code. With no limit on the order there is no such loss: any code with minimum distance ≥ 2 is the set of strict local maxima of its own indicator function.
- For Boolean networks in which F_i does not depend on x_i, the proportion of x with F(x) = x or F(x) = ¬x is at most (1/n²) Σ (I(F_i) + 1), where I is the total influence (Lean).

**Idea.**
- Let h_i(x) = ±1 say whether x is the upper end of its edge in direction i. A short averaging argument gives E[(Σ h_i)²] ≤ Σ I(h_i). At a maximum Σ h_i = n, so few points can be maxima if the influences are small.
- For degree d, h_i is a coordinate times the sign of a polynomial of degree d − 1. Its influence is at most 8(d−1)√n + 1 by the recent theorem on the Gotsman–Linial problem.
- For separated maxima, flip about dρ random coordinates. Either some intermediate point is in a small exceptional set, or the inputs of most neurons keep their sign all the way, and then the end point is in a small set too. Separation limits how many maxima can lead to the same point.
- The lower bound for degree d uses −∏(|x| − c_j)² with levels c_j that are not adjacent. For separated maxima it uses −(a·x − c)² with integer weights a built from power sums modulo a prime.

**Exact values.** Largest number of strict local maxima. The column d = 2 agrees with Spink's theorem.

| n | d = 2 | d = 3 | d = 4 | d = 5 | d = 6 |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 4 | | | |
| 4 | 6 | 7 | 8 | | |
| 5 | 10 | 13 | 15 | 16 | |
| 6 | 20 | 25 | 30 | 31 | 32 |

Lower bounds for degree 3, found by a heuristic search and checked in exact arithmetic (`cubics.py`):

| n | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|
| maxima found | 45 | 84 | 151 | 280 | 524 | 995 | 1851 |
| C(n, ⌊n/2⌋) | 35 | 70 | 126 | 252 | 462 | 924 | 1716 |

**Conjecture.** Among functions of degree 2, the largest number of points that beat everything within distance r is reached by a function −(a·x − c)². For r = 1 this is Spink's theorem. For r = 2 it says that the maximum is the middle coefficient of (1+q)(1+q²)⋯(1+q^n), which would extend a theorem of Stanley from linear to quadratic functions. It is easy to prove when 3(r+1) > 2n. Exact values, all equal to the best level set found:

| r | n = 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 3 | 5 | 8 | 14 |
| 3 | 2 | 2 | 3 | 5 | 8 |
| 4 | 1 | 2 | 2 | 2 | 3 |

**What was checked.**
- `lean/` proves the statements marked Lean above in Lean 4 with Mathlib. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.
- `proof.md` has written proofs of everything, and says which parts are not in Lean.
- `tables.py` and `classify.py` compute the exact values. Each set they accept is confirmed with integer coefficients, and each set they reject with an exact rational certificate. For `tables.py`, the last step (no larger set exists) also relies on the SAT solver CaDiCaL.

**Relation to known results.**
- The influence bound 8m√n for signs of polynomials of degree m is due to OpenAI ([preprint, 25 September 2026](https://github.com/openai/math/tree/main/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026)). Better constants, also checked in Lean, are due to [Lebedev](https://github.com/NLebedev/ptf-sensitivity) and, for fixed degree, [Premkrishna](https://github.com/ShrishPremkrishna/ptf-sharp-constant). The proof of 8m√n in `lean/` follows the OpenAI preprint and is only there to make the project self-contained.
- O'Donnell's problem list ([arXiv:1204.6447](https://arxiv.org/abs/1204.6447)) already links Holzman's conjecture with the Gotsman–Linial problem.
- Crona and Luo ([arXiv:1708.02063](https://arxiv.org/abs/1708.02063)) study peaks and the order of epistasis for up to four loci. Their results already contain the exact values above for n ≤ 4. They list as open whether C(n, ⌊n/2⌋) is exact for pairwise epistasis; Spink's theorem answers this (yes).
- The closest earlier result to the separated case is Gunby, He, Narayanan and Spiro, *Antichain codes* ([arXiv:2212.08406](https://arxiv.org/abs/2212.08406)): an antichain with pairwise distance ≥ 2ρ+1 has at most O(2^n/n^(ρ+1/2)) elements. The bound has the same form, but neither statement contains the other.
- A search of the web, alphaXiv, OpenAlex and GitHub found no earlier statement of the results in the table for d ≥ 3 or for separated maxima, of the bound for Boolean networks, or of the conjecture. MathSciNet and zbMATH were not searched. The proofs for all maxima and for Boolean networks are short, so they may be known to experts.

**Caveats.**
- No human mathematician has checked the proofs.
- The constants for separated maxima are extremely large, so those bounds say nothing for small n.
- The sharp constant for maxima alone is open for d ≥ 3; `proof.md` has a conjecture.

```
cd problems/Cube-local-maxima
pip install numpy scipy python-sat pynauty
python3 tables.py all              # exact values for n ≤ 6 (output: tables.txt)
python3 classify.py 8 15 2         # n = 8, r = 2: 15 points are impossible (output: classify.txt)
python3 cubics.py                  # exact check of the degree 3 examples
python3 levels.py                  # exact check of the level sets
cd lean && lake exe cache get && lake build && lake env lean Axioms.lean
```
