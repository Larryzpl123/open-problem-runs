# The Benjamini–Kalai–Schramm conjecture: a lower bound and two special cases

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** A linear threshold function is f(x) = sgn(w₁x₁ + … + wₙxₙ − b) on {−1, 1}ⁿ. Let W^{≤1}[f] be the sum of the squares of its Fourier coefficients of degree 0 and 1, that is, (E f)² + Σ (E f·xᵢ)². The conjecture is that W^{≤1}[f] ≥ 2/π = 0.6366… for every linear threshold function. It is Conjecture 5.3 in R. O'Donnell, *Analysis of Boolean Functions*, and is often attributed to Benjamini, Kalai and Schramm (*Noise sensitivity of Boolean functions and applications to percolation*, 1999, Remark 3.7). According to Premkrishna's paper cited below, that remark does not mention 2/π: it makes a related conjecture about equal weights, which is false as stated. The value 2/π is the limit for majority on many variables.

**Status (1 January 2027): a full proof of the conjecture has been announced by someone else.** Shrish Premkrishna posted [a proof with a Lean formalization](https://github.com/ShrishPremkrishna/halfspace-two-over-pi), dated 27 December 2026. The results below went online on 30 December 2026 (US Eastern time). The claim is: for every n, all real coefficients, every threshold and either fixed sign on ties, W^{≤1}[f] > 2/π. We read the formal statement, and it is the full conjecture with a strict inequality. We have not rebuilt the Lean proof and have not checked the argument. Its author reports a clean build that uses only the standard axioms of Lean, acceptance by a second checker, and that no person has checked the proof.

**What this page contains.**
1. W^{≤1}[f] ≥ 0.6 for every linear threshold function (computer-assisted).
2. All weights small: W^{≤1}[f] ≥ 2/π + c₀Σωᵢ⁴ when Σωᵢ² = 1, there are no ties, and every |ωᵢ| is below some δ₀ > 0.
3. At most three weights not small: W^{≤1}[f] > 2/π when at most three |ωᵢ| exceed some δ > 0, whatever the size of those three (one step by computer).

Neither of the last two proofs gives a value for δ₀, c₀ or δ.

**How this compares with other work.** None of the three is a new best result.

| Result here | Posted before this page |
|---|---|
| 1. the bound 0.6 | 625/1024 = 0.6103… by L. Eriksson ([ARR-2026-3VQD8RRE3H8E6925](https://airr.science/papers/ARR-2026-3VQD8RRE3H8E6925/), 24 December 2026); [63/100](https://github.com/ShrishPremkrishna/halfspace-weight-63) by Premkrishna (26 December); [1261/2000](https://github.com/nakanoh/fourier-weight-1261-2000) = 0.6305 by the GitHub user nakanoh (27 December); the full proof |
| 2. small weights | a theorem of the same form by Premkrishna ([25 December](https://github.com/ShrishPremkrishna/halfspace-fourier-weight)), then with explicit constants: max\|ωᵢ\| ≤ 1/3000 and gain 10⁻⁷Σωᵢ⁴ ([second paper](https://github.com/ShrishPremkrishna/halfspace-ties)) |
| 3. at most three weights not small | the full proof. The theorems listed in the README files of the earlier papers do not seem to contain this case |

We have not checked the proofs in this table. If the full proof is correct, it implies results 1 and 3 and the bound 2/π in result 2. The gain c₀Σωᵢ⁴ in result 2 is not part of the full theorem, but it is in the two earlier papers listed there. So if these papers are correct, no statement on this page is new. What is left is a set of separate proofs, written before we knew of these papers.

**Earlier bounds.** The bound 1/2 is classical (Khintchine's inequality with Szarek's constant). De, Diakonikolas and Servedio ([arXiv:1207.2229](https://arxiv.org/abs/1207.2229)) proved 1/2 + c for some c > 0. Fang and Wang ([arXiv:2608.27908](https://arxiv.org/abs/2608.27908), version 2) proved 0.55100929.

**Idea.**
- After a standard reduction f = sgn(s) with s = Σ ωᵢxᵢ and Σ ωᵢ² = 1. Haagerup's form of Khintchine's inequality already gives more than 0.6 when all weights are small, because then E|s| is close to √(2/π). So only the largest few weights cause trouble.
- Fix the r largest weights, r ≤ 8, and call the rest of the sum T. Then W^{≤1} is bounded below by the mean of an explicit function of |T|. The law of |T| is not known, but its moments, its cosine transform and some of its absolute moments are under control. Linear programming duality turns these facts into a certificate that is valid for a whole box of weights.
- Around four, six and eight nearly equal weights there are ties that a small tail can break either way. There a short hand proof replaces the certificates.
- A finite tree of boxes covers all weights.

The proof of the general bound is in `proof.md`, the two special cases are in `small_weights.md` and `few_large_weights.md`.

**What was checked.** `verify.py` walks the tree from the root and re-checks all 10424 leaves with interval arithmetic: no failures. The search that produced the tree is separate and need not be trusted. A second AI session went through the proof and the checker, found no error, and compared about 1700 random functions on 3 to 13 variables with the certificates by exact computation. It also checked the two special cases: it found one wrong step in the small-weight proof, since corrected, and no error in the other. No mathematician has checked any of the proofs.

**Limits of this method.** The inequality for E|s| alone gives 0.6023 near nine and 0.6056 near ten equal weights, and the number of boxes grows fast with r. The method does not reach 2/π.

**Correction.** Earlier versions of this page called the conjecture open and gave 0.55100929 as the best known bound. Both were wrong: the search of 31 December 2026 (arXiv, Zenodo, GitHub) had missed the work of Eriksson, Premkrishna and nakanoh.

| File | Content |
|---|---|
| `proof.md` | the proof |
| `verify.py` | the checker |
| `tree_600.json.gz` | the tree of boxes and certificates |
| `results.txt` | output of the checker |
| `search.py`, `repair.py` | the search that produced the tree |
| `small_weights.md` | the case of small weights |
| `few_large_weights.md` | the case of at most three large weights |
| `three_signs.py` | the computer step for three large weights |

```
cd problems/BKS-conjecture
pip install numpy python-flint
python3 verify.py tree_600.json.gz        # under a minute on 4 cores
pip install scipy
python3 three_signs.py 0.7                # a few seconds
```
The search needs `scipy` and `clarabel` as well: `python3 search.py 0.6 tree.json.gz 6000`, then `python3 repair.py 0.6 tree.json.gz`.
