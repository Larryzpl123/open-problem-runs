# A lower bound for the Benjamini–Kalai–Schramm conjecture

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** A linear threshold function is f(x) = sgn(w₁x₁ + … + wₙxₙ − b) on {−1, 1}ⁿ. Let W^{≤1}[f] be the sum of the squares of its Fourier coefficients of degree 0 and 1, that is, (E f)² + Σ (E f·xᵢ)². Benjamini, Kalai and Schramm conjectured (*Noise sensitivity of Boolean functions and applications to percolation*, 1999, Remark 3.7) that W^{≤1}[f] ≥ 2/π = 0.6366… for every linear threshold function. It is also Conjecture 5.3 in R. O'Donnell, *Analysis of Boolean Functions*. The value 2/π is the limit for majority on many variables.

**Result.** W^{≤1}[f] ≥ 0.6 for every linear threshold function (computer-assisted). Two special cases are proved with the full constant 2/π:
- all weights small: W^{≤1}[f] ≥ 2/π + c₀Σωᵢ⁴ when Σωᵢ² = 1 and every |ωᵢ| is below some δ₀ > 0;
- at most three weights not small: W^{≤1}[f] > 2/π when at most three |ωᵢ| exceed some δ > 0, whatever the size of those three (one step by computer).

Neither proof gives a value for δ₀, c₀ or δ. **The conjecture itself stays open.**

**What was known.** The bound 1/2 is classical (Khintchine's inequality with Szarek's constant). De, Diakonikolas and Servedio ([arXiv:1207.2229](https://arxiv.org/abs/1207.2229)) proved 1/2 + c for some c > 0. The best explicit value found in the search is 0.55100929, by Fang and Wang ([arXiv:2608.27908](https://arxiv.org/abs/2608.27908), version 2).

**Idea.**
- After a standard reduction f = sgn(s) with s = Σ ωᵢxᵢ and Σ ωᵢ² = 1. Haagerup's form of Khintchine's inequality already gives more than 0.6 when all weights are small, because then E|s| is close to √(2/π). So only the largest few weights cause trouble.
- Fix the r largest weights, r ≤ 8, and call the rest of the sum T. Then W^{≤1} is bounded below by the mean of an explicit function of |T|. The law of |T| is not known, but its moments, its cosine transform and some of its absolute moments are under control. Linear programming duality turns these facts into a certificate that is valid for a whole box of weights.
- Around four, six and eight nearly equal weights there are ties that a small tail can break either way. There a short hand proof replaces the certificates.
- A finite tree of boxes covers all weights.

The proof of the general bound is in `proof.md`, the two special cases are in `small_weights.md` and `few_large_weights.md`.

**What was checked.** `verify.py` walks the tree from the root and re-checks all 10424 leaves with interval arithmetic: no failures. The search that produced the tree is separate and need not be trusted. A second AI session went through the proof and the checker, found no error, and compared about 1700 random functions on 3 to 13 variables with the certificates by exact computation. It also checked the two special cases: it found one wrong step in the small-weight proof, since corrected, and no error in the other. No mathematician has checked any of the proofs.

**Limits.** The inequality for E|s| alone gives 0.6023 near nine and 0.6056 near ten equal weights, and the number of boxes grows fast with r. The method does not reach 2/π.

**Search for earlier answers (31 December 2026).** arXiv, Zenodo and GitHub were searched, and nothing better than 0.55100929 was found. preprints.org was covered only through general web search. A formal-proof project on GitHub ([lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents)) lists the conjecture as open; at that date the proof found there covered only a normalisation of the weights.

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
