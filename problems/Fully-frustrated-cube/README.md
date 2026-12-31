# The frustration index of the fully frustrated cube

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** Give the edges of the n-dimensional cube signs so that every square has an odd number of negative edges. Let F_n be the smallest possible number of negative edges. L. Wang ([arXiv:2611.14906](https://arxiv.org/abs/2611.14906), November 2026) proved that

(n − √n)·2^{n−2} ≤ F_n ≤ (n − √n + C/√n)·2^{n−2}

for some absolute constant C. The case n = 2 forces C ≥ 2 − √2 = 0.5857…, and the paper says "Whether C = 2 − √2 suffices remains open."

**Status: partly answered.** C = 2 − √2 is enough for every n ≤ 2000 and for every sufficiently large n. How large is not known, so the values of n in between are open here. A computation meant to cover them is not finished, and nothing is claimed about them.

**Results.** Write F_n = (n − √n + L(n)/√n)·2^{n−2}. The question is whether L(n) ≤ 2 − √2 for all n.

| range | result | status |
|---|---|---|
| odd n → ∞ | limsup L(n) = 1/2 | written proof |
| even n → ∞ | 1/2 ≤ limsup L(n) ≤ 5/9 | written proof |
| 2 ≤ n ≤ 2000 | L(n) ≤ 2 − √2, with equality at n = 2 | one exact certificate for each n |
| n > 2000, below the threshold of the proof | open | |

The lower bound 1/2 comes from Wang's exact values at n = r² + 1.

**Idea.**
- Wang's lifting theorem turns the problem into one about vectors. Call a unit vector û perfect if the signed cube with edge weights û has a ±1-valued eigenfunction with eigenvalue 1. If w is an integer vector with |w|² = n and the gcd of its entries is a power of two, then F_n ≤ (n − w·û)·2^{n−2}. So we want w to be almost parallel to û.
- New perfect vectors come from old ones by a refinement: (a, b) becomes (a − c, b + c, c, …, c) with 2^{j+1} − 2 copies of c = (a − b)/2^j. This lemma is due to Kesidis; the case j = 1 is Wang's.
- Start from t·û with t the even number near √n, or from a vector close to it, and add 1 to one or two coordinates. The norm must come out as exactly n, which prescribes the values of those coordinates. The loss depends only on n − (w·û)², which is at most 1 for odd n and 10/9 for even n, up to small errors.
- A coordinate with a prescribed value is made by moving one coordinate towards another in steps of different sizes, with small corrections to keep everything integral.

**What was checked.**
- `proof.md` has the full written proof. It uses Wang's lifting theorem and exact values, and has its own proof of the refinement lemma.
- `verify.py` checks all 1999 certificates in `certificates.txt` with integer arithmetic only. The search program `search.cpp` that found them does not have to be trusted.
- `construct.py` and `edges.py` carry out the constructions of the proof for random n near 10³⁰ and 10⁴⁰ and check the result exactly. They are tests of the proof, not part of it.

**Relation to known results.**
- C. Kesidis, [10.5281/zenodo.25663124](https://doi.org/10.5281/zenodo.25663124) (December 2026), has the refinement lemma and uses it to find F_n exactly in further families of dimensions. That note does not discuss the constant C. Two related notes by the same author give F_n at n = r² ± r + 1 for even r ([10.5281/zenodo.25609712](https://doi.org/10.5281/zenodo.25609712)) and a better bound for n = 25 ([10.5281/zenodo.25663140](https://doi.org/10.5281/zenodo.25663140)).
- R. Kawane, [10.5281/zenodo.24921591](https://doi.org/10.5281/zenodo.24921591), improves the upper bounds for F_n in dimensions from 12 to 35.
- Searches on 31 December 2026 of arXiv, OpenAlex (which includes Zenodo), preprints.org, GitHub (code, issues and pull requests) and the web found no answer to the question about C = 2 − √2. Zenodo's own search was not available that day. MathSciNet and zbMATH were not searched.

**Caveats.**
- No human mathematician has checked the proof.
- The proof gives no usable value for "sufficiently large".
- Whether limsup L(n) for even n is 1/2 or larger is not decided.

```
cd problems/Fully-frustrated-cube
python3 verify.py                          # all n from 2 to 2000, under a second
python3 construct.py 30 200                # the construction for 200 random n near 10^30, about 20 seconds
python3 edges.py 20                        # the ends of the ranges
g++ -O3 -std=c++17 -o search search.cpp
./search 12 2 40 20 1 8000 test 0.58575    # certificates for n = 2 to 40, written to cert_test.txt
```
