# Every spectrum of a cycle, with the strong spectral property

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** Take a cycle on n vertices and all real symmetric n × n matrices whose off-diagonal entries are nonzero exactly on the edges of the cycle. Such a matrix A has the *strong spectral property* (SSP) if X = 0 is the only symmetric matrix that commutes with A and vanishes on the diagonal and on the edges. The SSP allows edges to be added while the eigenvalues stay fixed. Can every spectrum that occurs for the cycle be realized by a matrix with the SSP? And the same question when all edge entries must be negative.

Posed by A. Laikhuram and J. C.-H. Lin, *Inverse eigenvalue problem for discrete Schrödinger operators of a graph*, [arXiv:2506.15430](https://arxiv.org/abs/2506.15430), Section 5. It is also entry SP-31 of [Open Problems in Numerical Linear Algebra](https://github.com/ajt60gaibb/OpenProblemsInNLA), listed as open on 30 December 2026.

**Answer.** Yes to both, for every n ≥ 3. The proof is in `proof.md`.

**What was known.** Which spectra occur is a known result: for negative edge entries it is Ferguson's theorem (*Math. Comp.* 35, 1980). With l₁ ≥ l₂ ≥ … ≥ lₙ and the sign of the product of the edge entries fixed, equalities lᵢ = lᵢ₊₁ are allowed only for even i, or only for odd i. The way the matrices are built is the classical one for periodic Jacobi matrices. Only the SSP is new.

**Idea.**
- Delete one vertex. What remains is a path, with distinct eigenvalues μᵢ. In its eigenbasis the full matrix is a star: a number a₀ joined to each μᵢ by a coupling hᵢ = fᵢ + gᵢ, one part from each side of the deleted vertex, and fᵢgᵢ is fixed by the μ's and the product of the edge entries.
- The numbers a₀, μᵢ, fᵢ can be moved freely without leaving the cycle. A repeated eigenvalue means hᵢ = 0, so gᵢ = −fᵢ. Moving fᵢ then still moves hᵢ, at twice the rate.
- So every entry of the star can be moved independently to first order. This leaves no room for a nonzero X.

**What was checked.** `verify.py` builds the matrix for one example of each allowed pattern of repeated eigenvalues with n = 3 to 7 (46 patterns) and finds only X = 0. It uses 60-digit arithmetic, so it is a numerical check, not an exact one. Its output is in `results.txt`. A second AI session went through the proof, found no error, and tested 70 patterns with n = 3 to 8 with its own program (floating point). No mathematician has checked the proof.

**Search for earlier answers (31 December 2026).** No earlier answer was found on arXiv, GitHub, Zenodo or OpenAlex. preprints.org was covered only through general web search, because its own search page did not filter by the query.

```
pip install mpmath
python3 verify.py
```
