# Permitted sets of threshold-linear networks

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** In a threshold-linear network, a set of neurons is *permitted* if it can be co-active at a stable fixed point for some input. If the network is symmetric, the permitted sets form a simplicial complex: the sets s for which the principal submatrix A_s is positive definite, where A = D − W. Curto, Degeratu and Itskov ([arXiv:1212.0031](https://arxiv.org/abs/1212.0031), section 3.4) ask:
1. Does every simplicial complex arise in this way from a symmetric network? If not, what are the obstructions?
2. Does every simplicial complex arise if the network need not be symmetric?
3. They show that the independent sets of a matroid representable over the reals always arise. What about non-representable matroids?

**Answers.** "Realizable" means: arises from a symmetric network.

| question | answer | how it is proved |
|---|---|---|
| 1 | No. The smallest failures have 7 neurons, and the Fano plane is one | exact computation |
| 1, how many | log₂ of the number of realizable complexes on n neurons is (1/2 + o(1)) n³, against at least C(n, ⌊n/2⌋) for all complexes | written proof, using a theorem of Baldi and Vershynin |
| 2 | No, for every n ≥ 15. This is a counting proof without an explicit example. The Fano plane does arise from a nonsymmetric network | written proof; exact computation |
| 3 | Some do and some do not. A **binary** matroid is realizable if and only if it is regular, so for binary matroids nothing new is gained beyond the representable ones. Outside the binary class, the matroids Vámos, non-Pappus and MacLane, which are not representable over the reals, are realizable, and AG(2,3) is not | computer-assisted proof; exact computation |

**Idea.**
- Write a_ij = cos θ_ij after scaling the diagonal to 1. A 3 × 3 matrix is positive definite exactly when four linear inequalities in the angles hold. So conditions on triples become linear once a sign choice is made for each forbidden triple. For the Fano plane this leaves 256 cases, each refuted by one of three small certificates (up to symmetry).
- Realizable complexes are closed under restriction and, by Schur complements, under links. So realizable matroids are closed under minors. By Tutte's theorem the binary case then needs only the Fano matroid and its dual.
- The dual Fano matroid has rank 4, where the conditions are no longer linear. The inverse matrix turns them into conditions on triples plus one condition on the number of negative eigenvalues. That last condition gives extra sign constraints, because negative vectors of a form with one negative eigenvalue lie in a double cone. The resulting linear systems have no solution (`f7dual_proof.md`).

**Computed results.**
- All complexes on at most 6 vertices are realizable. On 4, 5 and 6 vertices there are 20, 180 and 16143 up to isomorphism, with all vertices present. An integer matrix for each is in `cx4.txt`, `cx5.txt` and `cx6.txt`.
- There are 7013320 three-uniform hypergraphs H on 7 points up to isomorphism. For each, consider the complex of all points, all pairs and the triples outside H. It is realizable in every case except the Fano plane.

**Conjecture.** No Steiner triple system (all points, all pairs, and all triples that are not blocks) is realizable. This holds whenever the system contains a subsystem of order 7 or 9. The two systems of order 13 are undecided. For them, a realization whose sign pattern is invariant under a nontrivial automorphism has been ruled out (`sts2.py`, SAT solver with exact certificates).

**What was checked.**
- `verify_sts.py`: the Fano plane and AG(2,3). The final step runs through all 256 and 65536 sign classes and checks an integer certificate in each, without a solver.
- `f7dual_proof.py`: the dual Fano matroid, 11 linear systems. The solvers z3 and cvc5 (`cvc.py`) both report that none has a solution. They do not output a certificate that could be checked separately. A second Claude session re-derived the constraints and wrote its own encoding, with the same result. As a control, the same constraints built for a realizable relative (one line removed) were satisfied by all 121 actual realizations tried.
- `verify_cx.py` and `check_matroids.py`: exact check of every matrix for at most 6 vertices and for the matroids in `matroids.txt`.
- `tri7.cpp` checks each matrix it finds in integer arithmetic. `verify_tri7.py` repeated the check in separate code on a sample of 20029. A second Claude session then re-checked every one of the 7013319 matrices with its own program, and confirmed that they are pairwise non-isomorphic, that the only missing system is the Fano plane, and that the total agrees with a Burnside count.
- `asym.py`: the nonsymmetric realization of the Fano plane, with an exact Hurwitz test on all 127 subsets.
- `counting_theorem.md`: both counting proofs. `count_check.py` tests the construction in the lower bound in exact arithmetic.
- Review status: a second Claude session re-checked the proof for the dual Fano matroid, both counting proofs, the run over all 7013320 systems, the certificates for the Fano plane and AG(2,3), the complexes on at most 6 vertices, and the list of matroids. It found no error. It did not re-check the partial computation on Steiner systems of order 13. No human expert has reviewed any of this.

**Relation to known results.**
- Permitted sets of symmetric networks were introduced by [Hahnloser, Seung and Slotine](https://doi.org/10.1162/089976603321192103) (2003).
- Boege, Selover and Zubkov ([arXiv:2407.17826](https://arxiv.org/abs/2407.17826)) study the signs of all principal minors of a symmetric matrix. That is a finer invariant; this question is not treated there.
- The count of quadratic threshold functions is due to Baldi and Vershynin ([arXiv:1803.10868](https://arxiv.org/abs/1803.10868)).
- A search of arXiv, OpenAlex, Zenodo, MathOverflow and GitHub found no earlier answer to these questions. MathSciNet and zbMATH were not searched.

```
cd problems/Permitted-sets
pip install numpy scipy highspy python-sat z3-solver cvc5
python verify_sts.py fano ag23
python f7dual_proof.py 61
for k in 0 1 2 3 4 5 6 7 8 9; do python f7dual_proof.py 52 $k; done
python verify_cx.py && python check_matroids.py && python count_check.py
g++ -O3 -pthread -o tri7 tri7.cpp && ./tri7 2 && ./tri7 2 0 7013320 1 > left.txt && ./tri7 2 0 2000 1 left.txt
```
