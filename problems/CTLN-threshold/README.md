# CTLN threshold

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question (Liu).** A combinatorial threshold-linear network (CTLN) is a recurrent network whose connection strengths take two values, set by a directed graph and parameters ε, δ. Put q = δ(1−ε)/ε. Let q\*(n) be the supremum of the q > 1 for which some nondegenerate network on n neurons that is not a clique has a linearly stable fixed point with every neuron active. Is q\*(n) = Ω(√n) ([arXiv:2612.00072](https://arxiv.org/abs/2612.00072), Section 5)? Is q\*(n) = Ω(n^α) for some α > 0 ([arXiv:2612.31900](https://arxiv.org/abs/2612.31900), Section 7, Problem 1)?

**Answer: yes to both, first shown by Atala Ríos** ([Zenodo 25727150](https://zenodo.org/records/25727150), 28 December 2026): q\*(n) > 0.089√n − 1.1 for all n. This folder has another proof that q\*(n) ≥ c√n for all large n. It was found independently, before that preprint was known here, and it is checked in Lean. Its constant is far worse.

**Better constants.** `constant_row_sums.pdf` builds on the method of Atala Ríos and improves his bound to q\*(n) > 0.248√n − 1.9 for all n. This lower bound is also checked in Lean. His networks have non-edge matrices with constant row sums, and he showed that such networks satisfy q < √(2n) − 1. The same note improves this to q < √(n+2) − 0.6, and to q ≤ (0.752 + o(1))√n. These upper bounds do not apply to other networks.

**A larger power of n.** `two_thirds_bound.md` proves q\*(n) ≥ 0.027·n^(2/3) for all n ≥ 760302, so √n is not the true order. In that range it is better than 0.248√n − 1.9; below it, use the √n bound. **This part is not in Lean.** Half of the proof is by hand and half is an exact computer algebra check (`two_thirds_bound.py`). A second run of Claude re-derived the proof and found no error; no mathematician has read it.

| | bound | source |
|---|---|---|
| lower | tends to infinity | Liu, arXiv:2612.00072 |
| lower | order log n | He, [Zenodo 24798616](https://zenodo.org/records/24798616); also proved in Lean, [trureturing PR 41375](https://github.com/the-omega-institute/trureturing/pull/41375) |
| lower | order (log n)^2 | Liu, arXiv:2612.31900 |
| lower | 0.089√n − 1.1, all n | Atala Ríos, [Zenodo 25727150](https://zenodo.org/records/25727150) |
| lower | c√n, large n | here (Lean) |
| **lower** | **0.248√n − 1.9, all n** | **here** (`constant_row_sums.pdf`; Lean) |
| **lower** | **0.027·n^(2/3), n ≥ 760302** | **here** (`two_thirds_bound.md`; not in Lean) |
| upper | n − 2 | Geneson, [arXiv:2607.21396](https://arxiv.org/abs/2607.21396) |
| upper | o(n) | bigdog69-lab, [Left to Solve PR 387934](https://github.com/lefttosolve2/open-math-agents/pull/387934) (Lean) |

**Idea of the c√n proof.**
- Attach a large clique of identical neurons to a hub. Stability then reduces to one polynomial F having no root with real part ≤ −1/(q+1). The coefficients of F count walks in an acyclic core.
- Start from a rescaled Chebyshev polynomial, whose roots lie on a segment of the imaginary axis, and correct its coefficients to integers one at a time (Fekete–Robinson patching). The roots stay in a thin strip.
- Build a core with exactly those walk counts by writing each count in binary. Every level exists twice, once connected to the hub and once not. Choosing between the two copies sets a digit and changes nothing else in F.
- With about m levels, the core and the clique both have O(m^2) neurons, and q grows like m.

**Idea of the n^(2/3) proof.**
- Take 2B³ neurons on a ring. Two trees of blocks, shifted by one step, let every neuron reach almost all the others through about 12B block neurons each. The eigenvalues that this creates lie on the imaginary axis.
- The number of closed walks forces some damping. Spread it over 8B equally spaced hubs, so that no eigenvalue moves left by more than about 10/B². This is computed exactly, as a wave passing a row of equal scatterers.
- Two small classes of extra neurons make the fixed point positive. What remains is one polynomial of degree 5, checked for all B ≥ 50 at once.
- The network has about 6B³ neurons and q is about B²/10.

**What was checked.**
- `lean/` proves the theorem in Lean 4 with Mathlib. The statement in `Target.lean` is the one registered for this question by [Lean4Human](https://github.com/lean4human/L4H-20261211-221420-8AA8-LiuSquareRootLowerBoundForStabilityThreshold). The only axioms used are `propext`, `Classical.choice` and `Quot.sound`, and Lean's `leanchecker` and the independent checker NanoDa both accept the proof.
- `lean/Ctln/TriMain.lean` proves q\*(n) > 0.248√n − 1.9 for every n (`CTLN.qstar_lower`), with the same three axioms; `leanchecker` accepts it. The file also derives the registered statement from this bound, which shows that both use the same q\*(n). The Lean proof uses the same polynomial and the same kind of graph as the PDF, with two differences: the graph has 30m² + 9m vertices instead of 30m² + 7m + 1, and its walk counts are proved with generating functions instead of a tree. The upper bounds of the note are not in Lean.
- `sqrt_lower_bound.pdf` is a written proof of the c√n bound. The first Lean proof (`lean/Solution.lean`) follows the same plan with a simpler core and other constants (c = 10^−12, n ≥ 2·10^17·(10^16 + 1)^2), so it confirms the theorem and not each line of the PDF.
- `ctln_sqrt.py` builds small networks of this kind and checks them in exact arithmetic, for example q = 13.75 at n = 242,731 and q = 18.70 at n = 1,253,303.
- `two_thirds_bound.py` proves the computer algebra part of the n^(2/3) bound, in exact arithmetic, for every even B ≥ 50 and every n in between. The network was also built in full for B = 4, 6 and 8, where all row sums and the hand-proved eigenvalue bound were confirmed in floating point. Those sizes are too small for the theorem itself; no network large enough for it was built.
- `constant_row_sums.py` checks the graphs behind the better constant for small sizes and proves two inequalities of the note with interval arithmetic. One of them is used for the lower bound, and Lean proves what is needed there without this program. The proof of the upper bounds is written by hand and is not formalized.

**Small networks.** `small_n.py` lists small networks found by computer and checks each one in exact arithmetic. All are lower bounds for q\*(n); most come from a random search and can probably be improved.

| n | here | before |
|---:|---:|---:|
| 7 | 1.3247 | 1.274 (Liu); just above 1.274 (Jung, [Zenodo 25775408](https://zenodo.org/records/25775408)) |
| 8 | 1.709 | 1.324 (Liu, Jung) |
| 10 | 1.783 | 1.562 (Liu) |
| 14 | 2.776 | 2.07 (Liu) |
| 32 | 3.932 | 2.362 (Liu) |
| 107 | 5.920 | 2.6 (Liu) |
| 800 | 9.011 | 6 at n = 5,886 (Liu) |

From about n = 1,500 on, the explicit graphs of `constant_row_sums.pdf` are better than the search: q ≥ 9.77 at n = 1,520 and q ≥ 12.50 at n = 2,494.

For n = 7 the search was exhaustive in the limit ε → 0. There the supremum of q is the plastic number 1.32471…, the real root of x^3 = x + 1, and five graphs reach it. So q\*(7) ≥ 1.32471…, which answers no to Jung's question whether the value just above 1.274 is optimal for seven neurons. The enumeration used floating-point arithmetic in two separate programs. It does not prove that q\*(7) equals the plastic number: larger ε was only sampled, at seven values of ε with q = 1.325, and nothing was found there.

**Caveats.**
- None of the proofs here has been checked by a human mathematician.
- The square-root order is not new. An earlier version of this README said that no earlier polynomial lower bound had been found; the search had missed the preprint of Atala Ríos.
- The true order of q\*(n) is open. It is at least n^(2/3) and at most o(n). The constant in `lean/Solution.lean` is very poor; the one in `lean/Ctln/TriMain.lean` is 0.248.

```
cd problems/CTLN-threshold
python3 small_n.py                                # exact checks of the small networks
python3 constant_row_sums.py                      # needs python-flint
python3 ctln_sqrt.py                              # table of examples
python3 two_thirds_bound.py                       # needs sympy
cd lean && lake exe cache get && lake build       # checks the proof and prints its axioms
```
