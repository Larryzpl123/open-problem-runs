# CTLN threshold

[← All problems](../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question (Liu).** A combinatorial threshold-linear network (CTLN) is a recurrent network whose connection strengths take two values, set by a directed graph and parameters ε, δ. Put q = δ(1−ε)/ε. Let q\*(n) be the supremum of the q > 1 for which some nondegenerate network on n neurons that is not a clique has a linearly stable fixed point with every neuron active. Is q\*(n) = Ω(√n) ([arXiv:2612.00072](https://arxiv.org/abs/2612.00072), Section 5)? Is q\*(n) = Ω(n^α) for some α > 0 ([arXiv:2612.31900](https://arxiv.org/abs/2612.31900), Section 7, Problem 1)?

**Answer: yes to both, first shown by Atala Ríos** ([Zenodo 25727150](https://zenodo.org/records/25727150), 28 December 2026): q\*(n) > 0.089√n − 1.1 for all n. This folder has another proof that q\*(n) ≥ c√n for all large n. It was found independently, before that preprint was known here, and it is checked in Lean. Its constant is far worse.

| | bound | source |
|---|---|---|
| lower | tends to infinity | Liu, arXiv:2612.00072 |
| lower | order log n | He, [Zenodo 24798616](https://zenodo.org/records/24798616); also proved in Lean, [trureturing PR 41375](https://github.com/the-omega-institute/trureturing/pull/41375) |
| lower | order (log n)^2 | Liu, arXiv:2612.31900 |
| lower | 0.089√n − 1.1, all n | Atala Ríos, [Zenodo 25727150](https://zenodo.org/records/25727150) |
| lower | c√n, large n | here (Lean) |
| upper | n − 2 | Geneson, [arXiv:2607.21396](https://arxiv.org/abs/2607.21396) |
| upper | o(n) | bigdog69-lab, [Left to Solve PR 387934](https://github.com/lefttosolve2/open-math-agents/pull/387934) (Lean) |

**Idea.**
- Attach a large clique of identical neurons to a hub. Stability then reduces to one polynomial F having no root with real part ≤ −1/(q+1). The coefficients of F count walks in an acyclic core.
- Start from a rescaled Chebyshev polynomial, whose roots lie on a segment of the imaginary axis, and correct its coefficients to integers one at a time (Fekete–Robinson patching). The roots stay in a thin strip.
- Build a core with exactly those walk counts by writing each count in binary. Every level exists twice, once connected to the hub and once not. Choosing between the two copies sets a digit and changes nothing else in F.
- With about m levels, the core and the clique both have O(m^2) neurons, and q grows like m.

**What was checked.**
- `lean/` proves the theorem in Lean 4 with Mathlib. The statement in `Target.lean` is the one registered for this question by [Lean4Human](https://github.com/lean4human/L4H-20261211-221420-8AA8-LiuSquareRootLowerBoundForStabilityThreshold). The only axioms used are `propext`, `Classical.choice` and `Quot.sound`, and Lean's `leanchecker` and the independent checker NanoDa both accept the proof.
- `sqrt_lower_bound.pdf` is a written proof. The Lean proof follows the same plan with a simpler core and other constants (c = 10^−12, n ≥ 2·10^17·(10^16 + 1)^2), so it confirms the theorem and not each line of the PDF.
- `ctln_sqrt.py` builds small networks of this kind and checks them in exact arithmetic, for example q = 13.75 at n = 242,731 and q = 18.70 at n = 1,253,303.
- For small n, Liu's examples are better (q = 6 at n = 5,886).

**Caveats.**
- The proof has not yet been checked by a human mathematician.
- The result is not new. An earlier version of this README said that no earlier polynomial lower bound had been found; the search had missed the preprint of Atala Ríos.
- Whether √n is the true order is open. The constants here are very poor: at n = 242,731 the bound of Atala Ríos already gives q > 42.

```
cd CTLN-threshold
python3 ctln_sqrt.py                              # table of examples
cd lean && lake exe cache get && lake build       # checks the proof and prints its axioms
```
