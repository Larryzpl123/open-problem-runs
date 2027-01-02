# CTLN threshold

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question (Liu).** A combinatorial threshold-linear network (CTLN) is a recurrent network whose connection strengths take two values, set by a directed graph and parameters ε, δ. Put q = δ(1−ε)/ε. Let q\*(n) be the supremum of the q > 1 for which some nondegenerate network on n neurons that is not a clique has a linearly stable fixed point with every neuron active. Is q\*(n) = Ω(√n) ([arXiv:2612.00072](https://arxiv.org/abs/2612.00072), Section 5)? Is q\*(n) = Ω(n^α) for some α > 0 ([arXiv:2612.31900](https://arxiv.org/abs/2612.31900), Section 7, Problem 1)?

**Answer: yes to both, first shown by Atala Ríos** ([Zenodo 25727150](https://zenodo.org/records/25727150), 28 December 2026): q\*(n) > 0.089√n − 1.1 for all n. This folder has another proof that q\*(n) ≥ c√n for all large n. It was found independently, before that preprint was known here, and it is checked in Lean. Its constant is far worse.

**Better constants.** `constant_row_sums.pdf` builds on the method of Atala Ríos and improves his bound to q\*(n) > 0.248√n − 1.9 for all n. This lower bound is also checked in Lean. His networks have non-edge matrices with constant row sums, and he showed that such networks satisfy q < √(2n) − 1. The same note improves this to q < √(n+2) − 0.6, and to q ≤ (0.752 + o(1))√n. These upper bounds do not apply to other networks.

**Almost linear growth.** `nlogn_bound.md` proves q\*(n) ≥ n/(214·log₂ n) for all n ≥ 40976, so √n is far from the true order. **This is checked in Lean** (`CTLN.qstar_nlogn`). This rounded form is better than 0.248√n − 1.9 only from n = 1,121,158 on. The sharper form 3M/(64(k−1)) − 1 in the same file is better for all n ≥ 327696. It is known that q\*(n) = o(n), so growth is slower than linear. `upper_bound.md` gives a rate for that upper bound: for every β < 1/2, q\*(n) ≤ n/(ln ln n)^β for all large n. This is a proof by hand and is not in Lean.

**n/log n is not the true order.** `sqrtlog_lower_bound.md` proves that there is a constant c > 0 with q\*(n) ≥ c·n/√(ln n) for all sufficiently large n (1 January 2027). This is a statement about growth only: neither c nor the n from which it holds is computed, so it gives no bound for any particular n. It is a proof by hand, it is not in Lean, and no mathematician has checked it. An earlier proof in the same direction, `better_lower_bound.md` (31 December 2026), gives the weaker growth q\*(n) ≥ n·ln ln n/(160000·ln n) for all sufficiently large n, with an explicit constant; there the Lean bound n/(214·log₂ n) is larger until ln ln n exceeds about 518.

**q\*(n) is linear up to a power of ln ln n.** `lnln2_lower_bound.md` proves that there is a constant c > 0 with q\*(n) ≥ c·n/(ln ln n)² for all sufficiently large n (1 January 2027). `lnln1_lower_bound.md` improves this: for every χ > 0, q\*(n) ≥ n/(ln ln n)^(1+χ) for all sufficiently large n, where "sufficiently large" depends on χ. `lnlnln_lower_bound.md` replaces the small power by a smaller factor: there is a constant c > 0 with q\*(n) ≥ c·n/(ln ln n·ln ln ln n) for all sufficiently large n. `lnln_lower_bound.md` removes that factor too: there is a constant c > 0 with q\*(n) ≥ c·n/ln ln n for all sufficiently large n (2 January 2027). The upper bound above is n/(ln ln n)^β for every β < 1/2, so only the power of ln ln n is open, between 1/2 and 1. Section 8 of `upper_bound.md` settles the order for *robust* networks only, those whose stable fixed point survives every increase of δ by at most exp(−n^(1/100)): there q ≤ C·n/ln ln n, and the networks of `lnln_lower_bound.md` are robust, so the order is exactly n/ln ln n. For q\*(n) itself it stays open. `tuned_parameters.md` shows what a network with q above C·n/ln ln n would have to look like: for a fixed network, δ would have to lie in an exponentially small set and ε/(δ+ε) in a set of relative measure tending to 0. The Perron root of the network would also have to be large, and if s is tuned to one rational number, ε/(δ+ε) has to be tuned at the same time (Theorems 8–10). For ε and δ that are fractions with at most about 0.4·n^(1/13) digits in numerator and denominator the exact order is n/ln ln n (Theorem 11). Whether such a network exists is open. These are again statements about growth only: no constant and no starting point is computed. The four lower bounds use parts of `sqrtlog_lower_bound.md`. All these are proofs by hand, are not in Lean, and have not been checked by a mathematician. `cycles_needed.md` adds another necessary condition: for every γ < 1/18 and large n, a network whose cycles all pass through at most (ln n)^γ neurons has q < n/(ln n)^γ, so if q is near the best known lower bound, no such small set of neurons meets all cycles. This does not change the bounds for q\*(n).

| | bound | source |
|---|---|---|
| lower | tends to infinity | Liu, arXiv:2612.00072 |
| lower | order log n | He, [Zenodo 24798616](https://zenodo.org/records/24798616); also proved in Lean, [trureturing PR 41375](https://github.com/the-omega-institute/trureturing/pull/41375) |
| lower | order (log n)^2 | Liu, arXiv:2612.31900 |
| lower | 0.089√n − 1.1, all n | Atala Ríos, [Zenodo 25727150](https://zenodo.org/records/25727150) |
| lower | c√n, large n | here (Lean) |
| **lower** | **0.248√n − 1.9, all n** | **here** (`constant_row_sums.pdf`; Lean) |
| **lower** | **n/(214·log₂ n), n ≥ 40976** | **here** (`nlogn_bound.md`; Lean) |
| **lower** | **n·ln ln n/(160000·ln n), large n** | **here** (`better_lower_bound.md`; not in Lean) |
| **lower** | **c·n/√(ln n), large n, c > 0 not computed** | **here** (`sqrtlog_lower_bound.md`; not in Lean) |
| **lower** | **c·n/(ln ln n)², large n, c > 0 not computed** | **here** (`lnln2_lower_bound.md`; not in Lean) |
| **lower** | **n/(ln ln n)^(1+χ) for every χ > 0, large n** | **here** (`lnln1_lower_bound.md`; not in Lean) |
| **lower** | **c·n/(ln ln n·ln ln ln n), large n, c > 0 not computed** | **here** (`lnlnln_lower_bound.md`; not in Lean) |
| **lower** | **c·n/ln ln n, large n, c > 0 not computed** | **here** (`lnln_lower_bound.md`; not in Lean) |
| upper | n − 2 | Geneson, [arXiv:2607.21396](https://arxiv.org/abs/2607.21396) |
| upper | o(n) | bigdog69-lab, [Left to Solve PR 387934](https://github.com/lefttosolve2/open-math-agents/pull/387934) (Lean; the pull request was still open on 31 December 2026) |
| **upper** | **n/(ln ln n)^β for every β < 1/2, large n** | **here** (`upper_bound.md`; not in Lean) |

**Idea of the c√n proof.**
- Attach a large clique of identical neurons to a hub. Stability then reduces to one polynomial F having no root with real part ≤ −1/(q+1). The coefficients of F count walks in an acyclic core.
- Start from a rescaled Chebyshev polynomial, whose roots lie on a segment of the imaginary axis, and correct its coefficients to integers one at a time (Fekete–Robinson patching). The roots stay in a thin strip.
- Build a core with exactly those walk counts by writing each count in binary. Every level exists twice, once connected to the hub and once not. Choosing between the two copies sets a digit and changes nothing else in F.
- With about m levels, the core and the clique both have O(m^2) neurons, and q grows like m.

**Idea of the n/log n proof.**
- Take M = 2^(k+1) neurons on a ring. Two trees of blocks, shifted by one step, let every neuron reach almost all the others through 4k block neurons. The eigenvalues that this creates lie on the imaginary axis.
- The number of closed walks forces some damping. Spread it over about 4k to 8k equally spaced hubs, so that no eigenvalue moves left by more than about 21k/M. This is computed exactly, as a wave passing a row of equal scatterers.
- Two small classes of extra neurons, 24 in total, make the fixed point positive. What remains is one polynomial of degree 4, whatever k is.
- The network has between 5M and 10M neurons and q is about 3M/(64k).

**Idea of the n/√(log n) proof.**
- As in the n/log n proof, q is about M/K for M ring neurons and K hubs, and K has to exceed the number of arcs of a ring neuron to the block neurons. A binary tree of blocks needs about log M arcs.
- Here every level l of the tree has its own class of neurons, smaller than the ring by a factor of about the branching number B_l, and the work of level l is done by that class. A level then costs only a bounded number of arcs per ring neuron, even if B_l is large.
- The numbers B_l rise and fall geometrically along L levels, so log M is about L², while K is about L.
- Couplings between the levels are tuned one after the other, so that the eigenvalues of the tree by itself lie on the imaginary axis. The hubs then move them by at most a constant times K/M to the left.

**Idea of the n/(ln ln n)² proof.**
- In the n/√(log n) proof the branching number B_l may grow only by a bounded factor from one level to the next, because the loop that stabilises a level has a gain of at most the ratio of the two class sizes.
- Here this loop runs through a chain of many blocks, and the gain is multiplied at each step. So B_(l+1) can be about B_l^(1+ε), and log log M grows like the number L of levels.
- The chains cost about L arcs per ring neuron and level, so K is about L². Classes that the ring excites are connected to them by links that act on one level only.

**Idea of the exponent 1+χ.**
- A chain may lose only a part 1/L of its strength per level. In the proof above this takes about L arcs per ring neuron and level.
- What a row of the chain matrix loses is its largest negative entry, not the sum of all of them. So one cell can receive the same small negative feedback from many cells at the price of one.
- The cells of a block are arranged in layers, and consecutive layers are completely joined through common neurons. Each cell still has few arcs, but the number of paths grows quickly. This keeps all feedback small, and the loss of a block stays bounded however long the block is.
- So blocks of length about L are enough, a level costs only L^χ arcs, and K is about L^(1+χ).
- `lnlnln_lower_bound.md` uses the same network with other sizes: a level costs a bounded number of arcs on average, and the branching numbers grow more slowly, with the exponent 1+c/ln L from one level to the next. Then L is about ln ln n·ln ln ln n and K is about L.
- The slower growth was needed there only because path counts are integers: rounding them moves the eigenvalues of a long chain too much. `lnln_lower_bound.md` repairs this error inside each chain, with a few extra cells joined by very weak links, each of which allows a finer correction. Then the exponent can be 1+ε with a constant ε, L is about ln ln n, and K is still about L.

**What was checked.**
- `lean/` proves the theorem in Lean 4 with Mathlib. The statement in `Target.lean` is the one registered for this question by [Lean4Human](https://github.com/lean4human/L4H-20261211-221420-8AA8-LiuSquareRootLowerBoundForStabilityThreshold). The only axioms used are `propext`, `Classical.choice` and `Quot.sound`, and Lean's `leanchecker` and the independent checker NanoDa both accept the proof.
- `lean/Ctln/TriMain.lean` proves q\*(n) > 0.248√n − 1.9 for every n (`CTLN.qstar_lower`), with the same three axioms; `leanchecker` accepts it. The file also derives the registered statement from this bound, which shows that both use the same q\*(n). The Lean proof uses the same polynomial and the same kind of graph as the PDF, with two differences: the graph has 30m² + 9m vertices instead of 30m² + 7m + 1, and its walk counts are proved with generating functions instead of a tree. The upper bounds of the note are not in Lean.
- `lean/Ctln/NMain.lean` proves q\*(n) ≥ n/(214·log₂ n) for every n ≥ 40976 (`CTLN.qstar_nlogn`), for the same q\*(n) and with the same three axioms; `leanchecker` accepts it, and NanoDa was not run on it. The network is that of `nlogn_bound.md`. Lean does not use the Python script. `lean/Ctln/NPaper.lean` states the main steps of the written proof as separate theorems.
- `sqrt_lower_bound.pdf` is a written proof of the c√n bound. The first Lean proof (`lean/Solution.lean`) follows the same plan with a simpler core and other constants (c = 10^−12, n ≥ 2·10^17·(10^16 + 1)^2), so it confirms the theorem and not each line of the PDF.
- `ctln_sqrt.py` builds small networks of this kind and checks them in exact arithmetic, for example q = 13.75 at n = 242,731 and q = 18.70 at n = 1,253,303.
- `nlogn_bound.py` proves the computer algebra part of `nlogn_bound.md` in exact arithmetic, independently of Lean. `nlogn_full_matrix_check.py` builds whole networks. In floating point, n = 5136 has a stable fixed point with all neurons active at q just below 5, and n = 10256 at q just below 9.67.
- `better_lower_bound_check.py` builds four small networks of the kind used in `better_lower_bound.md` and compares their eigenvalues with the formulas of the proof. It also checks stability and the positive solution for six parameter sets of the theorem in high-precision arithmetic. The proof does not use it.
- `sqrtlog_lower_bound_check.py` checks the formulas of `sqrtlog_lower_bound.md` on small cases: the 230 non-constant modes of a 0/1 network with 484 neurons, the tuned trees with 9 levels, some solutions of the hub equation, and the class matrix with 6 levels. The proof does not use it. No complete network of that proof has been built, because it would be far too large.
- `lnln2_lower_bound_check.py` checks parts of `lnln2_lower_bound.md` on small cases: the matrices of Lemma 1, the spectrum of a toy with three levels, the ring modes for one choice of sizes, and the links built from 0/1 nodes. The proof does not use it. No complete network of that proof has been built.
- `lnln1_lower_bound_check.py` checks Lemma 1\* of `lnln1_lower_bound.md` on small cases: the largest feedback of one block for growing length, and the characteristic polynomial of the whole matrix with one and two linked blocks. The proof does not use it. No complete network of that proof has been built.
- `lnln_repair_check.py` and `lnln_row_size_check.py` check Lemma R of `lnln_lower_bound.md` on small cases: a plain chain with 20 eigenvalues, where rounding alone loses all of them and 4 to 8 extra cells bring all 20 back, and the size of the correcting entries for two layered blocks. The proof does not use them. No complete network of that proof has been built.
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
- The true order of q\*(n) is open. For large n it lies between c·n/ln ln n and n/(ln ln n)^β, for every β < 1/2. The constant in `lean/Solution.lean` is very poor; the one in `lean/Ctln/TriMain.lean` is 0.248.
- An earlier version of this folder had a bound of order n^(2/3), found on the way. The n/log n bound replaces it.

```
cd problems/CTLN-threshold
python3 small_n.py                                # exact checks of the small networks
python3 constant_row_sums.py                      # needs python-flint
python3 ctln_sqrt.py                              # table of examples
python3 nlogn_bound.py                            # needs sympy
python3 better_lower_bound_check.py               # needs numpy, scipy, mpmath
python3 sqrtlog_lower_bound_check.py             # needs numpy, scipy, mpmath, python-flint
python3 lnln2_lower_bound_check.py               # needs numpy, mpmath, python-flint
python3 lnln1_lower_bound_check.py               # needs mpmath, python-flint
python3 lnln_repair_check.py                     # needs mpmath
python3 lnln_row_size_check.py                   # needs python-flint
cd lean && lake exe cache get && lake build       # checks the proof and prints its axioms
```
