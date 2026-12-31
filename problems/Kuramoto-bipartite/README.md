# Bipartite Kuramoto networks: critical connectivity 3/4

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** Identical Kuramoto oscillators sit on the vertices of a bipartite graph with parts U and V. Every vertex is joined to more than a fraction μ of the *other* part. Which μ guarantees that synchrony is the only stable state?

**Answer.** μ = 3/4, and no smaller number works (computer-assisted proof, [`proof.md`](proof.md)). For any sizes of the two parts: if every vertex is adjacent to more than 3/4 of the other part, the only local minima of −Σ cos(x_i − y_j) are the synchronous states.

For general graphs, where the fraction is taken over all vertices, the critical value is 0.6929… ([arXiv:2612.25900](https://arxiv.org/abs/2612.25900), [arXiv:2612.29420](https://arxiv.org/abs/2612.29420), December 2026). That theorem says nothing about bipartite graphs, where a vertex never sees more than the other part.

**Why 3/4 is sharp.** Put three clusters of U at 0°, 120°, 240° and three clusters of V at 60°, 180°, 300°. Join neighbouring clusters completely and opposite clusters with density κ < 1/4. This hexagon is a strict local minimum, and its degree fraction (2 + κ)/3 can be brought as close to 3/4 as desired.

**Idea of the proof.**
- Describe the state by the missing edges. After turning V by 180°, they form a partial matching (coupling) of the two phase distributions with total mass below 1.
- Force balance and one averaged second-order condition then become a small moment problem. Stability needs Φ ≤ 0 for an explicit quantity Φ, and the task is to show Φ > 0.
- If the mean phase vector of either side is longer than sin 15°, the state is synchronous (short argument). If both vanish, Φ ≥ 0 follows from Cauchy–Schwarz.
- In between, linear combinations of the force-balance equations give lower bounds for Φ. A branch and bound over the three complex moments covers all states except a neighbourhood of the hexagon.
- The hexagon is flat to second order along a two-parameter family, so there the proof expands Φ to fourth order and bounds the error.

**What was checked.**
- `search.py` finds the certificates and `check.cpp` tests every box. `recheck.py` is a second test written in a different form; it also confirms that the boxes leave no gap.
- `test_boxes.py`: random couplings that satisfy force balance, compared with the certificate of the box they fall in.
- `psi_min.cpp`: the fourth-order minimum near the hexagon, in interval arithmetic. `errors.py`, `pointwise.py`, `section3.py`: the remaining one- to three-variable estimates, in floating point.
- The proof is computer-assisted. Only the step near the hexagon (`psi_min.cpp`) uses interval arithmetic; the box checks use floating point with rigorous derivative bounds and a safety margin of 1e-10.
- Not formalized in Lean, and no human expert has reviewed it.

**Relation to known results.**
- Kassabov, Strogatz and Townsend ([arXiv:2105.11406](https://arxiv.org/abs/2105.11406)) proved that 3/4 is enough for general graphs, before the exact value 0.6929… was found. Here 3/4 is the exact value, for a different class of graphs.
- Bipartite Kuramoto models with complete coupling, phase lags and unequal frequencies have been studied as models of excitatory–inhibitory circuits (for example [arXiv:2606.20345](https://arxiv.org/abs/2606.20345)). They do not ask how dense the wiring must be.
- A search of arXiv, Zenodo, GitHub and the web in December 2026 found no earlier statement of the bipartite threshold. The four recent papers on the general threshold do not mention bipartite graphs.

```
pip install numpy scipy highspy
g++ -O2 -DLIB -shared -fPIC -o check.so check.cpp && g++ -O2 -o check check.cpp && g++ -O2 -o psi_min psi_min.cpp
bash run_all.sh && ./check boxes_*.bin && bash recheck_all.sh
for e in 0 1; do ./psi_min 0 $e 17 0 0.035; ./psi_min 1 $e 17 0 0.035; done
python errors.py 0.018 0.001 1.05 && python pointwise.py && python section3.py && python test_boxes.py 1 0.019
```
