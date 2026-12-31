# Stable states of sparse threshold networks

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** A threshold network has n neurons x_v ∈ {0,1}. Neuron v is active exactly when Σ w_{vu}x_u > θ_v, where the sum runs over the neurons u that send output to v, and no neuron acts on itself. Weights and thresholds are arbitrary real numbers, and w_{uv} may differ from w_{vu}. With all connections allowed, a network can have C(n, ⌊n/2⌋) stable states and no more ([Spink](https://arxiv.org/abs/1310.1570)). How many are possible in a sparse network, for example if each neuron sends output to at most d others? No earlier source that asks this was found, so it is not a listed open problem.

**Results.**

| condition | largest number of stable states | status |
|---|---|---|
| at most nd connections in total, d → ∞ | 2^{n(1 − (1/2 + o(1))·log₂(d)/d)} | upper and lower bound in Lean |
| neuron v has o_v outputs | at most 2^{n − Σ_v (1/2 − ε)·log₂(m_v)/m_v} with m_v = max(o_v, K), K depending on ε only | Lean |
| at most d outputs per neuron, any d ≥ 2 | at most 2^{n(1 − log₂(d)/(1200d))} | Lean |
| undirected graph, maximum degree 2 | at most 3^{n/3}, attained for 3 \| n by disjoint triangles | written proof with computed cases |
| undirected graph, maximum degree 3 | at most 6^{n/4}, attained for 4 \| n by disjoint copies of K_4 | written proof with computed cases |

- The lower bound in the first row splits the network into groups of d + 1 neurons in which every pair inhibits each other equally. It applies when d + 1 divides n.
- The first row covers networks with at most d outputs per neuron and networks with at most d inputs per neuron. The lower bound has both.
- The logarithm is special to threshold neurons. If each neuron may compute any Boolean function of d inputs, parity on groups of d + 1 gives 2^{n(1 − 1/(d+1))} stable states.
- The upper bound in the first row should also hold for interactions of any fixed order in place of pairwise ones. `proof.md` has a written proof that relies on published results of Kane.

**Idea.**
- Let X be a random stable state. If there are many stable states, X has almost full entropy, so for most neurons v the inputs of v look almost like independent fair coins, up to a total loss D_v.
- Hide a random fraction of about 1/d of the neurons. If D_v is below (1/2)·ln(d), the visible inputs of v usually push it far to one side of its threshold (Littlewood–Offord), and the few hidden inputs are too weak to undo this. So the state of v can be predicted from visible neurons, which costs entropy.
- Hence almost every neuron needs a loss D_v of about (1/2)·ln(d). If every neuron has at most d outputs, one neuron's loss is counted at most d times, which gives the bound. For unequal numbers of outputs, repeat this for the neurons with at most t outputs, for every t, and add up.

**Conjecture.** Put φ(d) = 1 − log₂C(d+1, ⌊(d+1)/2⌋)/(d+1). If neuron v has o_v outputs, the number of stable states is at most 2^{n − Σ_v φ(o_v)}. Disjoint cliques give equality. It would be an analogue of the Caro–Wei bound for independent sets. It was checked for all undirected graphs with n ≤ 7 and all directed graphs with n ≤ 5, and the second row of the table is an asymptotic form of it.

**What was checked.**
- `lean/` proves the rows marked Lean in Lean 4 with Mathlib. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.
- `proof.md` has written proofs of everything, and says which parts are not in Lean.
- The scripts compute the small cases. Networks with asymmetric weights are included. Statements that no network has more stable states rely on the SAT solver CaDiCaL, except for `cycles.py`, `tree.py` and `ring.py`, which use transfer matrices.

**Relation to known results.**
- Spink's paper ([arXiv:1310.1570](https://arxiv.org/abs/1310.1570)) settles the fully connected case; his Theorem 3 also covers asymmetric weights.
- Ghafari et al. ([arXiv:2605.03046](https://arxiv.org/abs/2605.03046)) study the average number of peaks of random fitness landscapes. They conjecture that clustered interactions give the most peaks among realistic landscapes. The first row is a worst-case statement of a similar kind for pairwise interactions: groups of d + 1 are asymptotically best.
- Kane ([arXiv:1210.1283](https://arxiv.org/abs/1210.1283)) is used only for interactions of higher order.
- A search of the web, alphaXiv, OpenAlex and GitHub found no earlier statement of the results in the table. MathSciNet and zbMATH were not searched.

**Caveats.**
- No human mathematician has checked the proofs.
- The first two rows say nothing for a specific small d: how large d must be was not worked out. The constant 1200 is far from optimal.
- The conjecture is open, even for undirected graphs in which every degree is 4.

```
cd problems/Sparse-threshold-networks
pip install numpy networkx python-sat      # degree_conjecture.py, digraph.py and sub.py also need nauty
python3 cycles.py                          # cycles with up to 19 neurons
python3 tree.py                            # triangles joined in a tree
python3 ring.py                            # triangles joined in a ring
python3 three_triangles.py                 # three triangles with four joining edges
python3 big.py c4 82                       # four triangles in a ring: 82 is impossible
python3 big.py k4                          # four triangles, each pair joined: 211 is impossible
python3 k4b.py                             # the same with a second encoding
python3 sub.py                             # degree ≤ 3, n ≤ 8
python3 degree_conjecture.py 7             # the conjecture for connected graphs with 7 vertices
python3 digraph.py 5                        # the conjecture for directed graphs with 5 vertices
cd lean && lake exe cache get && lake build && lake env lean Axioms.lean
```
