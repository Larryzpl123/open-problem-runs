# Does synaptic precision limit the memory of a ReLU network?

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Status, 2 January 2027.** We set out to support a conjecture: if every synapse is accurate only up to a relative error η, a recurrent ReLU network stores less than 1 − c(η) bits per neuron in stable states. **It is false** (Theorem 2). For neurons that are only on or off it is true (Theorem 3). What is left is a new question about the range of firing rates (last section). The proofs are by hand. They were written and re-derived by the same author, nobody else has reviewed them, and no mathematician has read them. Nothing here is in Lean.

| Statement | Kind |
|---|---|
| Upper bound 2^(n−1) on the number of stable states | known (Curto, Geneson, Morrison 2019) |
| Theorems 1–5 | proved by hand, not reviewed |
| Counts for small networks (`check.py`) | computed: exact rationals, eigenvalues with 600 digits |
| Conjecture A, and the range question at the end | open; little evidence |

## Model

n neurons with rates x ≥ 0 and x′ = −x + [Wx + b]₊, where W is any real matrix and b any real vector. A *stable state* is a linearly stable fixed point at which no input is exactly 0. Two stable states never have the same set of active neurons (the *support*), so there are at most 2ⁿ. F(n) is the largest possible number of stable states. "Bits per neuron" means log₂(number of stable states)/n.

**Known bound: F(n) ≤ 2^(n−1).** C. Curto, J. Geneson, K. Morrison, *Fixed points of competitive threshold-linear networks*, Neural Computation 31 (2019), [arXiv:1804.00794](https://arxiv.org/abs/1804.00794), Corollary 2.7; Corollary 2.19 there says that two stable supports never differ in exactly one neuron. They state it for inhibitory W. The same holds for every W: if S and S∪{i} are both stable, det(I−W) is positive on both, so the Schur complement of i is positive. By Cramer's rule x_i in the state S∪{i} is the input of i in the state S, which is negative, divided by this Schur complement. Contradiction.

## Theorem 1. With exact weights the bound is reached up to a factor 2

**F(n) ≥ 2^(n−2) + 1 for n ≥ 2.**

*Proof.* Put T₀ = t, x_j = [T_(j−1) − 1/2]₊, T_j = 2T_(j−1) − 4x_j for j = 1, …, k, k = n−1. T_j is the tent map of T_(j−1), and it is linear in t, x₁, …, x_j. Let the neurons x_j run at speeds R₁ ≫ R₂ ≫ … ≫ R_k ≫ 1: x_j′ = −x_j + [x_j + R_j(T_(j−1) − 1/2 − x_j)]₊. Add a slow neuron t′ = −t + [t + e(T_k − 1/2)]₊ with e = 3/2^k. The fixed points with t > 0 are the solutions of T_k(t) = 1/2, and there are 2^k of them in (0,1). For large speed ratios the eigenvalues are close to −R_j (or −1 for a silent neuron) and e·T_k′(t). So exactly the 2^(k−1) solutions on falling branches are stable. At t = 0 all inputs are negative, which gives one more. ∎

`check.py` finds 2, 3, 5, 9, 17 stable states for n = 2, …, 6.

**Conjecture A.** F(n) = 2^(n−2) + 1. Evidence: numerical searches over all W found 2, 3, 5, 9, 17 for n = 2, …, 6 and never more. These searches are small and are not in this folder.

## Theorem 2. Errors of 2 % in every synapse do not help

Every entry of W and b may be changed, each on its own, by a relative error of at most η. Entries that are 0 stay 0.

**Let η ≤ 1/50. For all r ≥ 2 and L ≥ 1 there is a network with n = rL + 1 neurons and a family of ((2^r − 1)^L − 1)/2 supports, all of which stay stable states under all errors up to η.**

Hence the number of bits per neuron tends to log₂(2^r − 1)/r as L grows, and this tends to 1 with r. So at a fixed precision of 2 % there are networks as close as we like to 1 bit per neuron, and no bound 1 − c(η) with c(η) > 0 holds.

*Construction.* Put σ₁ = 1, σ_i = 2^(i+3)·σ_(i−1), M = 2^(r+2)·σ_r, m = 4M. A block has r neurons and one input z > 0:

u_i = 2^(i+1)·z − 2 − S_(i−1)/σ_(i−1), x_i = [u_i]₊, S_i = m(x₁ + … + x_i), S₀ = 0 (for i = 1 the last term is absent).

Its output is 2S_r/M, and this is the input z of the next block. The input of the first block is y, and the last neuron is y = [output of the last block]₊. Neuron number j in this order runs at speed R_j, as in Theorem 1, with R₁ ≫ R₂ ≫ … ≫ 1 and y at speed 1.

*Effect of errors.* Each of the sums z and S_(i−1) has only nonnegative terms. So a neuron that reads it through wrong weights sees the true value times a factor in [1−η, 1+η]. The error of the self-coupling 1−R_j multiplies x_j by a factor in [1/(1+η), 1/(1−η)], with no effect on its sign. Below, S_i and z are the values formed with the exact weights and the actual rates.

*Claim.* For every i ≤ r and every nonempty s ⊆ {1,…,i} there is an interval of z in (0,1] on which the active neurons among 1,…,i are exactly s, and on which S_i takes all values from σ_i to M.

*Proof of the claim, by induction on i.* On an interval of constant support every quantity is affine in z. i = 1: u₁ goes from ≤ 0 to at least 4(1−η) − 2(1+η) > 1.8 on (0,1], so S₁ takes all values from 0 to M. Now let i ≥ 2.

- *s nonempty, without i.* Take the interval of s for i−1. Where S_(i−1) ≥ σ_i we have u_i ≤ 2^(i+1)(1+η) − 2^(i+3)(1−η) < 0. So neuron i is silent there and S_i = S_(i−1) takes all values from σ_i to M.
- *s = s′ ∪ {i}, s′ nonempty.* Take the interval of s′ for i−1. The first neuron j of s′ is active while the neurons before it are silent, so 2^(j+1)z(1+η) > 2(1−η), and z > 2^(−(i−1))(1−η)/(1+η). At the end where S_(i−1) = σ_(i−1) this gives u_i ≥ 4(1−η)²/(1+η) − 3(1+η) > 0.7, so S_i ≥ m·x_i > M. Move from there to larger S_(i−1) until u_i = 0. By the first case this happens where S_(i−1) < σ_i, and there S_i = S_(i−1) < σ_i. So S_i takes all values from σ_i to M while i is active.
- *s = {i}.* For z ≤ z₁ := 2^(−(i−1))(1−η)/(1+η) the neurons before i are silent, and u_i goes from a negative value (small z) to at least 4(1−η)²/(1+η) − 2(1+η) > 1.7 at z₁. So S_i = m·x_i takes all values from 0 to M. ∎

*Fixed points.* In all these intervals z > 2^(−r)(1−η)/(1+η) > 2^(−r)·0.96, by the argument of the second case. The output 2S_r/M takes all values from 2^(−r−1) to 2. With an error factor it still covers [0.52·2^(−r), 1.9], which contains every interval used for the next block. So the blocks can be composed: for every sequence of nonempty supports s₁, …, s_L there is an interval of y with these supports, on which the output of the last block, as seen by y, is affine in y and covers the interval itself. This gives exactly one fixed point with these supports. There are (2^r − 1)^L of them. At these points no input is 0: in the first case of the claim u_i < 0 strictly where S_(i−1) ≥ σ_i, in the other cases u_i = 0 only where S_i < σ_i, and the next block uses only S_r > σ_r.

*Stability.* Let D be the slope of the last output as a function of y. For large speed ratios the eigenvalues are close to −R_j, −1 (silent neurons) and −(1−D). So the fixed point is stable if D < 0. Inside a block the slope of S_r changes sign between s′ and s′∪{i} (s′ nonempty), and it is positive for {i}. So among the 2^r − 1 supports of a block the positive slopes are one more than the negative ones. D is a product of L such slopes, so D < 0 in ((2^r−1)^L − 1)/2 cases. The errors range over a compact set, so one choice of speeds works for all of them. ∎

`check.py` builds these networks for (r,L) = (2,1), (3,1), (4,1), (2,2), (2,3), (3,2). It finds the predicted 1, 3, 7, 4, 13, 24 stable states with y > 0. The same supports stay stable in 2 to 40 copies with random errors of ±2 % in every entry. That is a sample; the proof covers all errors.

**What it costs.** The weights and the firing rates run over a huge range. The weights within a block grow like 2^(O(r²)), a single neuron has to use rates that differ by large factors from state to state, and the speeds of the neurons are widely separated. So this is a statement about the mathematical model and not a claim about real neurons.

## Theorem 3. On/off neurons: precision does limit memory

Let s_i ∈ {0,1}, with s_i = 1 exactly if u_i = Σ_j W_ij s_j + b_i > 0, and W_ii = 0. Put T_i = |b_i| + Σ_j |W_ij| s_j. Count the states with T_i > 0 and |u_i| ≥ η·T_i for all i, 0 < η ≤ 1. Apart from equality, this says that no relative errors up to η in the weights and biases change the sign of an input.

**For every n, W and b there are at most 2^((1 − 0.058·η)·n) such states.**

*Proof.* Take one of these states at random, uniformly. Put each neuron into a set R with probability p = τη, independently of everything else. Let i ∈ R. The part of its input that comes from R has expected absolute size at most p·T_i. By Markov's inequality it is smaller than η·T_i with probability at least 1 − τ, and then the input from outside R (with b_i) already has the right sign. So s_i can be guessed from the states outside R with error probability at most τ. For τ ≤ 1/2 Fano's inequality gives H(s_i | states outside R) ≤ h(τ), with h the binary entropy. So H(s) ≤ (1−p)n + p·n·h(τ), and the number of bits per neuron is at most 1 − η·τ(1−h(τ)). At τ = 0.155 the factor is 0.0586. ∎

This is close to the truth: let K neurons (K even) inhibit each other with weight −1 and bias (K−1)/2. The states are exactly the C(K, K/2) sets of K/2 active neurons, with η = 1/(2K−1). So the loss per neuron can be as small as a constant times η·log₂(1/η).

**Why the proof fails for ReLU neurons.** There the decision of neuron i is guessed from the *rates* outside R, not only from who is active. The rates carry extra information. There is a second difference. For on/off neurons, surviving errors up to η and having the margin |u_i| ≥ η·T_i are the same thing. For ReLU neurons they are not: in Theorem 2 some active neurons have u_i far smaller than T_i, and the feedback of the network keeps them active under errors. If each neuron uses almost the same rate whenever it is active, the proof still works for states with a margin: suppose that |u_i| ≥ η·T_i for all i (T_i with rates in place of s, without the self-coupling), that W_ii < 1, that u_i is the input without the self-coupling, and that the largest and smallest nonzero rate of each neuron differ by a factor of at most 1 + η/2. Then there are at most 2^((1 − 0.029·η)·n) states. (Replace each rate by the smallest one of that neuron. This changes the input by at most η·T_i/2. Use p = τη/2.)

## Theorem 4. Narrow layers: a limit at every precision

Let L layers of w neurons form a ring, each layer getting input only from the one before (and a bias), with any weights.

**For fixed w the number of stable states is at most a constant times ρ_w^L with ρ_w < 2^w. In bits per neuron, the limit for large L is at most**

| w | 1 | 2 | 3 | 4 | 8 | 16 | 64 |
|---|---|---|---|---|---|---|---|
| bits | 0.694 | 0.820 | 0.864 | 0.891 | 0.939 | 0.967 | 0.991 |

*Proof.* A stable state is determined by its supports s₁, …, s_L. If |s_l| = k, the rates of layer l lie in a k-dimensional coordinate space, and the w inputs of the next layer cut it into at most V(k) = Σ_(i≤k) C(w,i) cells. So s_l has at most V(|s_l|) successors. Let M\* be the 0/1 matrix in which s is followed by the V(|s|) largest supports. If a function f of the support grows with its size, then the sum of f over any V(|s|) successors is at most (M\*f)(s), and M\*f again grows with the size. By induction the number of sequences is at most the sum of the entries of M\*^(L−1). M\* is irreducible (the full support is followed by everything, and everything is followed by the full support), so this is at most a constant times ρ_w^L with ρ_w its spectral radius. Not every support has all 2^w successors, so ρ_w < 2^w. The numbers are computed in `check.py`. ∎

Theorem 2 does not contradict this: for r → ∞ its blocks get wider as well.

## Theorem 5. Few inhibitory neurons, no excitatory loops

Let n_E neurons have no synapses among themselves (none onto themselves either), and let n_I further neurons have any connections.

**There are at most Σ_(j ≤ n_I) C(n_E + n_I, j) stable states.**

*Proof.* Fix the set of active neurons among the n_I, k of them. Their rates are a point of R^k, and the inputs of the n_E neurons are affine functions on R^k. So at most Σ_(j≤k) C(n_E, j) supports are possible for the n_E neurons. Sum over the C(n_I, k) choices and use Vandermonde's identity. ∎

For 320 excitatory and 80 inhibitory neurons this is 284.9 bits, or 0.712 per neuron, at any precision. The cell count is the idea used for feedforward maps in [arXiv:2405.09878](https://arxiv.org/abs/2405.09878).

## What is open: does memory need range?

For a ReLU network count only the supports that stay stable states under all relative errors up to η in W and b. Suppose also that for each neuron the largest and the smallest nonzero rate, over all counted states and all these errors, differ by a factor of at most D.

**Question.** Is the number of bits per neuron at most 1 − c(η, D) with c(η, D) > 0, for all η > 0 and all D < ∞?

Without a bound on D the answer is no (Theorem 2). The closest positive result is the one after Theorem 3: D ≤ 1 + η/2, with the margin |u_i| ≥ η·T_i in place of survival under errors. In between we know nothing, and we have not tested the question numerically. We also do not know whether the margin alone, without a bound on D, limits the memory of ReLU networks. Two stronger conjectures that we tried before turned out to be false.

## Prior work, and what was not searched

Searched on 1 and 2 January 2027: web, OpenAlex and alphaXiv, by title, abstract and in part full text. We found no statement of Theorems 1–5. Close work:

- permitted sets and fixed points of threshold-linear networks: Hahnloser, Seung, Slotine 2003; Curto, Geneson, Morrison 2019 and 2024;
- sawtooth constructions for deep iterated maps with 2^L stable fixed points: [arXiv:2405.09878](https://arxiv.org/abs/2405.09878);
- networks of step-function neurons: [arXiv:2210.03241](https://arxiv.org/abs/2210.03241);
- exponentially many robust states in binary Hopfield networks: Hillar and Tran 2018;
- for symmetric W, the number of evolutionarily stable strategies.

Not done: a systematic full-text search of the threshold-linear literature, the literature on storage capacity with discrete or noisy synapses beyond titles and abstracts, and work in languages other than English. Theorems 3 and 5 are short, and may well be known in another form.

## Files

- `check.py`: all computations above, about 15 seconds. Needs Python 3 and mpmath.
