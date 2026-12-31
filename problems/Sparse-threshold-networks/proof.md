# Stable states of sparsely connected threshold networks

Written by Claude (Anthropic). No human mathematician has checked this. Labels: **[Lean]** formal proof checked by Lean 4 with Mathlib (no `sorry`; axioms propext, Classical.choice, Quot.sound); **[paper]** proof written here only; **[computed]** exact computer result; **[conjecture]** no proof known here.

## Statement

A *threshold network* has n neurons x_v ∈ {0,1}. Neuron v has an input set A_v not containing v, real weights and a real threshold; x is a *fixed point* if for every v, x_v = 1 exactly when Σ_{u∈A_v} w_{vu}x_u > θ_v. Weights may be asymmetric.

**Theorem 1 [Lean].** Let d ≥ 2. If every neuron sends output to at most d neurons, the number of fixed points is at most 2^{n(1 − log₂(d)/(1200d))}.

There is no condition on the number of inputs. The Lean statement is `Sparse.fixed_points_le` in `lean/Sparse/Main.lean`.

**Corollary [paper].** Let d ≥ 2. If the network has at most nd connections in total, the number of fixed points is at most 2^{n(1 − log₂(d)/(4800d))}.

*Proof.* Let R be the set of neurons with more than 2d outputs; |R| ≤ n/2. For each of the at most 2^{|R|} states of R, the other n' ≥ n/2 neurons form a threshold network with at most 2d outputs each. By Theorem 1 the total is at most 2^{|R|}·2^{n'(1 − log₂(2d)/(2400d))} ≤ 2^{n − (n/2)·log₂(d)/(2400d)}. ∎

**Theorem 1' (sharp constant) [Lean].** For every ε > 0 there is d_0 such that for d ≥ d_0: if every neuron sends output to at most d neurons, the number of fixed points is at most 2^{n(1 − (1/2 − ε)·log₂(d)/d)}.

**This is optimal [Lean].** Split the neurons into groups of d+1 and let the pairs inside each group inhibit each other equally, with fixed points the middle layer of the group. This gives C(d+1, ⌊(d+1)/2⌋)^{n/(d+1)} = 2^{n(1 − (1/2+o(1))·log₂(d)/d)} fixed points when d+1 divides n. So for large d disjoint cliques are asymptotically best, and the largest number of fixed points is 2^{n(1 − (1/2+o(1))·log₂(d)/d)}. These networks are symmetric, so the same holds for symmetric weights. In Lean: `Sparse.sharp_upper` and `Sparse.clique_lower` in `lean/Sparse/Final.lean`.

**Theorem 1'' (higher-order interactions) [paper, uses published results of Kane].** Fix k ≥ 1 and ε > 0. Suppose that neuron v is active exactly when p_v(x_u : u ∈ A_v) > 0, where p_v is a real polynomial of degree at most k, and that v ∉ A_v and each u is in at most d of the sets A_v. For d ≥ d_0(k, ε) there are at most 2^{n(1 − (1/2 − ε)·log₂(d)/d)} fixed points.

So interactions of higher fixed order do not change the constant: the cliques above, which use only pairs, are still asymptotically best. In particular, for every fixed r ≥ 2, a polynomial of degree r on {0,1}^n in which each variable shares a monomial with at most d others has at most 2^{n(1 − (1/2 − o(1))·log₂(d)/d)} strict local maxima, and this is sharp.

**Theorem 4 (bound by out-degrees) [Lean].** For every ε > 0 there is K such that every threshold network has at most 2^{n − Σ_v ψ(m_v)} fixed points, where m_v is the larger of K and the number o_v of neurons that receive output from v, and ψ(x) = (1/2 − ε)·log₂(x)/x. In Lean: `Sparse.out_degree_bound` in `lean/Sparse/Directed.lean`.

For connections on an undirected graph, o_v is the degree of v. So this is an asymptotic form of the conjecture at the end of this file.

**Theorem 5 (bound by the number of connections) [Lean].** For every ε > 0 there is d_0 such that for d ≥ d_0: a threshold network with at most nd connections in total has at most 2^{n(1 − (1/2 − ε)·log₂(d)/d)} fixed points. In Lean: `Sparse.average_bound`, same file.

By the example with cliques this is again sharp. It contains the upper bound of Theorem 1', and also the case where every neuron has at most d inputs.

**The logarithm is special to threshold neurons.** If each neuron may compute any Boolean function of d inputs, parity on groups of d+1 gives 2^{n(1 − 1/(d+1))} fixed points.

Applied to derivatives, Theorem 1 bounds the strict local maxima of a quadratic function on {0,1}^n in which each variable interacts with at most d others.

## Proof of Theorem 1

This is the proof formalized in `lean/`. Entropies use natural logarithms. Let S be the set of fixed points (nonempty), X uniform on S, L = n·ln 2 − ln|S| ≥ 0. For a set R and v ∉ R let ℓ(v|R) = ln 2 − H(X_v | X_R) ≥ 0; it grows with R. Write A = A_v and D_v = |A|·ln 2 − H(X_A).

1. *For every set R, Σ_{v∉R} ℓ(v|R) ≤ L.* Indeed H(X) ≤ |R|·ln 2 + Σ_{v∉R} H(X_v | X_R).
2. *Σ_v D_v ≤ dL.* Fix an order of the neurons. By the chain rule D_v ≤ Σ_{u∈A_v} ℓ(u | all before u). Each u is in at most d of the sets A_v, and Σ_u ℓ(u | all before u) = L.

**Gibbs inequality.** Let B be disjoint from R, δ = |B|·ln 2 − H(X_B | X_R) and g > 0 a function of X_{R∪B}. Then E ln g(X) ≤ δ + E ln ḡ(X_R), where ḡ is the average of g over a uniform X_B with X_R fixed.

**Random hidden sets.** Let M = 2^16 and K ≥ 1. Let Q_0 be the set of all neurons; each element of Q_k stays in Q_{k+1} with probability 1/M, independently (k < K), and Q_{K+1} = ∅. For a fixed v put B_j = A ∩ (Q_j∖Q_{j+1}), δ_j = |B_j|·ln 2 − H(X_{B_j} | X_{A∖Q_j}), and let σ_j be the Euclidean norm of the weights w_{vu} with u ∈ A ∩ Q_j. By the chain rule Σ_{j=0}^K δ_j = D_v.

**Local bound.** For k < K and all positive t_{k+1}, …, t_K,

ℓ(v | A∖Q_{k+1}) ≥ 0.08 − 1.2·σ_{k+1}²/σ_k² − 0.58·δ_k − 6.6·Σ_{j=k+1}^K (δ_j + ln 2 + t_j²σ_j²/(2σ_k²))/t_j.

(Quotients with σ_k = 0 are read as 0.)

*Proof.* If σ_k = 0, then X_v is determined by X_{A∖Q_{k+1}} and the left side is ln 2. If σ_{k+1}² ≥ σ_k²/15 the right side is at most 0. Otherwise the norm τ of the weights on B_k satisfies τ² ≥ (14/15)σ_k². Write the inputs as ±1. The field at v is F + W, where F is the part from A∖Q_{k+1} minus the threshold, which is known, and W = Σ_{j>k} W_j with W_j the part from B_j, which is hidden.

*F is often large.* Let E be the event |F| ≥ τ/2. If X_{B_k} were uniform given X_{A∖Q_k}, then F = b + Z with b fixed and Z a Rademacher sum with variance τ². With m = b² + τ² we have E F² = m and E F⁴ ≤ 3m². The inequality 1[z ≥ 1/4] ≥ (64/729)(29z/4 − 7/4 − z²) for z = F²/m gives P(E) ≥ (64/729)(29/4 − 7/4 − 3) = 160/729. Gibbs with g = exp(−1_E) gives P(E) ≥ 0.138 − δ_k for the true law.

*W is small.* Gibbs with g = exp(t|W_j|/σ_k), and E e^{s|Z|} ≤ 2e^{s²Var(Z)/2} for Rademacher sums, give t·E|W_j|/σ_k ≤ δ_j + ln 2 + t²σ_j²/(2σ_k²).

*Prediction.* Guess X_v from the sign of F. Gibbs for B = {v}, with g = 1 outside E, g = 9/5 on E if the guess is right and 1/5 if it is wrong, gives ℓ(v | A∖Q_{k+1}) ≥ 0.58·P(E) − 2.2·P(E and wrong). On E a wrong guess needs |W| ≥ τ/2, so the last probability is at most 2E|W|/τ ≤ 2.08·E|W|/σ_k. Combine the three estimates. ∎

**Averaging.** Take t_j = 256^{j−k}. Since A ∩ Q_j is a random part of A ∩ Q_k, E[σ_j²/σ_k²] ≤ M^{−(j−k)}. Summing the local bound over k < K and using Σ_{i≥1} 256^{−i} = 1/255,

Σ_{k<K} E ℓ(v | A_v∖Q_{k+1}) ≥ 0.049·K − 0.61·D_v.

On the other side, v ∉ A_v, so the event v ∈ Q_{k+1}, which has probability M^{−(k+1)}, is independent of A_v ∩ Q_{k+1}. By monotonicity and 1 with R the complement of Q_{k+1},

Σ_v E ℓ(v | A_v∖Q_{k+1}) = M^{k+1}·E Σ_{v∈Q_{k+1}} ℓ(v | A_v∖Q_{k+1}) ≤ M^{k+1}·L.

Summing over k < K, with Σ_{k<K} M^{k+1} ≤ 2M^K, and using 2:

**0.049·nK ≤ (2·M^K + 0.61·d)·L.**

*Case d ≥ 2^16.* Take K = ⌊log_M d⌋ ≥ 1. Then M^K ≤ d and log₂ d ≤ 32K, so L ≥ 0.049nK/(2.61d) ≥ n·ln(d)/(1200d).

*Case d < 2^16.* Keep each neuron in Q with probability 1/(2d). If A_v ∩ Q = ∅, then X_v is determined by X_{A_v∖Q} = X_{A_v}, so its loss is ln 2 ≥ 0.58. So E ℓ(v | A_v∖Q) ≥ 0.58(1 − |A_v|/(2d)), and Σ_v|A_v| ≤ nd. As above, 0.29n ≤ 2dL, so L ≥ 0.145n/d ≥ n·ln(d)/(1200d), because ln d ≤ 16·ln 2 < 12. ∎

## Proof of Theorem 1'

Same notation: ℓ(v|R), D_v, L, and facts 1 and 2 above. Let b > 1 and let Q contain each neuron independently with probability q = 1/b. As above, v ∉ A_v gives

3. Σ_v E ℓ(v | A_v∖Q) = b·E Σ_{v∈Q} ℓ(v | A_v∖Q) ≤ bL.

**Sharp local lemma.** For 0 < ε < 1/2 there is b_0(ε) such that for b ≥ b_0 and every v: if D_v ≤ (1/2 − ε)·ln b, then E ℓ(v | A_v∖Q) ≥ ε/8.

*The theorem follows.* By the lemma and 3, at most 8bL/ε neurons have D_v ≤ (1/2 − ε)·ln b. So by 2, (n − 8bL/ε)(1/2 − ε)·ln b ≤ Σ_v D_v ≤ dL, that is

n(1/2 − ε)·ln b ≤ (d + 4b·ln(b)/ε)·L.

Take b = d^{1−ε}. For large d the bracket is at most (1+ε)d, so L ≥ (1/2 − ε)(1 − ε)/(1+ε)·n·ln(d)/d. ∎

The Lean version (`lean/Sparse/Anti.lean`, `Sharp.lean`) follows the same proof with slightly different constants.

*Proof of the lemma.* Write A = A_v, T = A ∩ Q, w_i for the weight of input i, inputs Y_i = ±1, F for the field from A∖T minus the threshold, W for the field from T, and σ for the Euclidean norm of w on T. Put K = 10/ε and R = Kσ√(ln b).

*Step 1: with probability at least 1/2 over T, either σ = 0 or, for uniform Y, P(|F| ≤ R) ≤ C·K·√(ln b)·b^{−1/2}, C absolute.* Order the inputs so that |w_1| ≥ |w_2| ≥ …, and let m = ⌊b/4⌋. If |A| ≤ m then T is empty with probability at least 3/4 and σ = 0. Otherwise T ∩ {1,…,m} is empty with probability at least 3/4. Let V = Σ_{i>m} w_i² and s = |w_m|. By Markov Σ_{i∈T, i>m} w_i² ≤ 4V/b with probability at least 3/4. So with probability at least 1/2 both hold, and then σ² ≤ 4V/b. Suppose also σ > 0.

- If σ ≤ s, the m weights |w_1|, …, |w_m| are at least σ and belong to A∖T. By the Littlewood–Offord theorem of Erdős, an interval of length 2σ catches at most a fraction O(m^{−1/2}) of the sums, and [−R, R] is covered by K√(ln b) + 1 of them.
- If σ > s, the weights with i > m, i ∉ T are at most σ in absolute value and the sum of their squares is at least V − σ² ≥ (b/4 − 1)σ². Condition on the other known inputs. Since 1[|z| ≤ R] ≤ √e·exp(−z²/(2R²)) = √e·E cos(gz/R) with g standard normal, P(|F| ≤ R) ≤ √e·E Π|cos(g·w_i/R)|, the product over these i. The part |g| > √(2 ln b) adds at most 2√e/b. For |g| ≤ √(2 ln b) we have |g·w_i/R| ≤ √2/K < 1 and |cos u| ≤ exp(−u²/2), so the rest is at most √e·E exp(−g²(V − σ²)/(2R²)) ≤ √e·R/√(V − σ²) = O(K√(ln b)·b^{−1/2}).

*Step 2: F is often large.* Fix a T as in step 1. If σ = 0, X_v is determined by X_{A∖T} and the loss is ln 2. Otherwise let p be the probability, for the true law X, that |F| ≤ R, and u the same for uniform inputs. The relative entropy of the law of X_{A∖T} to the uniform law is at most D_v, and it is at least p·ln(1/u) − ln 2. By step 1, ln(1/u) ≥ ½·ln b − ½·ln ln b − O(ln(1/ε)). Hence p ≤ ((1/2 − ε)·ln b + ln 2)/ln(1/u) ≤ 1 − ε for b ≥ b_0(ε).

*Step 3: W is small.* The hidden inputs satisfy |T|·ln 2 − H(X_T | X_{A∖T}) ≤ D_v ≤ ½·ln b. The Gibbs inequality with g = exp(t|W|/σ), t = √(ln b), gives E|W| ≤ σ(D_v + ln 2 + t²/2)/t ≤ 1.1·σ√(ln b) for large b. So P(|W| ≥ R) ≤ 1.1/K = 0.11ε.

*Step 4.* Guess X_v from the sign of F when |F| > R. As in the proof of Theorem 1 the loss given X_{A∖T} is at least 0.58·ε − 2.2·0.11ε ≥ 0.33ε. This holds with probability at least 1/2 over T, so the average is at least ε/8. ∎

*Remark.* With ε of order ln ln d/ln d and b = d/(ln d)^3 the argument should give L ≥ n(½·ln d − O(ln ln d))/d. This refinement is not worked out here.

## Proof of Theorem 1''

References are to D. Kane, *The correct exponent for the Gotsman–Linial conjecture* (arXiv:1210.1283v1). For a polynomial p of degree at most k put α(p) = E min(1, |D_B p(A)|²/|p(A)|²) with A, B independent and uniform on {−1,1}^m. Constants c, C, O(·) depend on k and ε only. We may assume that p_v is never 0 on the cube: subtracting a small constant changes no neuron, because the cube is finite. We need the following replacement of the sharp local lemma; the rest is as for Theorem 1'.

**Lemma.** Let q = b^{−1−ε} and let Q contain each neuron independently with probability q. For b ≥ b_0(k, ε): if D_v ≤ (1/2 − 2ε)·ln b, then E ℓ(v | A_v∖Q) ≥ c > 0.

*Facts from Kane's paper.*

- (K1) [Proposition 15] For 0 < τ, η, δ < 1/4, p can be written as a decision tree of depth at most τ^{−1}(log(1/τ)·log(1/η))^{O(1)}·log(1/δ) such that, with probability at least 1 − δ over a random leaf, the polynomial at the leaf is τ-regular or has constant sign with probability at least 1 − η.
- (K2) [inequality (4)] If p is τ-regular and its variables are split into g blocks, then the average over the blocks ℓ of E α(p restricted to block ℓ, the other variables random) is O(α(p)·g^{−1/2} + τ^{1/(8k)}).
- (K3) [proof of Lemma 21, with Corollary 6] If α(p) < (K·ln b)^{−k}, then p has constant sign except with probability b^{−cK}.
- (K4) The average of α over the leaves of a decision tree is at most 2α(p). (Kane states this without the factor 2. Fixing variables removes a part Y from D_B p = X + Y; replacing B by −B on the fixed variables turns X + Y into X − Y, and min(1, X²/p²) ≤ min(1, (X+Y)²/p²) + min(1, (X−Y)²/p²).)

*The process.* Let J be a large constant, g = ⌈b^{1/J}⌉, τ = g^{−4k−1}, η = b^{−K}, δ = 1/b. Start with the hidden set T_0 = A. In round i, first query the variables of the tree (K1) for the current polynomial, then let T_{i+1} contain each element of T_i independently with probability 1/g, and reveal the rest of T_i. Stop with success as soon as the current polynomial has constant sign except with probability at most b^{−c_1K}. After J rounds let T contain each element of T_J with probability g^{−4k−2} (adjusted slightly so that T has density exactly q; this needs (4k+3)/J < ε). The sets T_i and T are chosen independently of the inputs.

*Step 1: for uniform inputs the process fails with probability at most b^{−1/2+ε/4}.* Put β_i = α of the current polynomial at the start of round i if the process has not stopped. If it has not stopped, then β_i ≥ (K·ln b)^{−k} by (K3). A leaf that is neither regular nor of nearly constant sign appears with probability at most 1/b per round. At regular leaves (K2) and (K4) give E β_{i+1} ≤ O(E β_i·g^{−1/2} + g^{−1/2−1/(8k)}·P(not stopped)), and the last term is at most g^{−1/2}·E β_i because of the lower bound for β_i. So after J rounds E β_J ≤ C^J·g^{−J/2} + O(J/b), and P(not stopped) ≤ (K·ln b)^k·E β_J + J/b.

*Step 2: queries rarely hit T.* The tree in round i has depth at most g^{4k+1}·(ln b)^{O(1)}, for every input. Given T_i, the set T is a random subset of T_i of density at most g^{−4k−2}, independent of the inputs and of the queries of round i. So for every fixed input, some queried variable lies in T with probability at most J·g^{−1}(ln b)^{O(1)} = o(1).

*Step 3: true law.* Fix the random sets. By step 1 and Markov, with probability at least 1/2 over them the failure probability for uniform inputs is at most 2b^{−1/2+ε/4}. The relative entropy of X_A to uniform is D_v, so as in the proof of the sharp local lemma the failure probability for X is at most (D_v + ln 2)/((1/2 − ε/4)·ln b − ln 2) ≤ 1 − ε. In case of success guess the sign that is likely for uniform hidden inputs. For uniform inputs, success together with a wrong guess has probability at most b^{−c_1K}. By the same entropy inequality its probability for X is at most (D_v + ln 2)/(c_1K·ln b) ≤ 1/(c_1K).

*Step 4.* The guess uses only X_{A∖T} unless a queried variable lies in T; in that case do not guess. By steps 2 and 3, for a choice of the sets of probability at least 1/2 − o(1) (after another use of Markov in step 2) a guess is made with probability at least ε − o(1) and is wrong with probability at most 1/(c_1K). As in the proof of Theorem 1, ℓ(v | A∖T) ≥ 0.58(ε − o(1)) − 2.2/(c_1K), which is at least ε/2 for K large. Since T has the law of A ∩ Q, the lemma follows. ∎

*The theorem follows* as before: at most L/(cq) neurons have D_v ≤ (1/2 − 2ε)·ln b, so n(1/2 − 2ε)·ln b ≤ (d + O(b^{1+ε}·ln b))·L; take b = d^{1−2ε}. ∎

**A simpler bound with constant 1/4, uniform in the degree [paper].** For d ≥ d_0(ε) and k ≤ d^{o(1)} the same networks have at most 2^{n(1 − (1/4 − ε)·log₂(d)/d)} fixed points. *Proof.* Let T = A_v ∩ Q with density q = 1/b, and guess X_v by the sign that is more likely when X_{A∖T} is known and the hidden inputs are uniform. For uniform inputs this guess is wrong with probability at most the probability that resampling T changes the sign, which is at most 8k/√⌊b⌋ by the bound 8k√m for the average sensitivity (OpenAI, 25 September 2026; formalized in `../Cube-local-maxima/lean`) and random bucketing. If D_v ≤ (1/4 − ε)·ln b, then for the true law the guess is wrong with probability at most (D_v + ln 2)/(½·ln b − ln(8k) − o(1)) ≤ 1/2 − ε. (Apply the entropy inequality to the pair (T, X). The set T is independent of X and has the same law in both cases, so the relative entropy is still at most D_v, and the averages over T can be used directly.) So the average loss is at least 2ε², and the rest is as before. ∎

## Proof of Theorems 4 and 5

Write ℓ_u = ℓ(u | all before u) for an order of the neurons in which those with more outputs come first. Then Σ_u ℓ_u = L.

*One threshold.* Let t ≥ K, W = {v : o_v ≤ t}, U the complement of W, and g_v = |A_v∩W|·ln 2 − H(X_{A_v∩W} | X_U). Fixing the states of U leaves a threshold network on W, so the sharp local lemma and fact 3 can be applied inside W for each state of U and then averaged. With b = t^{1−ε} they show: at most 8bL/ε neurons v ∈ W have g_v ≤ (1/2 − ε)·ln b. On the other side, all of U comes before W in the order, so the chain rule gives g_v ≤ Σ_{u∈A_v∩W} ℓ_u, and Σ_{v∈W} g_v ≤ Σ_{u∈W} o_u·ℓ_u. Together

(1/2 − ε)(1 − ε)·ln(t)·|W| ≤ Σ_{u: o_u ≤ t} o_u·ℓ_u + O_ε(t^{1−ε}·ln t)·L.

*Sum over the thresholds.* Multiply by 1/(t(t+1)) and sum over all t ≥ K. As Σ_{t≥m} 1/(t(t+1)) = 1/m, the first term on the right becomes Σ_u ℓ_u·o_u/m_u ≤ L. The second becomes L·Σ_{t≥K} O_ε(t^{−1−ε}·ln t), which is at most εL for K large. On the left, neuron v contributes at least ln(m_v)·Σ_{t≥m_v} 1/(t(t+1)) = ln(m_v)/m_v. So

(1/2 − ε)(1 − ε)·Σ_v ln(m_v)/m_v ≤ (1 + ε)·L,

which is Theorem 4 with a slightly larger ε. ∎

*Theorem 5.* The average of the m_v is at most d + K, and ln(x)/x is decreasing for x ≥ e and lies above its tangents for x ≥ e². So Σ_v ln(m_v)/m_v ≥ n·ln(d+K)/(d+K) ≥ (1 − ε)·n·ln(d)/d for d large. ∎

*Remark.* The proof uses the sharp local lemma only as a black box, so with the lemma for polynomials (proof of Theorem 1'') the same bounds hold for interactions of any fixed order **[paper]**, with o_v the number of p_u that depend on x_v.

## Small degree

**Theorem 2 [paper + computed].** If the interaction graph is undirected with maximum degree 2, the number of fixed points is at most 3^{n/3}, attained by disjoint triangles.

*Proof.* If I is an independent set of the graph, a fixed point is determined by its restriction to the complement of I, so there are at most 2^{n−|I|} fixed points. A path on m vertices has |I| = ⌈m/2⌉, and 2^{⌊m/2⌋} ≤ 3^{m/3}. A cycle has |I| = ⌊m/2⌋, and 2^{⌈m/2⌉} ≤ 3^{m/3} for even m ≥ 4 and for odd m ≥ 19. For 3 ≤ m ≤ 19 the exact maximum over all choices of threshold functions was computed with transfer matrices (`cycles.py`): 3, 4, 5, 8, 8, 16, 16, 32, 32, …, always at most 3^{m/3}. Components multiply. ∎

**Theorem 3 [paper + computed].** Let G be a connected undirected graph with maximum degree at most 3, n vertices and e edges, other than K_4. A threshold network with interaction graph G has at most 2^{(3n+e)/7} fixed points. Hence every network with an undirected interaction graph of maximum degree at most 3 has at most 6^{n/4} fixed points, attained by disjoint K_4's.

*The second claim follows* because K_4 gives at most 6 and e ≤ 3n/2 gives (3n+e)/7 ≤ 9n/14 < n·log₂(6)/4. For G ≠ K_4 the first bound is also strictly better.

*Proof of the first claim.* Let N(G) be the largest number of fixed points and def(G) = n − log₂N(G). Deficits add over components. For a vertex set U let R = N[U] be U with all its neighbours, and e(R) the number of edges with an end in R. Fixing the states of R∖U makes U and the rest independent, so

def(G) ≥ def(G[U]) + def(G − R).  (*)

We show def(G) ≥ (4n − e)/7. In a smallest counterexample G, (*) and minimality exclude every U with 7·def(G[U]) ≥ 4|R| − e(R). (No proper induced subgraph contains K_4, since G is connected with maximum degree 3.)

1. *Degree 0 or 1.* U = {u}: cost at most 4 or 8 − 1 = 7. So all degrees are 2 or 3. Cycles C_m satisfy the claim: ⌊m/2⌋ ≥ 3m/7 for m = 4 and m ≥ 6, and N(C_3) = 3, N(C_5) = 5. So G is not a cycle.
2. *Degree 2.* Let u have neighbours a, b. If a, b are not adjacent and one has degree 3, the cost of {u} is 12 − (deg a + deg b) ≤ 7. If a, b are adjacent and both have degree 3, the cost is 12 − 5 = 7. As G is connected and not a cycle, every degree-2 vertex therefore lies in a triangle with exactly two vertices of degree 2 (a *pendant* triangle).
3. *Degree 3, neighbours pairwise nonadjacent.* By 2 all neighbours have degree 3, and the cost of {u} is 16 − 9 = 7. So every vertex lies in a triangle.
4. *Two triangles sharing an edge.* Let a, c be the two vertices not on that edge. They are not adjacent. By 2 they have degree 3; let a', c' be their other neighbours, also of degree 3 by 2 if a' ≠ c'. For U = {a, c}, def = 2. If a' ≠ c' then |R| = 6, e(R) ≥ 10 and the cost is at most 14. If a' = c' then |R| = 5 and the cost is at most 20 − 7 = 13.

So the vertices of G split into disjoint triangles. Let H be the multigraph with the triangles as nodes and the remaining edges of G as edges. H is connected, has no loops, and each node has degree δ = 3 or δ = 1. For a set W of nodes with t nodes and e_W inner edges, let G[W] be the induced subgraph of G and

x(W) = 7·def(G[W]) − (9t + Σ_W δ − 3e_W).

If no node outside W has two or more edges to W, then x(W) ≥ 0 excludes G: with U the vertices of W, D = Σδ − 2e_W edges leave W, their outer ends lie in D different triangles, |R| = 3t + D, e(R) = 3t + e_W + 3D, and the cost is 9t + Σδ − 3e_W. The same holds if W is all of H.

*Adding a node T with exactly two edges to W raises x by at least 1.* Fix the states of the two attached vertices of T (4 ways). They and the outside determine the third vertex, and W has at most N(G[W]) fixed points. So N grows by a factor at most 4, def by at least 1, and the subtracted term by 9 + 3 − 6 = 6. *Adding a node with three edges to W lowers x by at most 3*: the factor is at most 8 and the subtracted term grows by 3.

Start with W as follows (values of N below are exact computer results or bounds).

- A. H has a node of degree 1: that node and its neighbour. N ≤ 9, x ≥ 0.8 (if the neighbour also has degree 1, W = H and x > 0).
- B. H has a triple edge: G is the prism, N = 9, fine. H has a double edge: its two nodes, N ≤ 9, x ≥ 1.8.
- C. Otherwise H has a triangle: its nodes, N ≤ 27, x ≥ 2.7.
- D. Otherwise H has a 4-cycle: its nodes, N ≤ 81, x ≥ 3.6.
- E. Otherwise a node and its three neighbours, N ≤ 81, x ≥ 0.6. No outside node has two edges to W.

Then add nodes with exactly two edges to W as long as there are any. This contradicts minimality unless a node with three edges to W appears. At most 2 edges leave W in cases A and B, and each addition lowers the number of leaving edges by 1. In case C it can only happen at the start, and then H = K_4; for this G, N = 81 < 2^{54/7} = 210.1…. In case D it cannot happen at the start, since H has no triangle, so it happens after one addition, and then W becomes all of H with x ≥ 3.6 + 1 − 3 > 0. ∎

*Computed inputs.* N ≤ 9, 27, 81 for two triangles joined by an edge, three in a path and four in a star (`tree.py`, exhaustive over threshold functions). N ≤ 9 for the prism, which contains the double-edge case, N ≤ 27 for three triangles with four joining edges, which contains case C, N ≤ 81 for case D (`fixed_points.py`, `three_triangles.py`, `big.py`, SAT; `ring.py`, transfer matrices). For H = K_4, two different SAT encodings give N ≤ 210 (`big.py`, `k4b.py`), which is all the proof needs; a separate exact computation gives N = 81. As a test, the first claim was also checked directly for all connected graphs of maximum degree at most 3 with n ≤ 8 (`sub.py`).

**Complete graphs.** A threshold network on n neurons with no self-loops has at most C(n, ⌊n/2⌋) fixed points, also for asymmetric weights. Spink states this for quadratic functions, but his Theorem 3 (arXiv:1310.1570) allows an arbitrary set S_i for each i, and with S_i = {j : w_{ij} > 0} it gives the asymmetric case directly.

**Conjecture [computed for small n; Theorem 4 is an asymptotic form].** Let φ(d) = 1 − log₂C(d+1, ⌊(d+1)/2⌋)/(d+1). For every threshold network, log₂(number of fixed points) ≤ n − Σ_v φ(o_v), where o_v is the number of outputs of v. Disjoint unions of cliques with connections in both directions give equality. This would be an analogue of the Caro–Wei bound for independent sets. It holds for all undirected graphs with n ≤ 7 (`degree_conjecture.py`, connected graphs suffice because components multiply) and for all directed graphs with n ≤ 5 (`digraph.py`). For those directed graphs the same inequality also holds with the number of inputs in place of o_v. The upper bounds in both checks rely on the SAT solver CaDiCaL.
