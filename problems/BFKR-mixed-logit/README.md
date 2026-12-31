# Mixed-logit vanishing derivatives (Bajari–Fox–Kim–Ryan)

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** Let P_0 = x and P_{n+1} = x(1 − x)P_n′, so P_n(σ(t)) = σ^{(n)}(t) for the logistic function σ. Conjecture (Bajari, Fox, Kim, Ryan; formal statement in `FormalConjectures/Paper/MixedLogitVanishingDerivatives.lean`, issue #7939): if 0 < x < 1/2 and P_m(x) = P_n(x) = 0, then m = n.

**Prior work.** W. Xie ([Zenodo 10.5281/zenodo.25658545](https://doi.org/10.5281/zenodo.25658545), Lean code at `xiewenhan228-create/sigmoid-vanishing-lean4`) proves the conjecture for n = p, p + 1, 2^r, for consecutive pairs, and for all m, n ≤ 40, and reduces the general case to irreducibility of the half-degree factor W_n below. Irreducibility of the Eulerian polynomials themselves was conjectured long before; A. J. J. Heidrich ([J. Number Theory 18 (1984) 157–168](https://doi.org/10.1016/0022-314X(84)90050-7)) proves it for n = p, p + 1 and 2p − 1 (p an odd prime) and shows a factor of degree at least p − 1 for the largest prime p ≤ n, all by congruences modulo odd primes. We found no overlap between the results below and these two papers.

**Notation.** P_n = x(1 − x)Q_n with Q_n = W_n(s) (n odd) or (1 − 2x)W_n(s) (n even), s = x(1 − x), z = 4s. Write n = 2^r + n″ with 0 ≤ n″ < 2^r, m_e = n mod 2^e, s(·) = binary digit sum and s_p(·) the base-p digit sum, v = 2-adic valuation and v_p the p-adic one, and S(N, k) for Stirling numbers of the second kind.

## Results

**Main new results:** the conjecture for n = 2^r + 1, 2^r + 2 and 2^r + 3 against all smaller m (Corollaries 5, 7 and Theorem 11), and for every pair in which one index is odd and at most 1201 (Theorem 14, which uses Adelberg's estimate). The proofs of the three families use Xie's n = 2^r Eisenstein theorem but not Adelberg's estimate; Theorem 11 also uses a finite computation. Theorem 1 describes the 2-adic Newton polygon of every P_n; Theorem 4 gives p-adic bounds; Theorem 10 shows that W_n has no rational root other than those of W_3 and possibly 1/12.

**Theorem 1 (2-adic Newton polygon of P_n).** P_n(x)/x = Σ_{k=0}^{n} (−1)^k k! S(n + 1, k + 1) x^k. Its 2-adic Newton polygon has the vertices
(0, 0), (1, 0), then (1 + 2m_{j+1}, 2m_{j+1} − s(m_{j+1})) for each binary digit j < r of n that equals 1, in increasing order, and finally (n, n − s(n)).
So, apart from the root x = 1, each such digit j contributes 2^{j+1} roots with v(x) = −(1 − 2^{−(j+1)}), and all other roots have v(x) = −1.

*Proof.* Lower bound: Adelberg's shifted almost-minimum-zero estimate ([arXiv:1912.01090](https://arxiv.org/abs/1912.01090), estimate (1.4)), v(S(N, k)) ≥ s(k − 1) − s(N − 1) + #(common binary digits of N − 1 and N − k), gives v(k! S(n + 1, k + 1)) ≥ F(k) := k − s(n) + s(n AND (n − k)). For e = 1, …, r put q = 2^e, m = m_e, n = Aq + m, n − k = Bq + b with 0 ≤ b < q. Then s(n) − s(n AND (n − k)) = s(m) − s(m AND b) + d, where d counts the binary digits of A not in B. Since B ≤ A, comparing at the top differing digit gives A − B ≥ 2d − 1 ≥ d. If m + b < q this gives F(k) ≥ k − 1 − s(m) − ⌊(k − 1 − 2m)/q⌋; if m + b ≥ q then m AND b ≠ 0 and the same bound follows. Since ⌊y⌋ ≤ y, every point lies on or above the line of slope 1 − 2^{−e} through (1 + 2m_e, 2m_e − s(m_e)); together with F(k) ≥ k − s(n) and v ≥ 0 these are the edge lines of the claimed polygon.
Vertices: modulo 2, Σ_N S(N, k)t^N = t^k / Π_{i ≤ k}(1 − it) ≡ t^k (1 − t)^{−⌈k/2⌉}, so S(N, k) ≡ C(N − ⌊k/2⌋ − 1, ⌈k/2⌉ − 1). At k = 2m_e + 2, N = n + 1 this is C(Aq − 1, m_e), which is odd by Lucas because Aq − 1 ends in e binary ones and m_e < q. Hence v((2m_e + 1)! S(n + 1, 2m_e + 2)) = 2m_e − s(m_e), on the polygon. The end points use S(N, 1) = 1, S(N, 2) = 2^{N−1} − 1 and S(N, N) = 1. ∎

**Corollary 2 (2-adic factorization of W_n).** In the variable z, W_n factors over Q_2 as
W_n = (Π_j g_j) · B_n,
one factor g_j for each binary digit j < r of n equal to 1: g_j has degree 2^j, all its roots have v(z) = 2^{−j}, so it is irreducible and totally ramified. The roots of B_n are 2-adic units, and deg B_n = ⌊(n − 1)/2⌋ − n″. B_n is constant exactly when n = 2^{r+1} − 1 or n = 2^{r+1} − 2.
(From Theorem 1 via v(z) = 2 + 2v(x), pairing the roots x and 1 − x.)

**Proposition 3 (2-adic factorization of W_{2^r+1}).** Let r ≥ 2, w = 1 − z, L = 2^{r−1} − 1, and E_r(w) = Σ e_k w^k = W_{2^r}. Xie proves e_L odd, e_k even for k < L, and e_0 ≡ 2 (mod 4). The recursion gives W_{2^r+1} = −½[(1 − 3w)E_r + 2w(1 − w)E_r′], so the coefficient of w^k in 2W_{2^r+1} is −(2k + 1)(e_k − e_{k−1}). The 2-adic Newton polygon of 2W_{2^r+1} in w therefore has vertices (0, 1), (L, 0), (L + 1, 0): over Q_2, W_{2^r+1} = (linear) × (irreducible of degree L).

**Theorem 4 (p-adic bounds).** (a) For every prime p and all n, k: v_p(k! S(n + 1, k + 1)) ≥ (k − s_p(n))/(p − 1). Hence every root of P_n satisfies v_p(x) ≥ −1/(p − 1).
(b) Let p ≥ 5, and suppose (p − 1) | (n − 1) if n is odd, or (p − 1) | (n − 2) if n is even. Then every root z of W_n satisfies −2/(p − 1) ≤ v_p(z) < 0. In particular W_n has no root in Q_p, and every irreducible factor of W_n over Q has degree at least (p − 1)/2.

*Proof.* (a) k! S(n + 1, k + 1) = Δ^k (x + 1)^n at x = 0 = n! [t^n] e^t (e^t − 1)^k. The coefficient of t^M in (e^t − 1)^k is a sum of products 1/(m_1! ⋯ m_k!) with Σm_i = M, each of valuation ≥ −(M − k)/(p − 1); the coefficient of t^j in e^t is 1/j!, of valuation ≥ −j/(p − 1). So the coefficient of t^n has valuation ≥ −(n − k)/(p − 1), and multiplying by n! (valuation (n − s_p(n))/(p − 1)) gives the bound. The points of the Newton polygon of P_n/x lie on or above the line of slope 1/(p − 1) through its last point (n, v_p(n!)), so no slope exceeds 1/(p − 1).
(b) Write N = n + 1 ≡ 2 (mod p − 1). By Fermat, i^N ≡ i^2 (mod p) for every integer i, so for 3 ≤ K ≤ p − 1, K! S(N, K) = Σ_i (−1)^{K−i} C(K, i) i^N ≡ K! S(2, K) = 0 (mod p). For K = p, modulo p^2 only the terms 1 ≤ i ≤ p − 1 survive and C(p, i) ≡ p(−1)^{i−1}/i, so p! S(N, p) ≡ p Σ_{i=1}^{p−1} i^{N−1} ≡ 0 (mod p^2), because (p − 1) does not divide N − 1 = n. Hence p divides k! S(n + 1, k + 1) for 2 ≤ k ≤ n (for k ≥ p because of k!), while the coefficients for k = 0, 1 are 1 and 2^n − 1 ≡ 1 (mod p). So the Newton polygon of P_n/x is flat on [0, 1] and has positive slopes after that, at most 1/(p − 1) by (a). The flat piece is the root x = 1; every other root has −1/(p − 1) ≤ v_p(x) < 0, so v_p(1 − x) = v_p(x) and v_p(z) = 2v_p(x) ∈ [−2/(p − 1), 0). For even n, N ≡ 3 (mod p − 1) and the same computation gives K! S(N, K) ≡ K! S(3, K) (mod p), which vanishes for 4 ≤ K ≤ p − 1 and is the unit 6 for K = 3; the case K = p goes as before since (p − 1) does not divide n. Now the coefficients for k = 0, 1, 2 are units (2^n − 1 ≡ 3) and all later ones are divisible by p, so the flat part has length 2 and consists of the roots x = 1 and x = 1/2; the rest is as for odd n.
Such a valuation is never an integer, and its denominator is at least (p − 1)/2, which bounds the ramification index, hence the degree, of every irreducible factor over Q_p. ∎

**Corollary 5 (new family).** For every r ≥ 2, W_{2^r+1} is irreducible over Q. Hence the conjecture holds for n = 2^r + 1 against every m < n: there is no x in (0, 1/2) with P_m(x) = P_{2^r+1}(x) = 0 and m < 2^r + 1.

*Proof.* n = 2^r + 1 satisfies 4 | n − 1, so by Theorem 4(b) with p = 5, W_n has no factor of degree 1 over Q_5, hence none over Q. By Proposition 3 the only proper factorizations over Q_2 have a factor of degree 1 or L with cofactor of degree L or 1, so W_n is irreducible over Q. If P_m(x_0) = P_n(x_0) = 0 with x_0 in (0, 1/2), then s_0 = x_0(1 − x_0) is a root of W_m (x_0 ≠ 1/2), so the irreducible W_n divides W_m; but deg W_m = ⌊(m − 1)/2⌋ < (n − 1)/2 = deg W_n for m < n. ∎

**Proposition 6 (2-adic factorization of W_{2^r+2}).** Let r ≥ 3, with e_k and L as in Proposition 3. Then e_1 ≡ 2 (mod 4), and over Q_2, W_{2^r+2} = (irreducible of degree L − 1) × (a factor of degree 2).

*Proof.* Put n = 2^r and y = tanh(t/2), so w = y^2, x = σ(t) and P_n(σ(t)) = σ^{(n)}(t) = 2^{−n−2} τ_{n+1}t + 2^{−n−4} τ_{n+3} t^3/6 + …, where τ_m = tanh^{(m)}(0) = ±T_m (tangent numbers). Also P_n = x(1 − x)(1 − 2x)E_r(w) = −¼(y − y^3)(e_0 + e_1 y^2 + …). Comparing the coefficients of t and t^3 gives e_0 = −2^{1−n} τ_{n+1} and e_1 = (4e_0 − 2^{−n} τ_{n+3})/3. Since T_m = 2^{m+1}(2^{m+1} − 1)|B_{m+1}|/(m + 1) and v_2(B_{m+1}) = −1 (von Staudt–Clausen), v_2(T_m) = m − v_2(m + 1) for odd m; hence v_2(e_0) = 1 and v_2(2^{−n} τ_{n+3}) = 1 (as v_2(2^r + 4) = 2), so v_2(e_1) = 1.
The recursion gives W_{2^r+2} = G − (1 − w)G′ with G = W_{2^r+1}, so with d_k = e_k − e_{k−1} the coefficient of w^k in 2W_{2^r+2} is (k + 1)[(2k + 3)d_{k+1} − (2k + 1)d_k]. For k = 0 this is 3e_1 − 4e_0, of valuation 1; for 1 ≤ k ≤ L − 2 both d's are even; for k = L − 1 the bracket is odd (d_L odd, d_{L−1} even) and L is odd; for k = L + 1 it is (L + 2)(2L + 3)e_L, odd. So the Newton polygon of 2W_{2^r+2} in w has vertices (0, 1), (L − 1, 0), (L + 1, 0). ∎

**Corollary 7 (second new family).** For every r ≥ 2, W_{2^r+2} is irreducible over Q, so the conjecture holds for n = 2^r + 2 against every m < n.

*Proof.* r = 2, 3 (n = 6, 10) are in Xie's range. For r ≥ 4, take p = 17 in Theorem 4(b) (16 divides n − 2 = 2^r): every factor over Q has degree ≥ 8, so by Proposition 6 a proper factorization would need a factor of degree ≤ 2. For m < n − 1, deg W_m < deg W_n = 2^{r−1} as before; m = n − 1 is the consecutive case proved by Xie. ∎

**Proposition 8 (2-adic factorization of W_{2^r+3}).** For r ≥ 3, over Q_2, W_{2^r+3} = (irreducible of degree L − 1) × (a factor of degree 3).

*Proof.* Two more steps of the recursion give the coefficient of w^k in 4W_{2^r+3} as k(2k − 1)(2k + 1)e_{k−2} − (2k + 1)(6k^2 + 3k + 1)e_{k−1} + (2k + 1)(6k^2 + 9k + 4)e_k − (k + 1)(2k + 1)(2k + 3)e_{k+1}. For k = 0 this is 4e_0 − 3e_1, of valuation 1 by Proposition 6; for 1 ≤ k ≤ L − 2 every e involved is even; for k = L − 1 the last term is odd and the others even. So the Newton polygon of 4W_{2^r+3} in w has vertices (0, 1), (L − 1, 0), (L + 2, 0). ∎

**Theorem 10 (rational roots).** (a) A rational root of any W_n is 1/6 or 1/12. (b) W_n(1/6) ≠ 0 for every n ≠ 3 (W_3 = 1 − 6s). More precisely, under t = −s/(1 − 4s) the value at s = 1/6 is f(n) = Γ_n(−1/2), and v_2(f(n)) = 0 for even n ≥ 4 and 1 for odd n ≥ 5. Part (b) uses Theorem 1, so it relies on Adelberg's estimate.

*Proof.* (a) W_n(0) = 1, so y = 1/s is an algebraic integer for every root s, and the roots are real in (0, 1/4] (the Eulerian roots are real and negative). A rational root is therefore s = 1/b with b ≥ 4. By Theorem 4(a), v_q(s) ≥ −2/(q − 1), so q ≥ 5 does not divide b, v_3(b) ≤ 1 and v_2(b) ≤ 2. This leaves b ∈ {4, 6, 12}, and b = 4 is excluded because W_n(1/4) ≠ 0: t = −1 is at most a simple root of the Eulerian polynomial A_n, and for even n it is accounted for by the factor 1 − 2x.
(b) Frobenius' formula A_n(u) = Σ_k k! S(n, k)(u − 1)^{n−k} at the corresponding u gives f(n) = Σ_k k! S(n, k)(−√3)^{n−k} ((√3 + 1)/2)^{k−1} in Q_2(√3), where v_2((√3 + 1)/2) = −1/2. Theorem 1 applied to P_{n−1} gives v_2((k − 1)! S(n, k)) ≥ i − 1 − log_2 i with i = k − 1. The reason is that every vertex of the polygon lies on or above this convex function. So every term with k ≥ 14 has valuation ≥ 3/2. The remaining terms, k ≤ 13, depend on k! S(n, k) = Σ_j (−1)^{k−j} C(k, j) j^n and on 3^m only modulo 2^8. For n ≥ 8 these are periodic in n with period 128. Hence f(n) modulo 2^{3/2} is periodic with period 128 for n ≥ 8, and a check of f(n) mod 4 for 4 ≤ n ≤ 137 proves (b). ∎

In particular the conjecture holds for the pair (3, n) for every n ≠ 3. The only root of P_3 in (0, 1/2) has s = 1/6, and the factor 1 − 2x of P_n for even n has no root in the open interval. The same question for the pair (4, n) is the case s = 1/12 below.

For s = 1/12 only a partial result is proved. Whether p divides g(n) = Γ_n(−1/8) depends only on n mod (p − 1) (Lemma 12 below), and for 14 primes p < 300 its only zero class mod p − 1 is n ≡ 4. So W_n(1/12) = 0 with n ≠ 4 would force n ≡ 4 (mod 11339950811904). Numerically W_n(1/12) ≠ 0 for 5 ≤ n < 2000.

**Theorem 11 (third new family).** For every r ≥ 2, W_{2^r+3} is irreducible over Q, so the conjecture holds for n = 2^r + 3 against every m < n.

*Proof.* r = 2 (n = 7) is in Xie's range. Let r ≥ 3 and suppose W_n = F · G over Q, where F contains the 2-adic factor of degree L − 1 from Proposition 8. Then G has degree e ≤ 3. Its roots are among the three roots with v_2(w) = 0, so we may take G irreducible.
By the proof of Theorem 10(a), the numbers y = 1/s over the roots of G are totally real algebraic integers ≥ 4, and v_q(y) ≤ 2/(q − 1) for every prime q. So their product is 2^a 3^b 5^c 7^d with a ≤ 2e, b ≤ e, c ≤ e/2 and d ≤ e/3. Writing y_i = 4 + u_i with u_i ≥ 0 bounds the coefficients, and leaves 151 irreducible monic candidates for the y-polynomial of G.
- e = 1: the candidates are y = 4, 6, 12. y = 4 is excluded as in Theorem 10(a). y = 12 is excluded because w = 2/3 has v_2(w) = 1.
- Every other candidate is excluded by one prime p with 7 ≤ p < 200 and a root y_0 of the candidate mod p, by showing that W_{2^r+3}(1/y_0) ≢ 0 (mod p) for all r ≥ 3. This is a finite check because of the following lemma.

  **Lemma 12.** For every prime p and every s_0 ∈ F_p (or F_{p^2}), W_n(s_0) mod p depends only on n mod (p − 1), for n ≥ 1.
  *Proof.* P_n = D^n x with D = x(1 − x) d/dx. In characteristic p, D^p is again a derivation (Leibniz rule, since p divides C(p, i) for 0 < i < p). Also D^p x = P_p ≡ x − x^2 (mod p), because S(p + 1, k) ≡ 0 for 3 ≤ k ≤ p. So D^p and D agree on x, hence on F_p[x], and D^{n+p−1} x = D^n x for n ≥ 1. ∎

  So only the residues 2^r + 3 mod (p − 1) matter. The script computes D^{2^r+3} x at a root θ of θ^2 − θ + 1/y_0 by repeated squaring of the p × p matrix of D over F_p[x^p]. A second script evaluates W_n(1/y_0) mod p directly at one representative n of each residue class.
- The candidates W̃_5 and W̃_7 (the reversed W_5, W_7) appear in the list. Their only zeros are at r = 1 (p = 13) and r = 2 (p = 17), that is at n = 5 and n = 7 themselves.
Hence G = 1. ∎

These families overlap earlier results only at isolated n: Xie's Fermat-periodicity theorem for n = 1 + q(p − 1) and 2 + q(p − 1) only treats m < p, and the cases n = p, p + 1, 2p − 1 (Heidrich; the first two also Xie) occur here only when 2^r + 1, 2^{r−1} + 1 or 2^r + 3 is prime. For n = 2^r + 3 this happens at r = 2, 3, 4, 6, 7 (n = 7, 11, 19, 67, 131), and n = 35 (r = 5) is within Xie's range m, n ≤ 40. So the first case of Theorem 11 not covered before is r = 8 (n = 259 = 7 · 37). PARI `polisirreducible` agrees for r ≤ 10 (2^r + 1 and 2^r + 3) and r ≤ 9 (2^r + 2).

**Consequence of Corollary 2 for general pairs.** If P_m and P_n (m ≠ n) had a common root in (0, 1/2), its minimal polynomial f in z divides W_m and W_n. Over Q_2 either f divides B_m and B_n, or f contains a whole factor g_j that is the same for m and n, for a digit j < r that is 1 in both. When n = 2^{r+1} − 1 or 2^{r+1} − 2, only the second case is possible.

**Proposition 13 (the root of g_0).** For odd n ≥ 3, W_n(1/2) = τ_n = tanh^{(n)}(0). Hence the root z_n of g_0 satisfies v(z_n − 2) = n + 1 − v(n + 1). This relies on Adelberg's estimate through Corollary 2.

*Proof.* At x = (1 + i)/2 we have s = 1/2, and σ(t) = x for t = iπ/2. From tanh(iπ/4 + u/2) = (i + T)/(1 + iT) with T = tanh(u/2), one gets σ(iπ/2 + u) = 1/2 + (tanh u + i sech u)/2. Since sech is even, P_n(x) = σ^{(n)}(iπ/2) = τ_n/2 for odd n, so W_n(1/2) = P_n(x)/(x(1 − x)) = τ_n.
On the other side, W_n(1/2) = a_d Π_i (2 − z_i)/4, where d = (n − 1)/2 and a_d = ±n!. By Corollary 2:
- the root z_n contributes v(2 − z_n);
- each g_j with j ≥ 1 contributes 2^j · 2^{−j} = 1, and there are s(n) − 2 such j;
- the unit roots contribute 0.
So n − v(n + 1) = v(τ_n) = (n − s(n)) + v(2 − z_n) + (s(n) − 2) − (n − 1), which gives the claim. ∎

So the g_0 factors of W_m and W_n (m < n, both odd) are different unless m + 1 − v(m + 1) = n + 1 − v(n + 1). This can only happen when n − m = v(n + 1) − v(m + 1) ≤ log_2(n + 1). For n < 200 these exceptional pairs are (5, 7), (21, 23), (37, 39), (53, 55), (59, 63), (69, 71), (85, 87), (101, 103), (117, 119), (121, 127), (133, 135), (149, 151), (165, 167), (181, 183), (187, 191) and (197, 199). In each of them, the unit parts of z_m − 2 and z_n − 2 already differ within the first 7 binary digits.

**Theorem 14 (odd m against all n).** Let m be odd and suppose W_m is irreducible over Q. Then P_m and P_n have no common root in (0, 1/2) for every n ≠ m, except possibly for the n with n + 1 − v(n + 1) = m + 1 − v(m + 1); such n are odd and satisfy |n − m| ≤ log_2(n + 1). W_n is irreducible for all 3 ≤ n ≤ 800 and for all odd n ≤ 1201 (PARI). In addition, the 60 exceptional pairs with n < 820 have z_m ≠ z_n, by a 2-adic Newton computation to 3n + 100 bits; the roots differ 1 to 8 binary digits beyond v(z_m − 2). Hence the conjecture holds for every pair (m, n) with m odd and 3 ≤ m ≤ 1201, and n arbitrary. For m ≤ 1201 every exceptional partner n is odd and also ≤ 1201. This relies on Adelberg's estimate through Corollary 2.

*Proof.* A common root gives a common irreducible factor of W_m and W_n, which is W_m itself. By Corollary 2, W_m has exactly one root with v(z) = 1, namely z_m, and W_n has one exactly when n is odd, namely z_n. So W_m | W_n forces n odd and z_m = z_n, and then Proposition 13 gives n + 1 − v(n + 1) = m + 1 − v(m + 1). If such an n also has W_n irreducible, a common factor would be W_m = W_n, which is impossible because deg W_n ≠ deg W_m for odd n ≠ m. So the 2-adic check of exceptional pairs is only an independent second argument. The range in the theorem needs nothing beyond the irreducibility of W_k for odd k up to the bound plus about log_2 of it. ∎

Together with Xie's reduction, this means: if W_m is irreducible for every odd m, then the conjecture holds for every pair with at least one odd index.

## What is checked numerically only

- **Conjecture (structure of B_n).** Let A_n(u) = Σ_j γ_{n,j} u^j (1 + u)^{n−1−2j} be the γ-expansion of the Eulerian polynomial, Γ_n(t) = Σ_j γ_{n,j} t^j; this is W_n after the change of variable t = −s/(1 − 4s), and γ_{n+1,j} = (j + 1)γ_{n,j} + 2(n + 1 − 2j)γ_{n,j−1}. For odd n = 2^r + n″ the 2-adic Newton polygon of Γ_n is the lower convex hull of the path that starts at (0, 0), passes through (m, 2m − s(m)) for m = n″ mod 2^{j+1}, j running over the 1-digits of n″ (this part is Theorem 1), and then, writing D = (2^r − 1 − n″)/2 with r binary digits, takes one step (R, 2R + g) for each maximal run of 1s of D, from the highest run down, where R is the value of the run and g the number of 0s just above it. Checked for odd n < 401 (`conjC_check.py`). Equivalently, the roots of B_n have 2-adic valuations in w = (1 − 2x)^2 read off the runs of 0s in n″; for even n the w-polygon equals that of n + 1 (checked n ≤ 512).
- For odd m < n < 70, the degree-1 factors g_0 of W_m and W_n have different roots (they agree in fewer than 300 binary digits), and for n < 66 the degree-2 factors g_1 also differ. (Proposition 13 explains most of this.)
- A proof that the g_j differ for different m and n would settle the conjecture for every pair with n = 2^{r+1} − 1 or 2^{r+1} − 2. Deng's method for Legendre polynomials (arXiv:2609.22330) uses a differential equation that has no analogue here.

## Files

- `verify.py` (Python 3 with sympy, about 20 s) checks: the formula for P_n (n ≤ 15); Adelberg's estimate for N ≤ 400; that the Newton polygon of P_n/x is the one in Theorem 1 for n < 400; the digit inequality in the proof for n ≤ 400; the parity formula for N ≤ 400; the identity in Proposition 3 for r ≤ 7; the bound in Theorem 4(a) for n ≤ 200 and p = 3, 5, 7, 11; the divisibility in the proof of Theorem 4(b) for n < 400 (odd and even cases); the formulas for e_0, e_1 and v_2(e_1) = 1 for r ≤ 6; and the Newton polygons of Propositions 6 and 8 for r ≤ 6.
- `rational_root_check.py` (Python 3, a few seconds) checks Theorem 10(b): the tail bound, agreement of the k ≤ 13 head with f(n) to 2-adic valuation 3/2 for n < 260, the period of j^n mod 2^8, and f(n) mod 4 for 4 ≤ n ≤ 137. `rational_root_g_modp.py` gives the mod-p data for s = 1/12.
- `w2r3_check.py` (Python 3 with numpy and sympy, about 60 s) runs the candidate enumeration and the mod-p exclusion in Theorem 11; its output is in `w2r3_check.out`. `w2r3_check_fermat.py` (a few seconds) re-checks every exclusion in that output independently, by direct evaluation of W_n(1/y_0) mod p at a representative n of each residue class (Lemma 12).
- `g0_roots_check.py` (Python 3, about a minute) computes the roots z_n of g_0 2-adically for odd n < 200 by Newton's method, checks v(z_n − 2) = n + 1 − v(n + 1), and lists the exceptional pairs with the first binary digit where the unit parts differ.
- `irreducible_check.py` (cypari2, about 7 min) checks that W_n is irreducible for 3 ≤ n ≤ 800 and for odd n ≤ 1201. `g0_pairs_check.py` (about 35 min; uses `_W.py`) computes z_n for every exceptional pair with n < 820 and prints v(z_m − z_n); its output is in `g0_pairs_check.out`.
- `conjC_check.py` (Python 3, about 2 s) checks the conjecture above for odd n < 401.
