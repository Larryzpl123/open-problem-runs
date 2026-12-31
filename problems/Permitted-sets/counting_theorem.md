# How many complexes are permitted-set complexes

**Theorem 3.** Let N(n) be the number of labelled complexes on n vertices of the form P(A), A real symmetric n x n with positive diagonal. Then log2 N(n) = (1/2 + o(1)) n^3.

There are at least 2^C(n, n/2) complexes on n vertices, so the realizable ones are a vanishing fraction. The same estimate holds up to isomorphism, since n! = 2^o(n^3).

**Upper bound.** Replacing A by A - tI for small t > 0 keeps P(A) and makes all principal minors nonzero. Then P(A) is determined by the signs of the 2^n principal minors. These are polynomials of degree at most n in k = n(n+1)/2 variables. Warren's theorem bounds the number of sign patterns by (4 e n 2^n / k)^k, whose log2 is n^3/2 + O(n^2 log n).

**Lower bound.** Let f(s) = c + sum_{i,j in s} B_ij be a quadratic polynomial on subsets s of [m], B symmetric, with f(s) nonzero for all s. (Diagonal entries of B give the linear terms.) Let k = floor(log2 m) + 1. Build A on m + k + 1 vertices, for small eta > 0:
- on [m]: A = I + eta B;
- balancing vertices t = 0..k-1: diagonal entry 2^(-t), zero to each other and to [m];
- apex: entry 1 to every other vertex, diagonal entry m + eta c.

For a subset s choose the set T(s) of balancers with sum of 2^t over T(s) equal to m - |s|. For small eta the block on s and T(s) is PD. So s + T(s) + apex is permitted iff the Schur complement at the apex is positive:

m + eta c - 1^T (I + eta B_ss)^{-1} 1 - (m - |s|) = eta (c + sum_{i,j in s} B_ij) + O(eta^2) = eta f(s) + O(eta^2).

For small eta this has the sign of f(s) for all s at once. So different quadratic threshold functions give different complexes. By Baldi and Vershynin (arXiv:1803.10868, Theorem 1.1 with d = 2), log2 of the number of quadratic threshold functions on m variables is (1 - o(1)) m^3/2. Here n = m + O(log m). QED

Check: count_check.py tests the sign claim in exact arithmetic (1104 subsets over 60 random f, no mismatch).

## Networks that need not be symmetric

For a general real matrix A with positive diagonal, let S(A) be the set of s for which every eigenvalue of A_s has positive real part. By Curto, Degeratu and Itskov these are the permitted sets of the network.

**Theorem 4.** For every n >= 15 there is a simplicial complex on n vertices that is not S(A) for any real A, symmetric or not.

*Proof.* Suppose first n = 15.
- Replace A by A - tI with small t > 0. Stable submatrices stay stable. For all but finitely many t, no A_s has an eigenvalue on the imaginary axis. Then S(A) does not change under small perturbations of A.
- By the Routh-Hurwitz criterion, A_s is stable iff its |s| Hurwitz determinants are positive. The m-th one is a polynomial of degree at most m(m+1)/2 <= n^2 in the entries of A, and none of them vanishes identically. So after a small perturbation all of them are nonzero, and S(A) is determined by the signs of at most n 2^n polynomials of degree at most n^2 in n^2 variables.
- Warren's theorem gives at most (4 e n 2^n)^(n^2) sign patterns. For n = 15 this is less than 2^5031.
- There are at least 2^C(15,7) = 2^6435 complexes on 15 vertices: take all sets of size at most 6, any family of 7-sets, and nothing larger.

For n > 15, extend a complex on 15 vertices that is not realizable by isolated vertices. A realization would restrict to one of the smaller complex. QED

So the answer to the question whether every simplicial complex has an exact, not necessarily symmetric, solution is also no. The proof gives no explicit example. F7 itself does have a nonsymmetric realization (asym.py).
