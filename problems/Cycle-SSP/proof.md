# Every spectrum of a cycle is realized with the strong spectral property

## Statement

Let n >= 3 and let C_n be the cycle on the vertices 0, 1, ..., n-1. S(C_n) is the set of real symmetric n x n matrices whose off-diagonal entry (i,j) is nonzero exactly when ij is an edge; the diagonal is free. S''(C_n) is the subset with negative off-diagonal entries on the edges (written S with two dots in [LL]). A has the strong spectral property (SSP) if X = 0 is the only real symmetric X with zero diagonal, zero entries on the edges, and AX = XA.

For A in S(C_n) let B(A) be the product of the n edge entries. List eigenvalues in decreasing order, l_1 >= ... >= l_n.

**Theorem.** Let L = (l_1 >= ... >= l_n) and e = 1 or -1. The following are equivalent.
1. L is the spectrum of some A in S(C_n) with sign B(A) = e.
2. L is the spectrum of some A in S(C_n) with sign B(A) = e that has the SSP.
3. l_i > l_{i+1} for all odd i < n if e = 1, and for all even i < n if e = -1.

**Corollary.** Every spectrum that occurs in S(C_n) occurs in S(C_n) with the SSP. Every spectrum that occurs in S''(C_n) occurs in S''(C_n) with the SSP.

The corollary answers both questions at the end of [LL, Section 5]. The equivalence of 1 and 3 is known: for S''(C_n) it is Ferguson's theorem [F], quoted as Theorem 1.6 in [LL]. The construction below is the classical one for periodic Jacobi matrices. The new part is the SSP.

*Proof of the corollary.* The first sentence is 1 => 2. For the second, conjugating by a diagonal matrix with entries +-1 changes signs of edge entries, keeps B(A), the spectrum and the SSP, and can give the edge entries any signs with the same product. So A is conjugate in this way to a matrix in S''(C_n) exactly when sign B(A) = (-1)^n. Apply 1 => 2 with e = (-1)^n. []

## Coordinates

Let A be in S(C_n), with diagonal entries a_0, ..., a_{n-1} and edge entries b_1 (edge 01), b_2 (edge 12), ..., b_n (edge n-1,0). By a sign change as above we may assume b_1, ..., b_{n-1} > 0; then sign b_n = sign B, B = b_1 ... b_n. Delete vertex 0. The rest is a Jacobi matrix J of size n-1, with distinct eigenvalues mu_1 > ... > mu_{n-1} and orthonormal eigenvectors q_1, ..., q_{n-1}. Put Q(x) = prod (x - mu_i) and Q_i = Q'(mu_i), which has sign (-1)^{i-1}.

The first and last entries of q_i are nonzero, and

    q_i(first) q_i(last) = b_2 ... b_{n-1} / Q_i

(the corner entry of the adjugate of xI - J is b_2 ... b_{n-1}; compare residues at mu_i). Put f_i = b_1 q_i(first), g_i = b_n q_i(last), h_i = f_i + g_i. Then f_i is not 0 and

    (1)   f_i g_i = B / Q_i.

In the orthonormal basis e_0, q_1, ..., q_{n-1} the matrix A becomes

    (2)   M = [ a_0, h^T ; h, diag(mu_1, ..., mu_{n-1}) ],    M = U A U^T with U orthogonal.

With P(x) = det(xI - A) this gives

    (3)   P(x) = (x - a_0) Q(x) - sum_i h_i^2 Q(x)/(x - mu_i),   so   P(mu_i) = -h_i^2 Q_i.

*Conversely*, take any mu_1 > ... > mu_{n-1}, any nonzero f_1, ..., f_{n-1}, any a_0 and any B not 0. Put b_1 = |f| (Euclidean norm). There is exactly one Jacobi matrix J with eigenvalues mu_i, positive off-diagonal entries, and unit eigenvectors q_i with first entries f_i/b_1. (Apply the Lanczos process to diag(mu) and the vector f/b_1.) Then b_n := B/(b_1 ... b_{n-1}) defines a matrix A in S(C_n) with these data, and (1)-(3) hold with g_i = B/(f_i Q_i). The entries of A are smooth functions of (a_0, mu, f, B), and so are the entries of a suitable orthogonal U with M = U A U^T.

## 1 => 3

Let A be as above. If l_i = l_{i+1}, then mu_i = l_i by interlacing. So P(mu_i) = 0, h_i = 0 by (3), and g_i = -f_i. By (1), B/Q_i = -f_i^2 < 0, so sign B = -(-1)^{i-1} = (-1)^i. Hence i is even if e = 1 and odd if e = -1. []

## 3 => 2

**Construction.** Let L satisfy 3 and put D = { i : l_i = l_{i+1} }. By 3, D contains only even i if e = 1 and only odd i if e = -1; in particular no eigenvalue is repeated three times. For i in D put mu_i = l_i. For i not in D choose any mu_i with l_{i+1} < mu_i < l_i. Then mu_1 > ... > mu_{n-1}: two neighbours could only be equal if i and i+1 were both in D.

Let P(x) = prod (x - l_j), and Q, Q_i as above. For i not in D, P(mu_i) has sign (-1)^i, so -P(mu_i)/Q_i > 0. Put h_i = sqrt(-P(mu_i)/Q_i) for all i. So h_i = 0 for i in D and h_i > 0 otherwise. Choose B with sign B = e and

    4|B| < |P(mu_i)|  for all i not in D.

(If D is everything, which happens for no n >= 3, there would be no condition.) Let f_i be the larger root of

    t^2 - h_i t + B/Q_i = 0.

Its discriminant is h_i^2 - 4B/Q_i. For i not in D it is positive, since h_i^2 = |P(mu_i)|/|Q_i| > 4|B|/|Q_i|. For i in D it is -4B/Q_i, and e(-1)^{i-1} = -1, so it is positive too. So f_i > 0. The other root is g_i = B/(f_i Q_i), and

    (4)   f_i + g_i = h_i,   f_i - g_i > 0   for every i.

Let a_0 = sum l_j - sum mu_i, and let A be the matrix with data (a_0, mu, f, B). By (3) its characteristic polynomial is monic of degree n, has the same trace coefficient as P, and agrees with P at the n-1 distinct points mu_i. So it equals P: A is in S(C_n), has spectrum L, and sign B(A) = e.

**SSP.** Let X be symmetric, with zero diagonal and zero edge entries, and AX = XA. Put Y = U X U^T. Then Y is symmetric and commutes with M.

Consider any smooth curve A(s) in S(C_n) with A(0) = A obtained by moving the data (a_0, mu, f, B), and the corresponding M(s) = U(s) A(s) U(s)^T, U(0) = U. With the skew matrix W = U'(0) U^T,

    M'(0) = U A'(0) U^T + W M - M W.

Since A'(0) is supported on the diagonal and the edges, tr(X A'(0)) = 0. Since Y commutes with M, tr(Y(WM - MW)) = tr(W(MY - YM)) = 0. Hence

    (5)   tr(Y M'(0)) = 0   for every such curve.

Index the rows of M and Y by 0, 1, ..., n-1. By (2), M depends on the data only through a_0, mu_i and h_i = f_i + B/(f_i Q_i).

- Move only a_0: (5) gives Y_00 = 0.
- Move only f_i: dh_i/df_i = 1 - B/(f_i^2 Q_i) = (f_i - g_i)/f_i, which is not 0 by (4). So (5) gives Y_0i = 0, for every i = 1, ..., n-1.
- Move only mu_i: M'(0) has the entry 1 at (i,i) and otherwise only entries in row and column 0, where Y vanishes. So (5) gives Y_ii = 0.

So Y e_0 = 0. As Y commutes with M, Y vanishes on the span K of e_0, Me_0, M^2 e_0, .... The matrix M is the direct sum of diag(mu_i : i in D) and the bordered matrix on the indices {0} and {i not in D}, in which all h_i are nonzero and the mu_i are distinct; so K contains e_0 and all e_i with i not in D. Therefore Y is zero outside the rows and columns with index in D. There it commutes with diag(mu_i : i in D), whose entries are distinct, so it is diagonal, and its diagonal is zero. So Y = 0 and X = 0. []

2 => 1 is trivial. This proves the theorem.

**Remark.** The proof shows more: a matrix A in S(C_n) has the SSP whenever, for some vertex, f_i is different from g_i for all i and h_i is not 0 for every i with l_i > l_{i+1}. The SSP is not automatic: for the adjacency matrix A of C_n, n >= 4, X = A^2 - 2I is nonzero, has zero diagonal and zero edge entries, and commutes with A.

## References

- [LL] A. Laikhuram and J. C.-H. Lin, Inverse eigenvalue problem for discrete Schroedinger operators of a graph, arXiv:2506.15430.
- [F] W. E. Ferguson, Jr., The construction of Jacobi and periodic Jacobi matrices with prescribed spectra, Math. Comp. 35 (1980), 1203-1220.
