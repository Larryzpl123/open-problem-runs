# Linear dynamics under Dale's law without self-connections

Status: proofs written by Claude, not reviewed by a mathematician. `verify.py` checks the base cases exactly and the constructions numerically.

## Setup

Neurons 1..k are excitatory (E), k+1..n inhibitory (I), 1 <= k <= n-1; s_j = +1 or -1 accordingly.
A real n x n matrix H is **admissible** if H_ii = 0 for all i and s_j H_ij > 0 for all i != j (H_ij is the weight from j to i).
So there are no self-connections, every other pair is connected both ways, and every column has one sign.
Question: which real matrices A are similar to an admissible matrix? Trace(A) = 0 is necessary. Replacing H by -H swaps k and n-k.

## What was known

With self-connections allowed, the matrices are the "striped sign patterns", and McDonald, Olesky, Tsatsomeros and van den Driessche (*On the spectra of striped sign patterns*, Linear Multilinear Algebra 2003) proved that they allow every self-conjugate spectrum. Pereira (*Nilpotent matrices and spectrally arbitrary sign patterns*, ELA 2007) gave a shorter proof through nilpotent matrices, and a version allowing at most n-2 zeros on the diagonal. Reducing to one nilpotent matrix, and testing it through its centralizer (Garnett and Shader, *The nilpotent-centralizer method*, LAA 2011), is therefore an established method; Lemma 1 is that method. We found no treatment of a diagonal that is entirely zero with columns of both signs, and none of similarity classes instead of spectra.

## Results

**Theorem 0 (self-connections allowed; the statement for spectra is the known theorem above).** Every real non-scalar matrix is similar to a matrix with s_j H_ij > 0 for all i, j.

**Theorem 1.** Let n >= 4 and 1 <= k <= n-1. Every real trace-zero matrix whose minimal polynomial equals its characteristic polynomial is similar to an admissible matrix. Hence every conjugation-closed list of n numbers with sum 0 is the spectrum of an admissible matrix.

**Theorem 1'.** For n = 3, k = 2, the achievable characteristic polynomials are exactly x^3 + px + q with p real and q > 0, i.e. det H < 0. For k = 1 the condition is det H > 0.

**Theorem 2.** Let 3 <= k <= n-3. A real trace-zero A is similar to an admissible matrix if and only if every eigenvalue of A has geometric multiplicity at most n-3.

**Theorem 3 (k = 2, n >= 5).** Let g be the largest geometric multiplicity of an eigenvalue of the real trace-zero matrix A.
(a) g >= n-1: not realizable. (b) g = n-2, for the eigenvalue c: realizable if and only if c > 0. (c) g <= n-3 and the minimal polynomial has degree >= 3: realizable. (d) g <= n-3 and the minimal polynomial has degree 2: realizable if and only if A has two real eigenvalues and the positive one has the larger multiplicity.
For n = 4, k = 2, g = 2: realizable if and only if the eigenvalue c with two independent eigenvectors is real and nonzero and A is not similar to diag(c,c,-c,-c).

**Theorem 4 (k = 1, n >= 4).** Let A be real with trace zero, g as above, and d the degree of its minimal polynomial.
(a) d <= 2: not realizable. (b) d = 3: necessary that the three roots of the minimal polynomial, counted as in that polynomial, have negative sum. This is also sufficient when g = n-2. (c) d >= 4 and g <= n-3: realizable.
What remains is sufficiency for d = 3, g <= n-3. For n = 5 and multiplicities (2,2,1), the searches in `search.py` realized all 13 tested spectra (1,1,a,a,-2-2a), listed in `results.txt`.

## Proof of Theorem 0

Since A is not scalar there is x with Ax not a multiple of x, hence y with y.x = 0 and y.Ax != 0; replacing y by -y, y.Ax < 0. GL_n acts transitively on pairs of nonzero (x,y) with y.x = 0, so after a similarity x = (1,...,1) and y_j = s_j c_j with c_j > 0 and sum zero (possible because both signs occur). For P = I - t x y^T, P^{-1} = I + t x y^T and
P^{-1} A P = A + t(x y^T A - A x y^T) - t^2 (y.Ax) x y^T. For large t the last term dominates, and its (i,j) entry has sign s_j.

## Two lemmas

**Lemma 1.** Let n >= 3 and let N be admissible (nilpotent or not). Every trace-zero matrix close enough to N is similar to an admissible matrix with the same k.
*Proof.* Consider (P,H) -> P H P^{-1} from GL_n x {zero-diagonal matrices} to trace-zero matrices, at (I,N). If Y is orthogonal to the image of the derivative under tr(YZ), then Y commutes with N, and Y is diagonal. N_ij != 0 for i != j then gives Y scalar, so the derivative is onto. Nearby matrices are P H P^{-1} with H near N, and admissibility is open among zero-diagonal matrices.

**Lemma 2.** Let d_1 >= d_2 >= ... be the degrees of the invariant factors of A, a partition of n, and N a real nilpotent matrix whose Jordan type is dominated by (d_i). Then N is a limit of matrices similar to t_m A with t_m -> 0+.
*Proof.* A is similar to the direct sum of companion matrices C(p_i), deg p_i = d_i. tC(p) is similar to C(q) where the coefficient of x^{d-j} is multiplied by t^j, so tA has conjugates converging to the nilpotent matrix J with Jordan type (d_i). By the Gerstenhaber-Hesselink theorem N is a limit of conjugates of J. Combine.

The number of invariant factors is the largest geometric multiplicity g, and d_1 is the degree of the minimal polynomial. Being similar to an admissible matrix is unchanged by positive scaling. So:

**Corollary.** If N is an admissible nilpotent matrix whose Jordan type is dominated by (d_i), then A is similar to an admissible matrix.

## Proof of Theorem 1

By the Corollary it suffices to find an admissible N with N^{n-1} != 0 = N^n for every n >= 4 and every k.

*n = 4.* k = 1 and k = 2 (k = 3 is the negative of k = 1 with the neurons relabelled):

    k=1: [0 -5 -1 -1; 5 0 -2 -2; 2 -2 0 -6; 1 -6 -2 0]
    k=2: [0 2 -2 -1; 4 0 -6 -5; 1 2 0 -4; 1/3 1/3 -2 0]

*From n to n+1, adding a neuron of either type.* Let N be such a matrix and j a neuron of the wanted type. Replace j by two copies j, j', each with the input row of j and with half of its output column. The new matrix N' has zeros at (j,j'), (j',j) and correct strict signs elsewhere off the diagonal. It kills e_j - e_j' and acts as N on the complementary invariant subspace where the coordinates j and j' agree, so its Jordan type is (n,1).

Let K be the matrices supported off the diagonal and off (j,j'), (j',j), and L = {[X,N'] + K}. Y is orthogonal to L iff Y commutes with N' and is supported on the diagonal and the two twin positions. Comparing entries (at least two other neurons exist and all their mutual entries are nonzero), Y = d I + c Y_0, where Y_0 is minus the projection onto span(e_j - e_j') along the complementary invariant subspace. So L has codimension one in the trace-zero matrices.

Next, regular nilpotents approach N' transversally to L. In a basis adapted to the (n,1) splitting put Z(m) = [C(p_m), a e_1; b e_n^T, -m], where C(p_m) has subdiagonal ones, p_m(x) = (x^{n+1} - (-m)^{n+1})/(x+m), b = m and a = +-m^n with the sign making ab equal to -(-m)^{n+1}. The characteristic polynomial is (x+m)p_m(x) - ab = x^{n+1}, and e_1 is a cyclic vector because b != 0. So Z(m) is nilpotent of index n+1 for m != 0, Z(0) = N', and tr(Y_0 Z'(0)) = 1.

Let E = e_j e_j'^T + e_j' e_j^T; tr(Y_0 E) = 1. The map (P,K,a) -> P(N' + K + a s_j E)P^{-1} has surjective derivative at (I,0,0), so there are smooth P(m), K(m), a(m) with value Z(m), and a'(0) s_j tr(Y_0 E) = tr(Y_0 Z'(0)) != 0. Hence a(m) > 0 for small m of one sign, and N' + K(m) + a(m) s_j E is admissible and nilpotent of index n+1. Starting at n = 4 with k = 1, 2, 3 this reaches every (n,k) with 1 <= k <= n-1.

## Proof of Theorem 1'

The theorem is about characteristic polynomials. As matrices, exactly the A with that sign of det A and geometric multiplicities 1 are realizable: H - cI has rank at least 2 by the case r <= 1 in the proof of Theorem 2, and A is then determined up to similarity by its characteristic polynomial.

For k = 2 write H = [0 a -b; c 0 -d; e f 0] with positive letters. The characteristic polynomial is x^3 + (be + df - ac)x + (ade + bcf), so q > 0. Conversely take a = b = 1, d = f = t: we need e - c = p - t^2 and e + c = q/t, which has a positive solution for small t.

## Proof of Theorem 2

**Necessity.** Let H be admissible, c real, r = rank(H - cI), H - cI = UV^T with rows u_i, v_i in R^r. Then u_i.v_i = -c and s_j u_i.v_j > 0 for i != j; all u_i are nonzero.
- r = 0 is impossible. If r = 1, all u_i have the same sign (n >= 3), so u_j v_j = -c != 0 has the sign s_j for every j up to a common factor. Both signs occur, a contradiction.
- r = 2, c = 0: for each j the line v_j^perp contains u_j and has all other u_i strictly on one side. So all u_i lie in one pointed cone and each is an extreme ray, with no two parallel. A planar cone has two extreme rays, so n <= 2.
- r = 2, c > 0: for an inhibitory j all u_i, including u_j, satisfy u_i.v_j < 0, so all lie in an open half-plane. For an excitatory j, v_j separates u_j strictly from all the others, so u_j is an extreme ray not shared with another. So k <= 2.
- r = 2, c < 0: apply the previous case to -H: n-k <= 2.

With 3 <= k <= n-3, r <= 2 is impossible for every real c. A non-real eigenvalue has geometric multiplicity at most n/2 <= n-3.

**Sufficiency.** Put the E neurons at k equally spaced angles and the I neurons at n-k equally spaced angles on a circle, all n angles distinct, and

    N_ij = (1/k)(1 - cos(t_i - t_j))        j excitatory
    N_ij = -(1/(n-k))(1 - cos(t_i - t_j))   j inhibitory.

N is admissible. (N^2)_il is the difference between the averages of (1 - cos(t_i - t))(1 - cos(t - t_l)) over the two regular polygons. This is a trigonometric polynomial of degree 2 in t, and both polygons have at least 3 vertices, so both averages equal the average over the circle. So N^2 = 0. N = UV^T with u_i = (1, cos t_i, sin t_i) and v_j a nonzero multiple of (1, -cos t_j, -sin t_j), so N has rank 3 and Jordan type (2,2,2,1^{n-6}). Every partition of n with at most n-3 parts dominates it. Apply the Corollary.

## Proof of Theorem 3

(a) is the case r <= 1 above.

(b) and n = 4. For n >= 5 the eigenvalue c is real, since n-2 > n/2. For n = 4 a non-real c with g = 2 means eigenvalues +-ib, each twice, and H^2 = -b^2 I, which the first step of (d) below excludes. Necessity of c > 0 (n >= 5) and c != 0 (n = 4) is above. Conversely scale to c = 1 and take u_1 = (1,0), u_2 = (0,1), u_i = (x_i, y_i) positive for i >= 3, v_1 = (-1,s), v_2 = (t,-1), v_i = -(p_i,q_i) with p_i, q_i > 0, p_i x_i + q_i y_i = 1. All conditions hold iff s > max x_i/y_i and t > max y_i/x_i. By the necessity argument every realization has this form up to a change of basis of R^2 and scaling. Put a_i = p_i x_i in (0,1), R_i = y_i/x_i, a = sum a_i, N = n-2. Then

    V^T U = [ -1-a    t - sum a_i R_i ;  s - sum (1-a_i)/R_i    -1-N+a ].

The class of H is determined by the class of V^T U. Its trace is -n. If all R_i = 1 and a_i = a/N, the off-diagonal entries take independently all values > 1-a and > 1-N+a. Choosing 1 < a < N, the first can be negative, zero or positive while the second is large, the determinant takes every real value while V^T U is non-scalar. A non-scalar 2 x 2 matrix is determined up to similarity by trace and determinant. The scalar case needs a = N/2 and both off-diagonal entries 0: for N >= 3 take all R_i = 1, a = N/2 > 1. For N = 2, a_1 + a_2 = 1 gives sum a_i R_i < max R_i or R_1 = R_2, and in both cases t > sum a_i R_i, so it is impossible; this is diag(c,c,-c,-c).

(c) It suffices, by the Corollary, to have an admissible nilpotent N with k = 2 and Jordan type (3,2,1^{n-5}): a partition of n with at most n-3 parts and first part >= 3 dominates it. For n = 5 `verify.py` prints an exact rational example. Suppose N = UV^T is such a matrix of size n >= 5, with u_i, v_i in R^3, u_i.v_i = 0, s_j u_i.v_j > 0 for i != j.

*No three u_i are linearly dependent:* three of them in a plane would contradict the planar argument for r = 2, c = 0.

*Splitting an inhibitory neuron j.* Choose h with h.v_j = 0, h not parallel to u_j, and z with z.u_j = 0, z.h = -s_j. For small e replace (u_j, v_j) by
(u_j + e h, (v_j + e z')/2) and (u_j - e h, (v_j - e z'')/2), where z', z'' = z + O(e) are chosen so that each new pair is orthogonal. The two mutual products are -e^2 h.z' and -e^2 h.z'', which have sign s_j. The sum of the matrices v u^T changes by O(e^2) and keeps trace zero. The other n-1 >= 4 pairs can absorb this change: moving them by (P_i u_i, c_i P_i^{-T} v_i) keeps u_i.v_i = 0, and a matrix Y orthogonal to all resulting first-order changes has all these u_i as eigenvectors. Four vectors in R^3, any three independent, force Y scalar. So by the implicit function theorem a correction of size O(e^2) restores V^T U exactly. The new pair is not moved, and all other strict inequalities survive for small e. V^T U is unchanged (nilpotent of rank 1) and U, V keep rank 3, so the new matrix has type (3,2,1^{n-4}) and one more inhibitory neuron.

(d) *Necessity.* Let A^2 = bA + qI. For admissible H with k = 2, (H^2)_12 is the sum over inhibitory j of H_1j H_j2 < 0, and it equals b H_12 with H_12 > 0. So b < 0. If the eigenvalues are not real or A is nilpotent, trace zero gives b = 0, impossible. Otherwise they are p > 0 > -r with multiplicities m, l, mp = lr and b = p - r < 0, so m > l.

*Sufficiency in (d): reduction.* Let l be the smaller multiplicity, belonging to the negative eigenvalue; g <= n-3 gives l >= 3. Put p = l/n < 1/2 and c = 1-p. It suffices to find a real projection Q of rank l with all diagonal entries p, columns 1, 2 negative and the other columns positive off the diagonal: then H = pI - Q is admissible, with eigenvalue p of multiplicity m = n-l and p-1 of multiplicity l, and A is similar to a positive multiple of it.

*The case l = 3.* For n = 8 and n >= 10 the n-2 >= 6 inhibitory neurons can be split into l-1 = 2 groups of sizes t > n/3. Put z = sqrt((p - 1/t)/(1-2p)) for each neuron in a group of size t; the sum of z^2 over all inhibitory neurons is ((n-2)p - 2)/(1-2p) = 1. Let W_ij = [i, j in the same group]/t + (1-2p) z_i z_j, y = sqrt(c(1-2p)) z and

    Q = [ p  -c  y^T ; -c  p  y^T ; -y  -y  W ].

W is the orthogonal projection onto the group-constant vectors orthogonal to z, plus 2-2p times the projection onto z. A direct check gives Q^2 = Q, trace Q = 3, diagonal p and the required signs. For n = 7 and n = 9, `certificates.json` gives a projection R = UV^T with rational U, V, the required signs and diagonal (p, p, s_1 p, s_2 p, ...), where the s_i are positive integers with sum n-2. Replacing inhibitory neuron i by s_i copies, each with the same row and with the column divided by s_i, gives Q: copying in this way keeps a projection of the same rank, and the entries between copies are p > 0.

*The case l >= 4: construction.* Let r = n-l-2; r >= l-1 >= 3 since m > l. We build C = I - Q = X Y^T with rows x_i, y_i in R^{r+2} and Y^T X = I. Treat x_i as a point and y_i as a linear functional on points, so C_ij = y_j(x_i). A point is given by a value of (1, x, w_1, ..., w_r), and functionals are linear in these. The condition Y^T X = I says f = sum_i f(x_i) y_i for every functional f. We need y_i(x_i) = c for all i, y_j > 0 at the other points for j excitatory, and y_j < 0 at the other points for j inhibitory. For inhibitory j write y_j = -h_j; so h_j(x_j) = -c and h_j > 0 at the other points.

Points. The excitatory neurons are e_+ and e_-, at (1, +-1, 0, ..., 0). There are r inhibitory "tops" T_k, the k-th at (0, 0; w_k = 1, other w = 0). The other l inhibitory neurons lie in the plane w_1 = ... = w_r = w and are written (x, w). Of these, two are "big", B_+ and B_-, and l-2 >= 2 are "small", split into a + arm and a - arm, each with at least one member. The + side is

- B_+ at (1+xi, eta), h = B(1-x+w) + mu, eta = xi - (mu+c)/B;
- small j = 1, ..., s at (1-u_j, -(u_j-k_j)), h_j = b_j(1-x) + t + g_j w, k_j = t/b_j, g_j = (c + b_j u_j + t)/(u_j - k_j).

Here a coefficient g of w means g/r on each of w_1, ..., w_r. The - side is the mirror image x -> -x, with its own parameters, marked by a prime; mu, t are common. By construction h(own point) = -c for all of these.

Parameters, in this order. t > 0 with t <= (1-2p)/(10 l). On each arm: u_1 <= t(1-2p)/(10 n), u_{j+1} = u_j t/10, b_1 u_1 >= 100/t, b_{j+1} = 100 b_j/t^2. Then xi = xi' tends to 0 and mu = xi^2, with B and B' given by

    xi (2B + mu)/2 = p + sum_{+ arm} u_j(2b_j + t)/2 + sum_{- arm} (2 - u_j) t/2 + (2 + xi) mu/2,

and the mirror equation for B'. As xi -> 0, xi B tends to tau = p + sum_{+} u_j(2b_j+t)/2 + sum_{-}(2-u_j)t/2 >= 100/t, eta B tends to tau - c, and eta/xi tends to 1 - c/tau, which lies in (0,1). In particular B -> infinity. All the inequalities below are strict in the limit xi -> 0 or have the stated leading term, so they hold for small xi.

The remaining functionals. Let f_+ = (1+x)/2 and f_- = (1-x)/2. Sums over q run over the l big and small neurons, with point x_q = (x, w) = (x(q), w(q)). Define

    y_+ = f_+ + sum_q f_+(x_q) h_q,   y_- = f_- + sum_q f_-(x_q) h_q,   h_{T_k} = -w_k - sum_q w(q) h_q.

Since f_+ and f_- vanish at the tops and w_k vanishes at e_+ and e_-, these are the identities f = sum_i f(x_i) y_i for f = f_+, f_-, w_k, which form a basis. So Y^T X = I, C is a projection of rank r+2 and Q has rank n-r-2 = l.

*Diagonal.* y_+(e_+) = 1 + (2+xi)mu/2 + sum_{+}(2-u_j)t/2 - xi'(2B'+mu)/2 + sum_{-} u_j(2b_j+t)/2 = 1-p by the equation for B', and similarly for e_-. By symmetry all h_{T_k}(T_k) are equal, and trace C = r+2 forces each y_{T_k}(T_k) = c. So with G = -sum_q w(q) g_q we have h_{T_k}(T_k) = G/r - 1 = -c, that is G = rp.

*Signs of h for B_+.* Its values are mu at e_+, 2B+mu at e_-, B k_j + mu at the small points of its arm, at least B(2-2u) at those of the other arm, more than 2B at B_-, and B/r at the tops.

*Signs of h_j for a small j on the + arm.* We have k_j <= u_j/2 and g_j - b_j = (c+2t)/(u_j-k_j) < 3/u_j. Its values are t at e_+, 2b_j+t at e_-, g_j/r at the tops, and in the limit t at B_+ and 2b_j+t at B_-. At a small i of the same arm the value is t + b_j k_i - (g_j-b_j)(u_i-k_i) > t + t b_j/b_i - 3u_i/u_j. For i > j, 3u_i/u_j <= 3t/10 < t. For i < j, with e = j-i >= 1, t b_j/b_i = t(100/t^2)^e >= (10/t)^e (10/t)^e t > 3(10/t)^e = 3u_i/u_j. At a small i of the - arm the value is at least b_j(2-2u_i) - 3u_i/u_j >= b_j - 3/u_j > 0.

*Signs of h_{T_k}.* At another top the value is G/r = p > 0. At a point (x,w) it is a(x) + (G-1)w = a(x) + (rp-1)w, where a(x) = -sum_q w(q) h_q(x,0) is affine. In the limit,

    a(1) = -2(tau'-c) + sum_{-}(u_j-k_j)(2b_j+t) + sum_{+}(u_j-k_j)t
         = 2(1-2p) - sum_{-}(2+k_j)t - sum_{+}(2-2u_j+k_j)t > 2(1-2p) - 3lt > 1-2p,

using b_j k_j = t and c-p = 1-2p, and the same holds for a(-1). So a > 1-2p on [-1,1]. At e_+, e_- and, in the limit, at B_+, B_- we have w = 0 and |x| = 1. At a small point |(rp-1)w| <= n u_1 < (1-2p)/2.

*Signs of y_+.* All f_+(x_q) are positive except f_+(B_-) = -xi/2, and xi h_{B_-} stays bounded at all points other than the tops, and xi h_{B_-}(T_k) = xi B'/r is bounded too. The term of B_+ has coefficient 1 + xi/2 and tends to +infinity at e_-, at B_-, at all small points and at the tops, by the values above (at small points because k_j is fixed). All other terms are nonnegative there or bounded. So y_+ > 0 at these points. The one delicate point is B_+. Subtracting y_+(e_+) = 1-p and using 1-c = p,

    y_+(B_+) = p xi/2 - (1+xi/2)mu + sum_{q != B_+} f_+(x_q)(h_q(B_+) - h_q(e_+)).

The term of B_- is -(xi B'/2)(xi+eta) = -(tau'/2)(xi+eta) + o(xi). The small neurons of the - arm give sum (u_j/2)(b_j xi + g_j eta) >= sum (u_j b_j/2)(xi+eta). Since tau' - sum_{-} u_j b_j <= p + lt < 1 and eta < xi, these two together are at least -xi + o(xi). A small j on the + arm gives (1-u_j/2)(g_j eta - b_j xi), and

    (g_j eta - b_j xi)/xi -> (g_j-b_j)(1-c/tau) - b_j c/tau >= (1/u_j)[(c+2t)(1-c/tau) - c b_j u_j/tau] >= (1/u_j)[2t - (c+2t)c/tau] >= t/u_j,

because b_j u_j < tau and tau >= 100/t. This is at least 10, so with at least one small neuron on the + arm the sum is at least 5 xi - xi + o(xi) > 0. The signs of y_- follow by symmetry. This proves (d). `verify.py` runs this construction with explicit rational parameters for ten pairs (m,l) and checks Q^2 = Q, the diagonal and all signs exactly.

## Proof of Theorem 4

Write H = [0 -b^T; c -M] with b, c > 0 and M a nonnegative matrix of size n-1 >= 3 with zero diagonal and positive entries elsewhere. M is primitive: its Perron root r is simple and every other eigenvalue has modulus < r. Put B = b.c > 0. Then He_1 = (0,c), H^2 e_1 = (-B, -Mc), H^3 e_1 = (b^T M c, M^2 c - Bc), and (H^3)_11 = b^T M c > 0.

(a) d = 1 is excluded by trace zero. If H^2 = bH + qI then q = (H^2)_11 < 0, so the eigenvalues are real with equal signs (excluded by trace zero) or non-real with b = 0; then (H^3)_11 = q H_11 = 0, a contradiction.

(b) *Necessity.* Let H^3 = s_1 H^2 + s_2 H + s_3 I, so s_1 is the sum of the roots. The lower part of the first column gives M^2 c = -s_1 Mc + (s_2 + B)c.
If c and Mc are independent, they span an M-invariant plane on which M has trace -s_1. Since c > 0, the left Perron vector does not vanish on this plane, so r is one of the two eigenvalues; the other is real of modulus < r. So -s_1 > 0.
If Mc = rc, then H^2 e_1 = -B e_1 - r H e_1, so the plane span(e_1, (0,c)) is H-invariant with minimal polynomial x^2 + rx + B, and H acts on the quotient as -M acts on R^{n-1}/c. The minimal polynomial of H is (x^2 + rx + B)(x - t), with t real. Here t is an eigenvalue of the quotient: otherwise the whole generalized eigenspace of t would lie in the plane, where x^2 + rx + B already annihilates H, and the factor x - t could be dropped from the minimal polynomial. So -t is an eigenvalue of M on R^{n-1}/c, which gives |t| < r and s_1 = t - r < 0.

*g = n-2.* Let c_0 be the eigenvalue of geometric multiplicity n-2. By the planar argument of Theorem 2, c_0 != 0, and c_0 < 0 would need n-1 <= 2. So c_0 > 0. The remaining two eigenvalues have sum -(n-2)c_0, so the roots of the minimal polynomial have sum -(n-3)c_0 < 0, as (b) requires. Conversely let c_0 = 1, N = n-1, u_1 = (1,0), v_1 = (-1,s), and for the inhibitory neurons u_j = (x_j, 1), v_j = -(h_j, 1 - h_j x_j), with x = (0,1,...,1), h_j > 0, h_j < 1 for j >= 2, s > 1. All sign conditions for H = I + UV^T hold and the diagonal is zero. With a = sum h_j x_j, E = sum h_j, F = s - sum x_j(1 - h_j x_j),

    V^T U = -[ 1+a  E ; -F  N-a ].

E > 0, so V^T U is never scalar. Its trace is -n and its determinant is (1+a)(N-a) + EF. For small h_j (j >= 2) F takes every value above 1 - (N-1) + a, which is negative since N >= 3, and E can be made arbitrarily large through the free parameter h_1 without changing a or F. So every determinant occurs, which gives every A with g = n-2, c_0 > 0 and d = 3.

(c) A partition of n with first part >= 4 and at most n-3 parts dominates (4,1^{n-4}), so it suffices to have an admissible nilpotent matrix of this type with k = 1. For n = 4, d >= 4 is covered by Theorem 1. For n = 5 `verify.py` checks an exact example; it has rank 3, so H = UV^T with V^T U a 3 x 3 nilpotent matrix of rank 2. The splitting step in the proof of Theorem 3(c) applies without change and gives all n >= 5.
