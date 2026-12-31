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
(d) d = 3, g <= n-3, all roots of the minimal polynomial real with negative sum: realizable, except possibly when 0 is an eigenvalue of larger multiplicity than the negative eigenvalue.
(e) d = 3, g <= n-3, the minimal polynomial has a pair of non-real roots with positive real part, and negative root sum: realizable.

Still open for k = 1: d = 3, g <= n-3, negative root sum, and either a non-real pair with negative real part, or 0 an eigenvalue of larger multiplicity than the negative eigenvalue. We conjecture that both are realizable.

For n = 5 and multiplicities (2,2,1), the searches in `search.py` realized all 13 tested spectra (1,1,a,a,-2-2a), listed in `results.txt`.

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

(d) *Setting.* Some root is positive and some root is negative, because the trace is zero, and not all three are positive. If there is only one, a, with multiplicity n_a, and the others are -b', -c <= 0, then n_a a >= b' + c > a gives n_a >= 2. So A has eigenvalues a > 0, b, -c < 0 with multiplicities n_a >= 2, n_b >= 1, q >= 1, with a + b < c, in one of three ways:

- b > 0. If b = a, A has one Jordan block of size 2 for a, and n_a + n_b is the multiplicity of a; this is enough, since the similarity class of any A of degree 3 with this double root has such a matrix in its closure, and Lemma 1 applies. If b != a, name the positive roots so that n_a >= 2, possible because g <= n-3.
- b <= 0, b != -c and n_b <= q. If b < 0 and n_b > q, exchange b and -c; the condition a + b < c becomes a - c < -b, which is the same.

- b = -c, the double root is negative. (A double root 0 contradicts trace zero.) By Lemma 1 and the closure argument it is enough to treat A with exactly one Jordan block of size 2 for -c. Here n_b = 1 and the multiplicity of -c is q+1.

If b > 0 and q = 1 then n_b >= 2 (or a = b and n_a + n_b >= 3), since n_a, n_b <= n-3. If b <= 0 then q >= 2, since otherwise n_b = q = 1 and g = n_a = n-2.

*Splitting.* Let H have the correct signs off the diagonal, let j be inhibitory with H_jj = -d, and let a > 0 with a + d > 0. In H - aI replace j by copies with the same row and with the column multiplied by weights l_1, ..., l_v > 0 of sum 1. Adding aI back gives H' with correct signs, similar to H + a I_{v-1} (direct sum): a rank factorization H - aI = UV^T gives one of H' - aI with the same V^T U. The copies have diagonal entries a - l_i(a+d). So if d = r_a a + r_b b with integers r_a, r_b >= 0 (r_b = 0 unless b > 0), then splitting first at a with r_a weights a/(a+d) and one weight for the rest, and then splitting the remaining copy, which has diagonal -r_b b, at b with r_b+1 equal weights, replaces j by neurons with zero diagonal and adds r_a times a and r_b times b to the spectrum.

*q = 1.* Then c = n_a a + n_b b. It suffices to find a 3 x 3 matrix H = [0 -b_1 -b_2; c_1 -d_1 -1; c_2 -f -d_2] with positive letters except d_1 = (n_a-1)a >= 0, d_2 = (n_b-1)b > 0, and eigenvalues a, b, -c. The trace is right. Take c_1 = 1, b_2 = c_2 = e and f = d_1 d_2 + b_1 + e^2 + |E|, where E = ab - c(a+b) < 0; then the second coefficient of the characteristic polynomial is right. The determinant is right if b_1 d_2 + e^2 d_1 - b_1 e - e f = abc, which is linear in b_1 with solution tending to abc/d_2 > 0 as e -> 0. If a = b, H - aI has rank 2 because the minor from rows 1, 2 and columns 1, 3 is a + b_2 c_1 > 0. Now split neurons 2 and 3.

*q >= 2.* Put s = q-1 >= 1, and m = 0 if b > 0, m = n_b - 1 <= s if b <= 0. Write b^- = max(-b, 0). We build H of size s+m+4 with one excitatory neuron e and inhibitory neurons T', B, 1, ..., s, U_1, ..., U_m, T, with all diagonal entries zero except H_TT, similar to K_0 + (-c)I_q (direct sum), where K_0 is a matrix of size 3+m with eigenvalues a, a, and b (m+1 times) and minimal polynomial (x-a)(x-b). By the trace, H_TT = -(n_a-2)a - (n_b-1)b if b > 0 and H_TT = -(n_a-2)a if b <= 0. Splitting T then gives A.

Write H + cI = X Y^T with points x_i in R^{3+m} having coordinates (f_1, f_2, w, v_1, ..., v_m), and y_j = -h_j for inhibitory j. If X^T Y = K := cI + K_0, then H has the required class: if b != -c, K is invertible and H + cI is similar to K + 0_q; if b = -c, 0 is a simple eigenvalue of K, and H + cI = XY^T has one Jordan block of size 2 and q-1 of size 1 at 0, as required. Put x = f_1 - f_2. The neurons e, T', T, U_1, ..., U_m are the basis points for f_1, f_2, w, v_1, ..., v_m. The others have f_1 + f_2 = 1 and are given by (x, w) and v:

- B at (1+xi, eta), v_l = -o_l/B, h_B = B(1-x+w) + mu + B sum_l v_l, eta = xi - (mu+c_B)/B, c_B = c - sum_l o_l;
- small j = 1, ..., s at (1-u_j, -(u_j-k_j)), with v_j = th_j if j <= m and all other v_l = 0, k_j = t/b_j, and
  h_j = b_j(1-x) + t + g_j w + sum_l G_jl v_l, g_j = (c_j + b_j u_j + t)/(u_j-k_j), where G_jl = b_j for l != j, and for j <= m G_jj = (b^- + o_j)/th_j, c_j = c + b^- + o_j; for j > m, c_j = c.

So h_B and h_j equal -c at their own points. (For m = 0 all terms with v, o, r are absent.)

The matrix K_0. Let D = c-a-b > 0, eps = D/10, z = (1+xi/2)mu + sum_j (1-u_j/2)t. Take vectors p = (1, R, eps), s' = (s'_1, s'_2, -1), rho = (-H_0, (H_0+eps)/R, -1) with H_0 in {1, 2}, H_0 != a, and L in R^3 with

    s'.p = b-a,  rho.p = 0,  s'.L = 0,  rho.L = 0,   K_0 = [ aI + p s'^T - m/(a-b) L rho^T ,  L ... L ;  rho^T ,  b I_m ],

where L is repeated in m columns and rho^T in m rows. This is the direct sum of aI + ps'^T and bI_m conjugated by [I, W; 0, I] and then by [I, 0; Z, I], where all columns of W are -L/(a-b) and all rows of Z are rho^T/(a-b). So it has the stated class. Here s' and rho are vectors, unrelated to the s_j below. We choose L_1 of order N/R, s'_1 = -(a+z) - m L_1 H_0/(a-b), so that the (1,1) entry of K_0 is -z; then s'_2 from s'.p; L_2 = (s'_1+H_0)L_1/(rho_2-s'_2), where L_1 is scaled so that L_2 = -N(1+o(1)) as R -> infinity; and L_3 = rho_2 L_2 - H_0 L_1. (If rho_2 = s'_2 in the limit, that is H_0 = b, impossible for b <= 0, so this choice exists.) As R -> infinity with N fixed: s'_1 -> -(a+z), R s'_2 -> b+z+eps, L_1, L_3 -> 0, and the (2,2) entry M of K_0 tends to a+b+z+eps.

The remaining functionals are given by the rows of K = X^T Y:

    y_e = K_1 + sum_i f_1(i) h_i,   h_{T'} = -K_2 - sum_i f_2(i) h_i,   h_T = -K_3 - sum_i w(i) h_i,   h_{U_l} = -K_{3+l} - sum_i v_l(i) h_i,

with i running over B, 1, ..., s. Finally B is given by xi(2B+mu)/2 = M + sum_j u_j(2b_j+t)/2.

Parameters, in this order. t small. d = t/(8(b^- + 1)). u_1 small, then u_{j+1}/u_j small depending on t. b_1 u_1 large, then b_{j+1}/b_j large depending on t and the ratios of the u_j. th_l small, with o_l = th_l b_l (1+d), so o_l is small too. N large, R large. Then xi -> 0 with mu = xi^2. As before xi B -> tau = M + sum_j u_j(2b_j+t)/2, which is large, eta B -> tau - c_B, eta/xi -> 1 - c_B/tau, and B -> infinity.

*Diagonal.* y_e(e) = c - z + z = c. h_{T'}(T') = -(c+M) - sum_j u_j(2b_j+t)/2 + xi(2B+mu)/2 = -c. h_{U_l}(U_l) = -(c+b) - (b^- + o_l) + o_l = -c. The entry at T follows from the trace.

*h_B.* The values are mu at e, 2B+mu at T', B at T and U_l, and at least B k_i + mu at i.

*h_j.* The values are t at e, 2b_j+t at T', g_j at T, G_jl at U_l, and -> t at B. At a small i the v-terms are >= 0 and the rest is at least t + t b_j/b_i - 2(c_j+2t)u_i/u_j, as in Theorem 3(d), which is positive by the choice of the ratios.

*h_{T'}.* The (2,1) and (2,3) entries of K_0 are -R(a+o(1)) and -R(1+o(1)), and the (2,2) entry is bounded. So as R -> infinity the leading terms are Ra at e and B, R[a(1-u_i/2) - (u_i-k_i)] > 0 at i (the contribution of v_i is N th_i > 0), and R at T; the sums of f_2(i)h_i stay bounded there. At U_l the value is N(1+o(1)) - sum_i f_2(i)G_ql, with G_Bl = B; f_2(B)B = -xi B/2 is bounded, so N large makes it positive.

*h_T.* At e it tends to eps(a+z) + sum_j (u_j-k_j)t > eps a/2. At T' it tends, as xi -> 0 and up to o(1) in R, to 2(c_B - M) - sum_j (2+k_j)t, where c_B - M is close to 9D/10; so it is positive. At U_l it is -L_3 - eta B + sum_j (u_j-k_j)G_jl. Since G_jl >= b_j for all j, this is at least -|L_3| - (tau-c_B) + sum_j u_j b_j - st + o(1) >= c_B - M - 2st - |L_3| + o(1) > 0. At B it tends to the value at e. At i it is (1-u_i/2)h_T(e) + (u_i/2)h_T(T') + v_i h_T(U_i) + (u_i-k_i)(c + H_TT), where c + H_TT is a fixed number; so it is positive for small u_1.

*h_{U_l}.* At e it is H_0 - th_l t + o(1). At T' it is -(H_0+eps)/R - th_l(2b_l+t) + o_l(2+mu/B) > th_l(2 d b_l - t) - (H_0+eps)/R > 0 for b_l and then R large. At T it is 1 - th_l g_l + o_l > 0 for th_l small. At U_k, k != l, it is -th_l b_l + o_l = d th_l b_l > 0. At i and at B the part from -rho is at least H_0/2 - u_i or tends to H_0; the other terms are small with th_l and o_l, or are o_l h_B(i)/B >= 0.

*y_e.* The term (1+xi/2)h_B tends to infinity at T', T, U_l and at the small points, and the other terms are bounded or positive. At B, the (1,1) entry c-z of K, y_B(B) = c and h_j(B) = t + g_j eta - b_j xi - sum_l G_jl o_l/B give

    y_e(B) = -(xi/2)K_12 + K_13 eta - m-terms L_1 o_l/B + O(mu) + O(st) xi + sum_j (1-u_j/2)(g_j eta - b_j xi - sum_l G_jl o_l/B).

Here K_13 -> -1 and K_12, L_1 -> 0 as R -> infinity. Put s_j = b_j u_j/tau; then s_j <= 1 + |M|/tau. Since 1/B ~ xi/tau, G_jj o_j = (b^- + o_j)b_j(1+d) and G_jl o_l = b_j o_l, the j-th bracket divided by xi has a limit at least

    (1/u_j)[ (c_j+2t)(1-c_B/tau) - c_B s_j - (b^- + o_j)(1+d)s_j - s_j sum_l o_l ]
      >= (1/u_j)[ c_j(1-s_j) + 2t - d(b^- + o_j)s_j - s_j sum_l o_l - (c_j+2t)c_B/tau ] >= t/u_j

for tau large and o_l small (for j > m the terms with b^- + o_j are absent and c_j = c >= c_B). Since u_1 is small compared with t, the sum of these terms exceeds 2 xi, and y_e(B) > 0 for small xi. This proves (d). `check_4d.py` builds this matrix for ten choices of the eigenvalues and multiplicities with 1500-digit arithmetic, including the last splitting.

(e) *Setting.* The roots are sg +- i om (om > 0), each of multiplicity m, and -c of multiplicity q, where sg > 0 and qc = 2m sg. Negative root sum means c > 2sg, that is m > q. Since d = 3, A is diagonalizable, so only the eigenvalues and diagonalizability have to be checked. Put lam = sg^2 + om^2.

*q = 1.* Then m >= 2 and c = 2m sg. Take e and two groups U, T of m inhibitory neurons. With I, J the identity and the all-ones matrix of size m, let

    H = [ 0, -(B_1/m) 1^T, -(B_2/(m f)) 1^T ;  1, -sg(J-I), om I - be J ;  f 1, -om I - be J, -sg(J-I) ],

with be > om and B_1, B_2, f > 0. All signs are correct and the diagonal is zero. On pairs of vectors with coordinate sum zero H acts as [sg, om; -om, sg], which gives sg +- i om, each m-1 times. On the complementary invariant subspace of vectors constant on groups it acts as

    M = [ 0, -B_1, -B_2/f ; 1, -t, -x ; f, -y, -t ],   t = (m-1)sg, x = m be - om, y = m be + om.

M has trace -2t = 2sg - c. It has characteristic polynomial (z^2 - 2sg z + lam)(z + c) if and only if B_1 + B_2 = S := lam - 2sg c - t^2 + xy and B_1 x f + B_2 y/f = Q := tS - c lam. As be -> infinity, S -> infinity and Q/S -> t. Put f = t/(2x), so x f = t/2 and y/f = 2xy/t. For be large Q/S lies strictly between these two numbers, and then the two linear equations have a unique solution with B_1, B_2 > 0. The three roots of M are distinct, so H is diagonalizable with the required multiplicities.

*q >= 2.* Then m >= 3. Put r = m-1 >= 2.

*Splitting a pair.* Let H_0 have the correct signs off the diagonal, inhibitory neurons T, U with H_TT = -(r-1)b_1, H_UU = -(r-1)b_2, b_1, b_2 > 0, b_1 + b_2 = 2sg, and all other diagonal entries zero. Put P = lam - b_1 b_2 >= om^2 > 0, x = -(H_0)_TU, y = -(H_0)_UT, and assume xy > (r-1)P. Choose al with P/y < al < x/(r-1) and L = [b_1, al; -P/al, b_2] on (T, U); L has eigenvalues sg +- i om. Replace T and U by r copies each. For i, j in {T, U} the entry from copy a of i to copy b of j is (H_0)_ij/r + L_ij(delta_ab - 1/r); columns of copies are divided by r elsewhere, and rows are repeated. Diagonal entries become (-(r-1)b + (r-1)b)/r = 0. Two different copies of the same neuron get -b < 0. The entries from T to U are (-x + (r-1)al)/r or (-x - al)/r, those from U to T are (-y - (r-1)P/al)/r or (-y + P/al)/r; all are negative. On vectors constant on copies the new matrix acts as H_0, and on vectors that vanish outside the copies and have sum zero over the copies of T and over those of U it acts as L, r-1 times. So the class is that of H_0 plus r-1 copies of L.

It remains to find H_0 of size q+4, diagonalizable, with eigenvalues -c (q times) and sg +- i om (twice each), and xy > (r-1)P. Fix b_2 in (0, 2sg), b_1 = 2sg - b_2, D = c - 2sg > 0, s = q-1 >= 1.

*The matrix K_0.* Let A = [-p, 1+p^2; -1, p] and B' = [p', -1; 1+p'^2, -p'], so A^2 = B'^2 = -I. For ep > 0 let W be the 2x2 matrix with WA + B'W = 0 and first column (-ep, -ep)^T, and V the one with AV + VB' = 0 and second row (-ep, -ep); both exist, uniquely, because A_21 is not zero. With Z = -WA/2 and Y = AV/2 one checks ZA - B'Z = W and YB' - AY = V, so conjugating diag(A, B') by [I, 0; Z, I] and then by [I, Y; 0, I] gives

    J = [ A + YW, V - YWY ; W, B' - WY ],   J^2 = -I.

Number the coordinates 0, 1, 2, 3. For small ep, with p, p' in a bounded set: J_20 = J_30 = -ep, J_10 = -1 + O(ep^2), J_12, J_13 = -ep + O(ep^3), J_23 = -1 + O(ep^2), J_32 = 1 + p'^2 + O(ep^2), J_31 = O(ep), J_00 = -p + O(ep^2), J_33 = -p' + O(ep^2). Let K_0 = R^E (sg I + om J) R^{-E} with E = diag(0,1,0,0): row 1 is multiplied by R and column 1 divided by R. K_0 is diagonalizable with sg +- i om twice each. By the implicit function theorem p and p' can be chosen, for ep small, so that

    (K_0)_00 = -z,   (K_0)_33 = o ga - (r-1)b_2,

for any prescribed bounded z, o ga; they depend continuously on these numbers. Since tr J = 0, M := (K_0)_11 = 2sg + z + O(ep^2).

*Points and functionals.* Let E_0, ..., E_3 be the unit vectors of R^4. H_0 + cI = X Y^T, where the neurons are e, T', B, 1, ..., s, U, T with points

    x_e = E_0,  x_T' = E_1,  x_U = E_3,  x_T = E_2,
    x_B = (1+xi/2, -xi/2, eta, -o/B),   eta = xi - (mu + c_B)/B,   c_B = c - o ga,
    x_l = (1-u_l/2, u_l/2, -(u_l-k_l), 0),   k_l = t/b_l,

and with functionals (evaluated by the dot product) y_B = -h_B, y_l = -h_l,

    h_B = (mu, 2B+mu, B, B ga),   h_l = (t, 2b_l+t, w_l, 1),   w_l = (c + b_l u_l + t)/(u_l-k_l),

while the functionals at x_a = E_i, for a = e, T', T, U and i = 0, 1, 2, 3, are

    y_a = c E_i + (row i of K_0) + (x_B)_i h_B + sum_l (x_l)_i h_l.

Then X^T Y = cI + K_0 by construction, up to transposition. This is invertible, so X Y^T is similar to the direct sum of cI + K_0 and a zero block of size q, and H_0 has the required class. The entry of H_0 + cI from neuron i to neuron j is x_i.y_j. We need y_e > 0 at all points other than x_e, and y_j < 0 at all points other than x_j for inhibitory j.

*Diagonal.* h_B.x_B = mu - xi B + eta B - o ga = -c, and h_l.x_l = t + b_l u_l - (c + b_l u_l + t) = -c. So the entries at B and l are c, as required. Put z = (1+xi/2)mu + sum (1-u_l/2)t; then y_e.x_e = c. Define B by

    xi(2B+mu)/2 = M + sum u_l(2b_l+t)/2;

then y_T'.x_T' = c. At U, y_U.x_U = c + (K_0)_33 - o ga = c - (r-1)b_2. By the trace, -qc + 4sg = -(r-1)b_2 + (H_0)_TT, and qc = 2m sg gives (H_0)_TT = -(r-1)b_1.

*Order of the parameters.* o large; ep small; t small; u_1 small, then u_{l+1}/u_l small depending on t; b_1 u_1 large, then b_{l+1}/b_l large depending on t and the ratios u_l/u_{l+1}; ga small, with o ga <= 1 and ga sum b_l u_l small; R large; and finally xi -> 0 with mu = xi^2. The bounds on K_0 (apart from the factors R) do not depend on the choices after o, because z and o ga stay bounded. Put tau = M + sum u_l(2b_l+t)/2 > sum u_l b_l. As xi -> 0: xi B -> tau, B -> infinity, eta B -> tau - c_B, eta -> 0 and eta/xi -> 1 - c_B/tau.

*Column B.* h_B is mu, 2B+mu, B, B ga at e, T', T, U, and mu + B k_l at x_l. All are positive.

*Column l.* h_l is t, 2b_l+t, w_l, 1 at e, T', T, U, and tends to t at x_B. Since w_l = b_l + (c+2t)/(u_l-k_l), its value at x_j, j != l, is t + b_l k_j - (u_j-k_j)(c+2t)/(u_l-k_l), where b_l k_j = t b_l/b_j. For j > l the last term is below t because u_j/u_l is small. For j < l it is below t b_l/b_j because b_l/b_j is large compared with u_j/(t u_l).

*Column T'.* The coefficients of y_T' are R om J_10 + O(1), c, R om J_12 + O(1), R om J_13 + O(1), where O(1) is bounded as R -> infinity and xi -> 0. For R large the values at e, T, U are negative, and so is the limit R om J_10 + O(1) at x_B. At x_l the value is at most -R om(1-u_l/2)(1-O(ep^2)) + 2 u_l R om ep + O(1) < 0.

*Column T.* The coefficients of y_T are:
- at e: -om ep + eta mu - sum (u_l-k_l)t < -om ep/2 for small xi;
- at T': (K_0)_21 + eta(2B+mu) - sum (u_l-k_l)(2b_l+t), which tends to O(1/R) + 2(tau - c_B) - sum (u_l-k_l)(2b_l+t) = O(1/R) + 2M - 2c + 2o ga + sum (2+k_l)t. As 2M - 2c = -2D + 2z + O(ep^2), this is negative when ep, t, o ga are small and R is large;
- at T: c - (r-1)b_1;
- at U: om J_23 + eta B ga - sum (u_l-k_l), which is negative because J_23 is close to -1 and ga tau is small.

At x_B the value tends to the one at e. At x_l it is (1-u_l/2) times the value at e, plus a negative number, plus at most u_l |c - (r-1)b_1|; this is negative because u_1 is small compared with ep.

*Column U.* The coefficients of y_U are -om ep - o mu/B at e; (K_0)_31 - o(2 + mu/B) < 0 at T'; om J_32 - o < 0 at T, because o is large. At x_B the value tends to -om ep. At x_l it is at most -(1-u_l/2)om ep + 0 + u_l(o + O(1)) < 0, because u_1 is small compared with ep/o.

*Column e.* The coefficients of y_e are c at e and, at T', T, U, a bounded term plus (1+xi/2)(2B+mu), (1+xi/2)B, (1+xi/2)B ga plus positive terms; these tend to infinity. At x_l the terms with B add up to (1+xi/2)(mu + B k_l), up to bounded terms, and tend to infinity. At x_B, since h_B.x_B = -c,

    y_e.x_B = c(1+xi/2) - z(1+xi/2) - (xi/2)(K_0)_01 + eta (K_0)_02 - (o/B)(K_0)_03 - c(1+xi/2) + sum_l (1-u_l/2) h_l.x_B,

where h_l.x_B = t - xi b_l + eta w_l - o/B. By the definition of z the terms t cancel up to O(st) xi + O(mu). Dividing by xi and letting xi -> 0 leaves

    E = -(K_0)_01/2 + (1-c_B/tau)(K_0)_02 - (o/tau)(K_0)_03 + sum_l (1-u_l/2)[ (1-c_B/tau)w_l - b_l - o/tau ] + O(st).

Here w_l = b_l + (c+2t)/(u_l-k_l), so the sum is at least

    sum_l (1-u_l/2)(c+2t)/u_l - (c/tau) sum_l b_l - (c/tau) sum_l (c+2t)/(u_l-k_l) - s o/tau.

Since tau > sum u_l b_l >= u_s sum b_l, the second term is at least -c/u_s. The term l = s of the first sum is at least (c+2t)/u_s - (c+2t)/2. The last two terms tend to 0 as tau grows, and tau can be made large compared with all 1/u_l by the choice of the b_l. Hence E >= 2t/u_s - C with C independent of t and the u_l, and E > 0 because u_1 is small compared with t.

*The condition on xy.* x = o - om J_32 and y tends to om|J_23| - ga(tau - c_B) + sum (u_l-k_l) > om/2. So xy > (r-1)P when o is large. This proves (e).

