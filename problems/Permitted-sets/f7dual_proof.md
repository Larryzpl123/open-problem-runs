# The dual Fano matroid is not realizable, and a classification of binary matroids

Setting. A is a real symmetric matrix with positive diagonal. P(A) = { s : A_s is positive definite (PD) }. A complex is *realizable* if it equals P(A) for some A. A matroid is realizable if its complex of independent sets is.

**Theorem 1.** F7* is not realizable. (Computer-assisted: 11 systems of linear inequalities, each refuted by two solvers, z3 and cvc5.)

**Theorem 2.** A binary matroid is realizable if and only if it is regular.

## Theorem 2 from Theorem 1
- Real-representable implies realizable. Take the Gram matrix G of a representation. G_s is PD exactly for independent s. (Loops are not vertices of the complex; leave them out.)
- Realizable matroids are closed under deletion (take a principal submatrix) and under contraction of a non-loop e: with A_ee > 0, A_{s+e} is PD iff the Schur complement (A/e)_s is PD.
- F7 is not realizable (verify_sts.py), and F7* is not realizable (Theorem 1). By Tutte, a binary matroid with no F7 or F7* minor is regular. Regular matroids are real-representable.

## Proof of Theorem 1
Points 0..6, lines L = the 7 lines of the Fano plane. In F7*, a 4-set is a circuit iff its complement is a line; other 4-sets are bases. All 3-sets are independent. In(M) = (number of positive, number of negative) eigenvalues.

**Genericity.** Replace A by A - tI with small t > 0. PD submatrices stay PD. Submatrices that are not PD get a negative eigenvalue. For all but finitely many t every principal minor is nonzero. So assume this.

**Inertia of small submatrices.**
- Bases: (4,0). Circuits: (3,1), since they contain a PD 3-set and are not PD.
- 5-sets: each contains a basis and is not PD, so (4,1).
- A itself therefore has at least 4 positive and at least 1 negative eigenvalue, and 6-sets are (4,2) or (5,1). A is (4,3), (5,2) or (6,1).

Let C = A^{-1}. For a set T with complement T', In(C_T) = In(A) - In(A_{T'}).

**Case (4,3).** For a non-line T, T' is a basis, so In(C_T) = (0,3) and -C_T is PD. For a line, In(C_T) = (1,2), so -C_T is not PD. All pairs lie in a non-line. So -C has, on sets of size at most 3, the PD pattern of F7. The proof for F7 uses only sets of size at most 3. Contradiction.

**Case (6,1).** Lines: C_T is (3,0). Non-lines: (2,1). Pairs: (2,0). So C_ii > 0; scale to C_ii = 1 and write C_ij = cos((1 + c_ij) pi/2), |c_ij| < 1.
1. A unit-diagonal 3x3 matrix with PD pairs is PD iff c12+c13+c23, c12-c13-c23, c13-c12-c23, c23-c12-c13 are all < 1. If det < 0, exactly one form exceeds 1.
2. For a non-line T, all entries of adj(C_T) are nonzero with rank-one signs v_i v_j, and the columns of C_T^{-1} are negative vectors (x^T C x < 0) with sign pattern +-v. The form in step 1 with signs v_i v_j is the one exceeding 1.
3. C has one negative eigenvalue, so negative vectors form a double cone. Orient all 28 vectors v_T into the same nappe. Then every nonzero nonnegative combination is negative.
4. For a line l, C is PD on R^l, so no such combination lies in R^l. By Gordan's theorem there is f_l on the points off l with f_l . v_T > 0 for every non-line T.
5. If T = {x,a,b} with a,b on l and x off l, step 4 says v_T(x) = sign f_l(x). For every T, some x in T off l has v_T(x) = sign f_l(x).
These sign conditions and the linear inequalities of steps 1-2 are the system `case61`. It is unsatisfiable.

**Case (5,2).** Lines: C_T is (2,1), det < 0. Non-lines: (1,2), det > 0. Pairs: (1,1). C_ii is positive if the 6-set missing i is (4,2), negative if it is (5,1). Let N be the set of i with C_ii < 0, up to the symmetry group of the plane (10 orbits). Scale to C_ii = +-1. Since pairs are indefinite, |C_ij| = cosh x_ij with x_ij > 0 when i, j have equal diagonal sign, and C_ij = sinh x_ij otherwise.
1. The sign of each 3x3 determinant becomes a Boolean combination of signs of C_ij and linear inequalities in the x_ij. With a, b, c the off-diagonal entries:
   - diagonal (+,+,+): det > 0 iff abc > 0 and x12, x13, x23 satisfy the strict triangle inequalities.
   - diagonal (-,-,-): det > 0 iff abc > 0 or one triangle inequality fails.
   - diagonal (+,+,-), equal pair pq with sign s: det > 0 iff x_pq > |x_po - s x_qo|.
   - diagonal (-,-,+), equal pair pq with sign s: det > 0 iff x_pq < |x_po + s x_qo|.
2. For e in N, C/e (Schur complement at e) is the inverse of A on the 6-set missing e, so it is (5,1). Its 2x2 submatrix on {x,y} is (1,1) if {e,x,y} is a non-line and (2,0) if {e,x,y} is a line. In the first case (alpha, beta) with alpha*beta*(C/e)_xy < 0 is a negative vector. Orient these 12 vectors into one nappe and apply Gordan's theorem as in case (6,1) to each of the three lines through e.
3. The sign of c' = (C/e)_ij = C_ij + C_ei C_ej (as C_ee = -1), for a non-line {e,i,j}, where det C_{eij} > 0. Write a = x_ij, b = x_ei, d = x_ej, and let s_ij etc. be the signs of the entries (function `cprime`):
   - i, j both positive: C_ij = s cosh a, C_ei = sinh b, C_ej = sinh d, and det > 0 gives a > |b - s d|. So s c' = cosh a + s sinh b sinh d > cosh(b - s d) + s sinh b sinh d = cosh b cosh d > 0. The sign is s_ij.
   - i, j both negative: c' = s_ij cosh a + s_ei s_ej cosh b cosh d. If s_ij = s_ei s_ej, that is the sign. Otherwise abc < 0, so det > 0 forces a triangle inequality to fail. If a > b + d then cosh a > cosh(b+d) > cosh b cosh d and the sign is s_ij. If b > a + d (or d > a + b) then cosh b > cosh a and the sign is s_ei s_ej.
   - i positive, j negative: C_ij = sinh a, C_ei = sinh b, C_ej = s cosh d, and det > 0 gives d < |b + s a|. Put a' = s a. Then s c' = sinh a' + cosh d sinh b, which has the sign of b + a': if b + a' > d and both are nonnegative this is clear; if b < 0 then a' > d + |b| and sinh a' > sinh(d + |b|) >= cosh d sinh|b|; if a' < 0 then b > d + |a'| and cosh d sinh b > sinh|a'|. The case b + a' < -d is symmetric.
This is the system `case52`. It is unsatisfiable for all 10 orbits of N.

## Checks
- f7dual_proof.py builds the systems (z3); cvc.py re-decides all 11 with cvc5. All unsatisfiable.
- Positive control: dropping one line gives F7-, whose dual is realizable. 121 numerically found realizations with signature (5,2) or (6,1) were substituted into the systems built from its 6 lines. All 121 satisfied every constraint.
- The determinant rules and `cprime` were compared with numerical determinants on random matrices (numcheck.py, cpcheck.py): no mismatches.
- A second Claude session re-derived every constraint from the matrix conditions and wrote its own encoding: all cases unsatisfiable again, and satisfiable after one line is dropped. No human has checked it. The solvers return only "unsat", without a separately checkable certificate.
