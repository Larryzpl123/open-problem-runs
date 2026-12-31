# Closed convexity of 3-sparse neural codes is monotone on at most 6 neurons

This concerns Open Problem 6.2 of W. Liu, arXiv:2612.03391: is there a closed convex code C, all of whose codewords have size at most 3, and a non-maximal w in Δ(C) \ C, such that C ∪ {w} is not closed convex?

**Theorem.** There is no such pair on n ≤ 6 neurons. If C is a closed convex code on at most 6 neurons with all codewords of size at most 3, then every code C' with C ⊆ C' ⊆ Δ(C) is closed convex.

The open problem asks about every n ≥ 5, so n ≥ 7 is not covered. The proof is computer-assisted: Sections 2 and 3 are by hand, Section 4 is a finite check in exact rational arithmetic.

## 1. Setup

A realization is a family of closed convex sets V_i in R^d. The word at x is {i : x ∈ V_i}. We assume ∅ ∈ C. Write 12 for {1,2} and so on.

Let C be 3-sparse with complex Δ. Let H be the set of triangles of Δ and E the set of edges of Δ that are facets. For a vertex v of some triangle let L_v be the graph with edge set {f \ v : f ∈ H, v ∈ f}.

**Fact 1 (Cruz, Giusti, Itskov, Kronholm).** A closed convex code is locally good: a nonempty face missing from C has contractible link. A code that contains every intersection of its facets is closed convex.

So if C is closed convex, then
- a pair contained in two or more triangles is in C (its link is disconnected);
- if v lies in a triangle and v ∉ C, then L_v is a tree and v is in no edge of E.

Let Om be the set of vertices of triangles with v ∉ C, and X the set of pairs of C that lie in exactly one triangle. The *state* of C is (H, E, Om, X). Adding a word to C (inside Δ) removes a vertex from Om, or adds a pair to X, or leaves the state unchanged.

A state is *fat* if it has a realization by compact polytopes in some R^d in which every word belongs to every code with that state, and the region of every triangle of H has nonempty interior.

## 2. Obstructions

Let V be a closed convex realization of a code with state (H, E, Om, X). For a triangle K put V_K = ∩_{i∈K} V_i. Codewords have size at most 3, so points of V_K have word exactly K, and V_K ∩ V_L = ∅ for K ≠ L.

**Lemma 1 (tree rule).** Let v ∈ Om, and let P, K, Q ∈ H contain v, where the edge K\v separates the edge P\v from the edge Q\v in the tree L_v. For all p ∈ V_P and q ∈ V_Q, the open segment (p,q) meets V_K.

*Proof.* The segment [p,q] lies in V_v. Since v ∉ C it is covered by the closed sets V_u, u a vertex of L_v, because vu is a face for no other u. Remove the edge K\v from L_v, and let A and B be the vertex sets of the two components, with P\v ⊆ A and Q\v ⊆ B. The unions of V_u over A and over B are closed, cover [p,q], and contain p and q respectively, so they meet. This gives a point in V_v ∩ V_a ∩ V_b with a ∈ A, b ∈ B. Then vab is a face, so ab is an edge of L_v between the components, so ab = K\v and the point is in V_K. It is not p or q since K ≠ P, Q. ∎

Call (P, K, Q) in Lemma 1 a *relation*. A *straight walk* is a sequence K_0, K_1, …, K_m in which every (K_{i-1}, K_i, K_{i+1}) is a relation.

**Lemma 2 (straightening).** Let K_0, …, K_m be a straight walk and fix p ∈ V_{K_0}, q ∈ V_{K_m}. If K_0 ≠ K_m, there are points x_i ∈ V_{K_i} lying on [p,q] in the order x_0 = p, x_1, …, x_m = q, all distinct when consecutive. If K_0 = K_m and p = q, no realization exists. A closed cyclic walk in which every cyclically consecutive triple is a relation also rules out a realization.

*Proof.* Pick any starting points and intersect all sets with the convex hull of these points and p, q. The sets become compact, and Lemma 1 still applies because it only uses points of segments. Choose x_i to minimize Σ|x_i − x_{i+1}| with the ends fixed. By Lemma 1 there is y ∈ V_{K_i} in the open segment (x_{i−1}, x_{i+1}). Replacing x_i by y does not increase the sum, and decreases it unless x_i ∈ [x_{i−1}, x_{i+1}]. So each x_i lies on that segment. Consecutive points are distinct because the V_K are disjoint. Hence the polygon is straight and never turns back, so it ends at a point different from its start. This contradicts p = q, and it contradicts closedness in the cyclic case. ∎

Now fix triangles P_1, …, P_k and points p_i ∈ V_{P_i}. Pull V back along the affine map from the standard simplex that sends the i-th vertex to p_i. The pulled-back sets are closed and convex, and their words are among those of V. By Lemma 2, for any straight walks from P_i to P_j the intermediate triangles have points in the interior of the edge ij, in walk order.

**Rules.** A state has no closed convex realization if one of the following holds.

1. *(cycle, one corner)* There is a closed cyclic straight walk, or a straight walk from a triangle to itself.
2. *(line)* There are straight walks W, W' from P to Q (possibly equal, or one of them just P, Q) such that for every way to interleave them on a segment, some point is forced into V_i for all i in a set that is not a face of Δ. Here V_i contains the convex hull of the points of all triangles containing i.
3. *(triangle)* There are P_1, P_2, P_3, straight walks on some of the edges, and faces S, T with S ∪ T ∉ Δ, such that on the boundary circle of the triangle there are points a, b, a', b' in this cyclic order, with a, a' in triangles containing S and b, b' in triangles containing T.
   *Reason:* the segments aa' and bb' cross, so some word contains S ∪ T.
4. *(tetrahedron)* There are A, S, U, V ∈ H, with u interior on a straight walk from A to V, w interior on one from S to U, x interior on one from A to S, and (u ∩ w) ∪ (x ∩ U ∩ V) ∉ Δ.
   *Reason:* in barycentric coordinates the ratio of the A- and S-coordinates runs from ∞ to 0 along [u,w], so at some point it equals the ratio at x. That point has nonnegative U- and V-coordinates, so it lies in conv(x, U, V). Its word contains u ∩ w and x ∩ U ∩ V.
5. *(descent)* There are K, A, B ∈ H distinct, a vertex v ∈ A ∩ B with K ∪ v ∉ Δ, and a pair rs ⊂ K that is in no other triangle and not in X, such that on the boundary of the triangle A, B, Z (Z a point of V_K, with straight walks on the edges) there are four points alternately in V_r and V_s in cyclic order, where Z is used at most once.
   *Reason:* fix a ∈ V_A and b ∈ V_B. The segment [a,b] lies in V_v, which is disjoint from V_K. Take any z_0 ∈ V_K and let z minimize the distance to [a,b] over the compact set V_K ∩ conv(a, b, z_0). The two segments cross at a point z' ≠ z: at most one of them has z as an endpoint, and z is an extreme point of the triangle, so the other segment misses it. The word at z' contains rs, and rs ∉ C, so z' ∈ V_K. But z' = αa + βb + γz with γ < 1, so its distance to [a,b] is at most γ times that of z. This is smaller, since the distance of z is positive. Contradiction.

**Monotonicity of the rules.** For fixed (H, E), if a rule applies to (Om, X) then it applies to (Om', X') for every Om' ⊇ Om and X' ⊆ X. A larger Om only adds relations, and X is used only in rule 5, through rs ∉ X. ∎

Call a state *obstructed* if a rule applies. So the theorem follows from:

**Proposition.** Every code (3-sparse, at most 6 neurons, satisfying the two conditions after Fact 1) with unobstructed state is closed convex.

Indeed, if C is closed convex its state is unobstructed, hence so is the state of C', and C' still satisfies the two conditions.

This also gives a classification: a 3-sparse code on at most 6 neurons is closed convex exactly when it is locally good and its state is unobstructed.

## 3. Constructions

**Lemma 3 (fat states).** Suppose a code C_0 ⊆ C has a realization by compact convex sets such that every triangle of H has a region with nonempty interior, and C \ C_0 consists of subsets of triangles of H. Then C is closed convex, with a realization in which the triangles of H and the words of C \ C_0 all have regions with nonempty interior. A word w ⊂ f ∈ H that is already in C_0 can also be given a region with interior.

*Proof.* Replace V_i by V_i' = {(x,h) : x ∈ V_i, |x|² ≤ h ≤ R} in R^{d+1}, with R large. This is compact and convex and has the same words, with interior where V had interior. For each w to be added choose f ⊋ w in H and a point z in the interior of the region of f, all z distinct. The hyperplane tangent to the paraboloid at z, raised by a small ε, cuts off a small cap over a neighbourhood of z on which the word is f. For i ∈ f \ w intersect V_i' with the closed half-space above this hyperplane. The word becomes w on the open cap and nothing else changes. Small caps are disjoint. ∎

**Lemma 4 (join).** Let C_1, C_2 be closed convex codes containing ∅, realized by compact sets. Then C_1 ∪ C_2 ∪ {w_1 ∩ w_2 : w_i ∈ C_i} is closed convex.

*Proof.* Place the realizations in R^{d_1} × 0 × {0} and 0 × R^{d_2} × {1} and let V_i be the convex hull of the two copies. At height t ∈ (0,1) the section is (1−t)V_i^1 × tV_i^2, which is empty if either factor is. So the word there is w_1 ∩ w_2 for the words at the corresponding points. ∎

**Lemma 5 (splitting).** Let Δ = Δ_1 ∪ Δ_2, where each Δ_j is the complex of some of the facets of Δ, and suppose no vertex of Om lies in both. If C ∩ Δ_1 and C ∩ Δ_2 are closed convex, so is C.

*Proof.* Apply Lemma 4. Let w = w_1 ∩ w_2 be nonempty with w_j ∈ C ∩ Δ_j. If w is a single vertex, it lies in both complexes, so it is not in Om and is in C. (If w is a vertex of no triangle and is missing from C, its link is contractible by local goodness, hence a single point. Then w lies in only one facet and not in both complexes.) If w is a pair, then w is w_1, or w_2, or the intersection of two different triangles. In each case w ∈ C. ∎

A code with a single facet is closed convex (Fact 1), so every facet of size 1 or 2 can be split off: its vertices are outside Om. From now on only the part of C on the triangles needs a construction. In general one can split along the components of the relation "share a vertex of Om" on H.

**Lemma 6 (a vertex in one facet).** Let f = vab ∈ H where v lies in no other facet and ab lies in another triangle. If the state obtained by deleting v (and f) is fat, so is the state of C.

*Proof.* The links of a and b lose a pendant edge, so they are trees before the deletion exactly when they are trees after it, and the words needed are the same. By Lemma 3 give ab a region with interior and let V_v be a small closed simplex inside it. ∎

**Lemma 7 (complete states).** Suppose E = ∅ and for every v ∈ Om the edges of the tree L_v have a common vertex. Then the state is fat.

*Proof.* Let F_1, …, F_m be the triangles of H, let 0 < ε < 1/m, and work in the simplex t_1 + … + t_m = 1, t_j ≥ 0. Put V_i = {t : t_j ≤ ε for all j with i ∉ F_j}. This is compact and convex. The word at t is the intersection of the F_j with t_j > ε, and at least one such j exists. The region of F_j contains the open set {t_k < ε for k ≠ j}. A word that is an intersection of two or more triangles is empty, or a pair in two triangles, or a vertex v that is the exact intersection of some triangles. In the last case v ∉ Om, since for v ∈ Om all triangles through v share a second vertex. So all words belong to every code with this state. ∎

**Reduction.** Given an unobstructed state, split it by Lemma 5, then apply Lemma 6 to the parts, always keeping the states unobstructed. If every resulting part satisfies Lemma 7 or is found to be fat by an explicit realization, then every code with the original state is closed convex: parts are fat, Lemma 6 lifts fatness, Lemma 3 supplies the remaining words, and Lemma 5 glues the parts. When a part is formed, a pair of X that lies in no triangle of the part is dropped, and a pair of the part that used to lie in two triangles is not recorded in X. This only makes the task harder, by Lemma 3.

If (H, ∅, Om, X) is unobstructed, the edges of E can be split off. They matter only when (H, ∅, Om, X) is obstructed and an edge of E turns one of the sets in rules 2–5 into a face.

## 4. The finite check

Fix H, up to isomorphism. If L_v has a common vertex of all its edges for every v with L_v a tree, Lemma 7 and Lemma 5 settle every code with triangles H. There are 2136 hypergraphs H on 6 vertices, including those that use fewer vertices, and 1082 of them remain.

For each of these the check starts from the state (H, ∅, Om_max, ∅), where Om_max is the set of all v with L_v a tree, and does the following at a state S = (H, E, Om, X).

- *S is constructed.* `states.txt` lists a splitting, the vertices deleted by Lemma 6, and for each part either Lemma 7 or an explicit rational realization. Then every code whose state is (H, E', Om', X') with E' ⊇ E, Om' ⊆ Om, X' ⊇ X is closed convex, by Section 3. Stop here.
- *S is obstructed.* `states.txt` lists the rule and its walks. Continue with every state obtained by removing one vertex from Om, by adding to E a pair of vertices outside Om that is not a face, and, if the rule is 5, by adding rs to X.

**Why this proves the theorem.** Let C be closed convex with C ⊆ C' ⊆ Δ(C), and let S' = (H, E, Om', X') be the state of C'. Start at the first state and move only to states (H, E_1, Om_1, X_1) with E_1 ⊆ E, Om_1 ⊇ Om', X_1 ⊆ X'. The walk is finite. If it reaches a constructed state, C' is closed convex. Otherwise it stops at an obstructed state from which no allowed step exists. Then Om_1 = Om', every edge of E joining two vertices of H is already a face, and rs ∉ X' if the rule is 5. So the same certificate applies to S'. By monotonicity it applies to the state of C, which has a larger Om and a smaller X. This contradicts that C is closed convex. ∎

**Counts.** 3437 states up to isomorphism are visited. 2301 are constructed. 1136 are obstructed: line 959, one corner 99, cycle 32, triangle 27, descent 17, tetrahedron 2. The constructions use 245 explicit realizations, in dimension 2, 3 or 4.

**What `check.py` verifies.** It uses only the Python standard library and rational arithmetic, and shares no code with the search programs. It enumerates the hypergraphs, runs the walk above, and checks every certificate:
- straight walks, by recomputing the separation in L_v for each consecutive triple;
- rule 2, by trying every interleaving of the two walks;
- rules 3 to 5, by looking for the four alternating points or the stated nonface;
- the conditions of Lemmas 5, 6 and 7;
- each realization, given by the vertices of the polytopes V_i. It computes the facets of V_i and checks that V_σ is empty for each minimal nonface σ, that each triangle region has full dimension, that V_a ∩ V_b ⊆ V_c when ab lies only in the triangle abc and ab ∉ X, and that V_v ⊆ ∪_{u≠v} V_u for v ∈ Om.

The realizations and certificates were found by a computer search. The search is not needed for the proof.

## 5. Limits

- Only n ≤ 6 is settled. For n ≥ 7 the question stays open here.
- The proof and the program have not been refereed or formalized.
- Whether rules 1 to 5 are enough for larger n is not known.

## References

- FlareZ123/sniper, `problems/closed-convex-neural-c4` and `problems/five-neuron-closed-convex-classification` (GitHub, December 2026): the case n ≤ 5 and partial results for general n. Not used here.
- whiteshade15, *closed-convex-codes-five-neurons* (GitHub, December 2026): classification on five neurons outside Δ(C4). Not used here.
- W. Liu, arXiv:2612.03391 (source of Open Problem 6.2).
- J. Cruz, C. Giusti, V. Itskov, B. Kronholm, *On open and closed convex codes*, Discrete & Computational Geometry 61 (2019), arXiv:1609.03502 (Fact 1).
