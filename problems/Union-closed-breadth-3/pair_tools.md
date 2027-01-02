# Pairs of points missed by few members

[← Breadth at most 3](README.md) · [Every pair is missed by a power of N](pair_entropy.md)

**Partial result, 2 January 2027. Frankl's conjecture for breadth at most 3 is still open, and this note does not settle it. No mathematician has checked the proofs.**

The note collects four results about pairs of points. B, C and E hold for every breadth, F is for breadth at most 3. All proofs are by hand.

- **B.** For the best pair of points, at least k − 1 members contain both, where k is the number of points.
- **C.** A way to count the members containing two points through any third point.
- **E.** In a counterexample with the fewest members, every two points are missed together by at least k members. So a counterexample has at least 4q + 3 members, where q is the smallest number of points in any counterexample. The known bound is 4q − 1.
- **F.** In a smallest counterexample of breadth at most 3, a certain natural map is not one to one.

## 0. Setting

F is a finite union-closed family of nonempty sets with N = |F| ≥ 1, and f(c) is the number of members containing the point c. Frankl's conjecture, in the form that allows the empty set as a member, says that some c has f(c) ≥ (N + 1)/2. F is a **counterexample** if f(c) ≤ N/2 for every c. (If the empty set is counted as a member, a counterexample has N + 1 members.)

The breadth is at most b if among any b + 1 members one lies in the union of the others. Breadth at most 3 is assumed only where it is said.

Two points are twins if they lie in the same members. Keep one point of each group of twins, and only points that lie in some member. This changes neither N nor the frequencies of the points that stay. **From now on no two points are twins**, and k is the number of points.

M_c is the largest member missing c, or the empty set if every member contains c. Different points have different M_c: if M_c = M_e, then every member missing c misses e, and conversely, so c and e are twins.

Fix two points p and q.

- T = the members missing both, **together with the empty set**;
- A = the members with p and not q; B = the members with q and not p; D = the members with both.

For a class X and a point c, X^c is the set of members of X missing c, and X_c the set of members of X containing c. Counting gives

f(p) + f(q) = N + |D| − (|T| − 1).

So |D| ≥ |T| gives Frankl's conjecture for F. In a counterexample |D| ≤ |T| − 1 for every pair.

**Best pair:** among all pairs |T| is smallest, and among the pairs with this |T| the number |D| is largest.

**Remark A (breadth at most 2).** The conjecture is known there; removing two members gives a very short proof. Let F be a counterexample of breadth at most 2 with N smallest. N = 1 and N = 2 are trivial. Call a member irreducible if it is not the union of other members. Remove any two irreducible members g and h. The rest is union-closed and no counterexample, so some c has f(c) − (how many of g, h contain c) ≥ (N − 1)/2. As f(c) ≤ N/2, the point c lies in neither g nor h. So no two irreducible members cover all points. But by breadth at most 2 the largest member is irreducible or the union of two irreducible members. Contradiction.

## B. For the best pair, |D| ≥ k − 1

**Theorem B (any breadth).** Let {p, q} be the best pair. Then |D| ≥ k − 1.

*Proof.* Let t be a point other than p and q. We show that some member of D misses t. Suppose not.

1. The pair {q, t} is missed by |T^t| + |A^t| sets, the empty set counted, and by the choice of {p, q} this is at least |T|. So |A^t| ≥ |T_t|. In the same way |B^t| ≥ |T_t|.
2. If a ∈ A and b ∈ B both miss t, then a ∪ b is in D and misses t. So A^t or B^t is empty; say A^t. Then T_t is empty by 1.
3. So {q, t} is missed exactly by T. It is another pair with |T| smallest, and |B_t| + |D| members contain it. By the choice of {p, q}, B_t is empty.
4. So t lies in all members of A and D and in no member of T or B. Then t is a twin of p, a contradiction. If B^t is empty, t is a twin of q in the same way.

So M_t contains a member of D, and M_t is in D. The k − 2 members M_t are different, and none of them is the largest member of F. Together with the largest member they give k − 1 members of D. ∎

**Corollary.** In a counterexample the best pair has |T| ≥ k, where |T| counts the empty set.

## C. Counting through a third point

For a union-closed class X and a set d let X[d] be the largest member of X inside d, if there is one. Let p, q, s be three points. Call a ∈ A^s **paid** if a = A^s[d] for some d ∈ D_s, and b ∈ B^s paid if b = B^s[d] for some d ∈ D_s. Let u be the number of members of A^s and B^s that are not paid.

**Lemma C (any breadth, any p, q, s).** |D| ≥ |A^s| + |B^s| − u.

*Proof.* For each paid a choose such a d and call it g(a); for each paid b choose d = g′(b). The map g is one to one, because a = A^s[g(a)], and so is g′. Let c be the number of pairs (a, b) with g(a) = g′(b). Then |D_s| ≥ (number of paid members) − c. For such a pair a ∪ b lies in d, so a = A^s[a ∪ b] and b = B^s[a ∪ b]. So different pairs give different sets a ∪ b, and all of these are in D^s. Hence |D^s| ≥ c. Add the two inequalities. ∎

**Use.** If for the best pair some s has at least |T| paid members in A^s and B^s together, then |D| ≥ |T| and Frankl's conjecture holds for F. We do not know whether such an s always exists at breadth at most 3. About 100 million steps of a climbing search with |T| ≤ 7, and searches in families with a rotation symmetry on 7 to 15 points, found no failure. This is only numerical evidence.

## D. When phi is one to one (breadth at most 3)

Let {p, q} be the best pair and x the largest member of T. For d ∈ D let phi(d) be the largest member of T inside d. So phi maps D to T. **In this section F has breadth at most 3, {p, q} is the best pair, and phi is one to one.**

1. *Every point other than p and q lies in x.* Suppose o does not. By the proof of B some d ∈ D misses o. Then d ∪ x misses o, so M_o contains x, and phi(M_o) = x. The largest member also has phi equal to x, but it is not M_o. Contradiction.
2. *The members of D above d ∈ D are exactly the sets d ∪ t with t ∈ T.* If d′ ∈ D contains d, then d ∪ phi(d′) lies in d′ and has the same phi as d′, so it is d′.
3. *For a ∈ A and b ∈ B the members of D above a ∪ b form a chain.* Let t, t′ ∈ T. Among a, b, t, t′ one lies in the union of the others, and it is not a or b, because p is only in a and q only in b. So t ⊆ a ∪ b ∪ t′ or t′ ⊆ a ∪ b ∪ t. Use 2.
4. *a ∪ b is the largest member or some M_c with c ∈ x.* Every member d ∈ D is the largest member inside the intersection of the M_c with c ∉ d, and these M_c contain d, so they are in D. For d = a ∪ b they form a chain by 3, so d is the smallest of them, or the largest member of F if there are none.
5. For c ∈ x put P(c) = {e ∈ x : M_e ⊇ M_c}. This is the set of points of x missed by M_c. If M_c and M_e are incomparable, then no a ∪ b misses both c and e, by 3.
6. *For c ∈ x: |A^c| ≥ |T_c| ≥ 1 and |B^c| ≥ |T_c| ≥ 1.* This is step 1 in the proof of B, and x ∈ T_c. So some a and b miss c, and a ∪ b lies in M_c.
7. Let L_c = phi(M_c), the largest member of T missing c. The L_c are different for different c. If M_e ⊇ M_c and e ≠ c, then L_e ⊋ L_c.

## Two lemmas on minimal members

These are used in E and in F.

**Lemma 1 (removal).** Let F be a counterexample with N smallest in a class of families that is closed under taking union-closed subfamilies. Let P ⊊ F be a nonempty set of members such that F ∖ P is union-closed. Write P^c and P_c for the members of P missing and containing c. Then some point c has

|P^c| − |P_c| ≥ 1 + N − 2f(c).

*Proof.* F ∖ P is no counterexample, so some c has f(c) − |P_c| ≥ (N − |P| + 1)/2. Now use |P| = |P^c| + |P_c|. ∎

Taking for P one irreducible member gives 1 ≥ 1 + N − 2f(c), so f(c) = N/2: **N is even, and some point has frequency N/2.** Call such points tight. The right side in Lemma 1 is 1 for a tight c, and at least 3 for every other c.

**Hypotheses for Lemma 2.** F is as in Lemma 1, p and q are two points, V is the set of all other points, and M_c ∈ D for every c ∈ V. A **leaf** is a point z ∈ V such that M_z contains no other M_c with c ∈ V. Suppose that

(H) if a ∈ A and b ∈ B both miss a leaf z, then a ∪ b = M_z.

Let A′ and B′ be the sets of minimal members of A and of B.

**Lemma 2.** Under these hypotheses:

(i) Any a ∈ A′ and b ∈ B′ both miss exactly one leaf, and this leaf is tight. Call it X[a, b].

(ii) For all nonempty P ⊆ A′ and Q ⊆ B′ there are a ∈ P and b ∈ Q such that z = X[a, b] is missed by all members of P, or by all members of Q.

*Proof.* If a and b both miss the leaves z and z′, then M_z = a ∪ b = M_z′ and z = z′. So there is at most one such leaf.

*A tight point z ∈ V is a leaf.* If M_c ⊆ M_z, then every member containing z contains c, so f(c) ≥ f(z) = N/2. Hence f(c) = f(z), the two points lie in the same members, and c = z.

Removing members of A′ and B′ leaves a union-closed family: if a minimal member of A is a union of other members, one of these contains p and not q and is smaller. If P consists of equally many members of A′ and of B′, then for c = p and c = q the left side in Lemma 1 is 0. So Lemma 1 gives a point c ∈ V.

*(i)* Take P = {a, b}. The left side is at most 2, so c is tight and is missed by both.

*A property of 2 × 2 tables.* Let a₁ ≠ a₂ in A′ and b₁ ≠ b₂ in B′. **Then two of the four entries X[aᵢ, bⱼ] in one row or in one column are equal.** Take P = {a₁, a₂, b₁, b₂}. The left side in Lemma 1 is 2 or 4. If it is 2, then c is tight, so it is a leaf, and three of the four members miss it; this gives two equal entries in a row or a column. If it is 4, then all four members miss c and f(c) ≥ N/2 − 1. Suppose that two different leaves z ≠ z′ occur in the table. For every entry, c is missed by aᵢ ∪ bⱼ = M_{X[aᵢ, bⱼ]}. So M_z ⊆ M_c and M_z′ ⊆ M_c. Every member with c contains z, so exactly f(z) − f(c) ≤ 1 members contain z and miss c. M_z′ is one of them, because z and z′ are different leaves and so z ∈ M_z′. The members aᵢ and bⱼ are not M_z′, which contains p and q, and they miss c; so they all miss z. Then every entry is z. Contradiction.

*(ii)* By (i), X[a, b] = z exactly if a and b both miss z. So the table A′ × B′ is partitioned into rectangles R_z × S_z. Suppose that (ii) fails, and take P × Q with |P| + |Q| smallest such that no z occurring in P × Q has R_z ⊇ P or S_z ⊇ Q. Then |P|, |Q| ≥ 2, and by the property of 2 × 2 tables they are not both 2. All rectangles below are restricted to P × Q.

For each row i, the table without row i has a symbol cᵢ as in (ii), and it is none for P × Q. A symbol that fills all of Q would still do so; hence R(cᵢ) = P ∖ {i}. In the same way each column j gives a symbol dⱼ with S(dⱼ) = Q ∖ {j}.

- *Case cᵢ = dⱼ for some i, j.* Its rectangle is (P ∖ {i}) × (Q ∖ {j}). Let |P| ≥ 3; otherwise exchange the two sides. For i′ ≠ i the rectangle of cᵢ′ has the rows P ∖ {i′}, which meet P ∖ {i}. So its only column is j. For two such rows i′ and i″ both rectangles lie in column j and have row i in common, but cᵢ′ ≠ cᵢ″. Contradiction.
- *Case cᵢ ≠ dⱼ for all i, j.* The rectangles (P ∖ {i}) × S(cᵢ) and R(dⱼ) × (Q ∖ {j}) are disjoint, so S(cᵢ) = {j} or R(dⱼ) = {i}. Each i allows at most one j of the first kind, and each j at most one i of the second kind. So |P|·|Q| ≤ |P| + |Q|, and |P| = |Q| = 2. Contradiction. ∎

## E. In a smallest counterexample every pair is missed often

**Theorem E (any breadth).** Let F be a counterexample with N smallest in a class of families that is closed under taking union-closed subfamilies, for example all families, or all families of breadth at most 3. Then every two points are missed together by at least k nonempty members.

*Proof.* Let {p, q} be the best pair. Suppose that the statement is false. Then |T| ≤ k. By Theorem B and |D| ≤ |T| − 1 we get |T| = k and |D| = k − 1. So D consists of the largest member and the M_c with c ∈ V, where V is the set of points other than p and q. From f(p) + f(q) = N both p and q are tight, and |A| = |B|.

For a leaf z the only member of D missing z is M_z: such a member is some M_c, it lies in M_z, and z is a leaf. This gives (H), so Lemma 2 applies. Write P(c) for the set of points of V missed by M_c, and C(g) for the set of points of V missed by a member g. If a and b miss a common leaf z, then C(a) ∩ C(b) = P(z), and z is the only leaf in P(z).

**Step 1. Every c ∈ V is missed by some a ∈ A and by some b ∈ B.** Suppose that all of A contains c. There is a leaf l with c ∈ P(l), and all of A contains l. By step 1 in the proof of B, |T_l| ≤ |A^l| = 0. The sets missing l are B^l, D^l = {M_l} and all of T, and their number is at least N/2 + 1 = |A| + |T|, the empty set counted. So |B^l| ≥ |A| − 1 = |B| − 1, and |B_l| ≤ 1. The members containing exactly one of p and l are M_l and those of B_l. M_l is irreducible, because a part of it that contains p and misses l can only be M_l.

- *B_l is empty.* Remove M_l and a minimal member of A. By Lemma 1 some tight point is missed by both; it is not p or q, so it is in V, and it is a leaf. The only leaf missed by M_l is l. So l is tight. But f(l) = f(p) − 1. Contradiction.
- *B_l = {b′}.* The members with both or none of p and l form a union-closed family. So P = {M_l, b′} can be removed, and some tight point is missed by both. It is l again, but b′ contains l. Contradiction.

The same holds with A and B exchanged.

**Step 2.** By Lemma 2 (ii) some tight leaf z is missed by all minimal members of A, or by all minimal members of B. Say by all minimal members of A.

**Step 3. B^z has one member.** By step 1 some minimal member b₀ of B misses z. For every minimal a ∈ A we have C(a) ∩ C(b₀) = P(z). By step 1 the sets C(a) cover V. So C(b₀) = P(z). This determines b₀, so b₀ is the only minimal member of B missing z. Every member of B^z contains b₀, and together with a minimal a it misses exactly P(z); so as before it misses exactly P(z), and it equals b₀. Hence B^z = {b₀}.

**Step 4.** As z is tight, |A^z| + |B^z| + |D^z| + |T^z| = |A| + |T|. So |A_z| + |T_z| = 2. Also |T_z| ≤ 1: if T_z is not empty, then it contains the largest member x of T, and a ∪ x ∈ A_z for every a, so A_z is not empty.

**Step 5. z is almost a twin of q.** The members containing exactly one of q and z are P = {b₀, M_z} ∪ A_z ∪ T_z, four members. The others form a union-closed family. By Lemma 1 some c has |P^c| − |P_c| ≥ 1 + N − 2f(c) ≥ 1.

- For c = q and c = z the left side is 0.
- For c = p it is (1 + |T_z|) − (1 + |A_z|) ≤ 0.
- For c ∈ V outside P(z), both b₀ and M_z contain c, so it is at most 0.

So c ∈ P(z) and c ≠ z. Then c is not a leaf, so it is not tight, and the right side is at least 3. So all four members miss c, and f(c) ≥ N/2 − 1. But every member containing c contains z, and the two members of A_z ∪ T_z contain z and not c. So f(c) ≤ N/2 − 2. Contradiction. ∎

**Corollary.** Let F be a counterexample with the fewest members. Then N ≥ 4k + 2. So, with the empty set counted, every counterexample has at least 4q + 3 members, where q is the smallest number of points in any counterexample.

*Proof.* Let p be a tight point and m = N/2. The members missing p are m nonempty sets, they form a union-closed family, and it is no counterexample. So some s lies in at least (m + 1)/2 of them, and at most (m − 1)/2 members miss both p and s. By Theorem E, k ≤ (m − 1)/2. Finally k ≥ q. ∎

The gain over the known bound 4q − 1 is small, and it is only in the bound that is linear in q. In absolute numbers more is claimed: [S. Huang](https://github.com/shenhuang343/frankl) (December 2026, AI-assisted) announces that a counterexample has at least 731 members. We have not checked this.

Theorem E alone does not settle breadth at most 3: there are families of breadth 3 in which every pair is missed by more than k members (example E3 below).

## F. Breadth at most 3: phi is not one to one

**Theorem F.** Let F be a counterexample of breadth at most 3 with N smallest among those, and {p, q} the best pair. Then the map phi: D → T from section D is not one to one.

**Consequence.** Let h be the number of members of T that are not of the form phi(d). As |D| ≤ |T| − 1, in such an F h ≥ 2, and |D| exceeds the number of values of phi by at least 1 and at most h − 1.

*Proof.* Suppose that phi is one to one. Then section D applies. By D1 all points other than p and q lie in x, so V = x. By the proof of B every M_c with c ∈ V is in D. Let a and b both miss a leaf z. By D4 a ∪ b is some M_c, and it lies in M_z, so it is M_z. This is (H), and Lemma 2 applies. For a and b missing a common leaf z we have C(a) ∩ C(b) = P(z), where C(g) is the set of points of x missed by g. By D6 every point of x is missed by some minimal member of A and by some minimal member of B. Let A′ and B′ be the sets of minimal members.

**Stage 1.** By Lemma 2 (ii) some leaf z₁ is missed by all of A′ or by all of B′. Say by all of A′; A and B play the same part in what follows. Let b₀ ∈ B′ miss z₁. As in step 3 of the proof of E, C(b₀) = P(z₁), b₀ is the only member of B′ missing z₁, and B^{z₁} = {b₀}. By D6, |T_{z₁}| = 1, so T_{z₁} = {x}. So L_{z₁} is the largest member of T ∖ {x}. Also P(z₁) = {z₁}: for another point c of P(z₁), D7 gives L_c ⊋ L_{z₁}, so L_c = x, but L_c misses c ∈ x.

**Stage 2.** Let B₁ = B′ ∖ {b₀}. Its members contain z₁. B₁ is not empty: otherwise x = C(b₀) = {z₁}, |T| ≤ 2, but D contains M_{z₁} and the largest member, so |D| ≥ |T|. By Lemma 2 (ii) for A′ × B₁ there is a leaf z₂, and z₂ ≠ z₁ because the members of B₁ contain z₁.

- *All of A′ miss z₂.* As in stage 1, T_{z₂} = {x}, and L_{z₂} is the largest member of T ∖ {x}, which is L_{z₁}. This contradicts D7.
- *So all of B₁ miss z₂.* Let a ∈ A′ miss z₂. For b ∈ B₁ we have C(a) ∩ C(b) = P(z₂), and the sets C(b) with b ∈ B₁ cover x ∖ {z₁}. The point z₁ is not in P(z₂), because z₂ is the only leaf in P(z₂). So C(a) = {z₁} ∪ P(z₂). So this a is unique; call it a₁. Every member of A^{z₂} contains a₁ and misses P(z₂), so there are at most two of them, and |T_{z₂}| ≤ 2. T_{z₂} = {x} is impossible as above. So T_{z₂} = {x, t}. Here t ⊆ L_{z₁}, so z₂ ∈ L_{z₁} and t = L_{z₁}. So L_{z₂} is the largest member of T ∖ {x, L_{z₁}}. Also P(z₂) = {z₂}: for another point c of P(z₂), L_c ⊋ L_{z₂} would be x or L_{z₁}; x is impossible, and L_{z₁} contradicts D7. So C(a₁) = {z₁, z₂}.

**Stage 3.** Let A₁ = A′ ∖ {a₁}. Its members contain z₂. A₁ is not empty: otherwise x = {z₁, z₂}. Every member of T other than x and L_{z₁} misses both points, so it is the empty set, and |T| ≤ 3; but D contains M_{z₁}, M_{z₂} and the largest member. By Lemma 2 (ii) for A₁ × B₁ there is a leaf z₃. It is not z₁, because the members of B₁ contain z₁, and not z₂, because the members of A₁ contain z₂.

- *All of B₁ miss z₃.* A member a of A₁ missing z₃ satisfies, as in stage 2, C(a) = {z₁} ∪ P(z₃). The member a₁ contains z₃, so every member of A^{z₃} contains this a; there are at most two of them, and |T_{z₃}| ≤ 2. As in stage 2, T_{z₃} = {x, L_{z₁}}, and L_{z₃} is the largest member of T ∖ {x, L_{z₁}}, which is L_{z₂}. This contradicts D7.
- *All of A₁ miss z₃.* Let b ∈ B₁ miss z₃. For a ∈ A₁ we have C(a) ∩ C(b) = P(z₃), and the sets C(a) with a ∈ A₁ cover x ∖ {z₁, z₂}. The member b contains z₁ and misses z₂. So C(b) = {z₂} ∪ P(z₃). Also b₀ contains z₃, so every member of B^{z₃} contains this b and misses P(z₃); there are at most two of them, and |T_{z₃}| ≤ 2. Again L_{z₃} = L_{z₂}, a contradiction. ∎

Breadth at most 3 is used only in section D and for the class of families in Lemma 1.

## Statements that are false

Each of these would have been enough for breadth at most 3, or would have helped. `pair_examples.py` builds the families E1 to E6 and computes the numbers from the definitions. In all of them some point lies in well over half of the members, so none of them is close to a counterexample to Frankl's conjecture.

| Statement | Example |
|---|---|
| Every pair with \|T\| smallest has \|D\| ≥ \|T\| (breadth 3) | E1: 30 members, 8 points; one such pair has \|D\| = 3 and \|T\| = 4 |
| Some pair is missed by at most k − 2 nonempty members (breadth 3) | E2: 57 members, 7 points; every pair is missed by 6 |
| Some pair is missed by at most k nonempty members (breadth 3) | E3: 358 members, 14 points; every pair is missed by at least 15 |
| If M_s is minimal among all M_c, then A^s and B^s have together at least 2\|T_s\| paid members (breadth 3) | E4: 133 members, 11 points; 5 + 5 paid members and \|T_s\| = 6 |
| For the best pair at most one member of T is not of the form phi(d) (breadth 3) | E5: 100 members, 10 points; two such members |
| The best pair has \|D\| ≥ \|T\| (no bound on the breadth) | E6: 132 members, 10 points after removing twins; \|D\| = 15 and \|T\| = 16 |

```
python3 pair_examples.py        # about 1 second, standard library only
```

## Earlier work

- I. Roberts and J. Simpson, [*A note on the union-closed sets conjecture*](https://ajc.maths.uq.edu.au/pdf/47/ajc_v47_p265.pdf), Australas. J. Combin. 47 (2010), 265–267: every counterexample has at least 4q − 1 members, q as above. According to the survey of Bruhn and Schaudt ([arXiv 1309.3297](https://arxiv.org/abs/1309.3297)) Lo Faro had this bound earlier. We read Roberts and Simpson, not Lo Faro. They also remove irreducible members from a smallest counterexample.
- C. Tian, [arXiv 2608.25147](https://arxiv.org/abs/2608.25147) (2026): two points of frequency N/2 are missed together by at least k − 1 members of a smallest counterexample (Lemma 2.7); the members that can be removed together are used there as well (Proposition 7.2).
- [TheCoolCateth/frankl-union-closed-sets](https://github.com/TheCoolCateth/frankl-union-closed-sets) (December 2026): which sets of four members can be removed.

arXiv, alphaXiv and GitHub were searched on 2 January 2027 for bounds on the number of members missing a pair and for improvements of 4q − 1. Theorem E was not found for general pairs, nor the bound 4q + 3. The search went by titles, abstracts and keywords, so work in other terms may have been missed.
