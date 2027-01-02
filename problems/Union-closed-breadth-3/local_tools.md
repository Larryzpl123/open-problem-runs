# Three tools for union-closed families

[← Breadth at most 3](README.md)

**Partial result, 1 January 2027. These are tools. They do not prove Frankl's conjecture for breadth at most 3. No mathematician has checked the proofs, and they are not in Lean.**

**Setting.** F is a finite union-closed family of nonempty sets with N′ members, and f(p) is the number of members that contain the point p. Frankl's conjecture (without the empty set as a member) asks for a point with f(p) ≥ N′/2. The *breadth* of F is the largest k for which some k members each have a point that lies in none of the other k−1.

**What is not new.** That one of the two points of a two-point member lies in at least half of the members is due to Sarvate and Renaud (see Bruhn and Schaudt, *The journey of the union-closed sets conjecture*, Section 4). Lemma 1 uses the same injection. Weights on points, compared on groups of members that agree outside a fixed set, are the method of Poonen (same survey, Section 5); Lemma 2 is in that spirit, but lets weights outside the set enter.

## 1. Two points of one member

**Lemma 1.** Let W be a member and c, c′ ∈ W (c = c′ is allowed). Let I be the set of members that contain neither c nor c′. Suppose that X ↦ X ∪ W is injective on I. Then f(c)+f(c′) ≥ N′. If moreover no member of I is contained in W, then f(c)+f(c′) ≥ N′+1.

*Proof.* The sets X ∪ W with X ∈ I are |I| different members, and they contain c and c′. So at least |I| members contain both points, and f(c)+f(c′) = N′ + #(both) − #(neither) ≥ N′. If no member of I is contained in W, then W is not one of the sets X ∪ W, and it contains both points too. This gives one more. ∎

So c or c′ lies in at least half of the members. If W is a minimal member, then no member of I is contained in W.

**Corollary.** If two points c, c′ of a member V meet every member that meets V, then f(c)+f(c′) ≥ N′+1.

*Proof.* The members in I are disjoint from V, so X = (X ∪ V) \ V, and X ↦ X ∪ V is injective. None of them is contained in V. ∎

## 2. Weights inside and outside one member

Let V be a member. Put A = {X ∈ F : X ∩ V = ∅}, and let B be the set of members that meet V and are neither V nor of the form X ∪ V with X ∈ A. Let ν be a nonnegative weight on the points of V and μ a nonnegative weight on the points outside V, with total weights |ν|+|μ| = 2. Write w(X) = ν(X ∩ V)+μ(X \ V).

**Lemma 2.** Suppose that

1. for every set Y, the sum of w(X)−1 over all X ∈ B with X \ V = Y is ≥ 0, and
2. (|ν|−1)+Σ_{X∈A}(2μ(X)−|μ|) > 0.

Then some point lies in more than N′/2 members.

*Proof.* F is the disjoint union of A, {X ∪ V : X ∈ A}, {V} and B, and X ↦ X ∪ V is injective on A. A member X ∈ A and its partner X ∪ V contribute (μ(X)−1)+(|ν|+μ(X)−1) = 2μ(X)−|μ| to the sum of w−1, V contributes |ν|−1, and B contributes ≥ 0. So Σ_{X∈F}w(X) > N′. The left side is Σ_p w(p)f(p), where the weights have total 2. Hence f(p) > N′/2 for some p. ∎

Condition 1 holds in particular if w(X) ≥ 1 for every X ∈ B. Two special cases:

- |ν| = 2, with weight 1 on each of c and c′, or weight 2 on c if c = c′: this is the corollary above.
- |ν| = |μ| = 1 on single points c ∈ V and u ∉ V: if every member that meets V contains c or u, and u lies in more than half of the members disjoint from V, then c or u lies in more than N′/2 members.

## 3. A law on the points of a family of breadth at most 2

Let D be a finite union-closed family with d ≥ 2 members and largest member T. For a member w ≠ T let B_w be a smallest set of points of T that is disjoint from w and meets every member not contained in w. Then w is the largest member disjoint from B_w. Such a set exists, since T \ w has these properties. (If there are several smallest sets, choose one.)

*If D has breadth at most 2, then |B_w| ≤ 2.* As B_w is smallest, for each r ∈ B_w some member u_r meets B_w only in r. So the members u_r, r ∈ B_w, have private points, and there are at most 2 of them.

**Theorem 3.** Suppose |B_w| ≤ 2 for all w ≠ T. Choose w uniformly among the d−1 members different from T, then a uniform point of B_w. Let λ be the law of this point, and λ(s) the probability that it lies in the set s. Then

1. the average of λ(u) over the members u of D is at least 1/2;
2. for every set s, 2λ(s)−1 ≥ −(j(s)−1)/(d−1), where j(s) is the number of different sets x ∪ s with x ∈ D.

Both bounds are attained. Part 1 gives a point that lies in at least half of D. Part 2 limits what a set s outside D can lose against this law. The loss is small only if j(s) is small compared with d.

*Proof.* Put h(w,u) = |B_w ∩ u|/|B_w|. If u is not contained in w, then u meets B_w, so h(w,u) ≥ 1/2, and h(w,u) = 1 if |B_w| = 1. If u is contained in w, then h(w,u) = 0.

*Part 1.* We show that the sum of h(w,u) over all ordered pairs w ≠ u with w ≠ T is at least d(d−1)/2, the number of unordered pairs. Dividing by d(d−1) gives the claim. The pair {w,T} contributes h(w,T) = 1. Let w, u ≠ T.

- If neither contains the other, the pair contributes h(w,u)+h(u,w) ≥ 1. It contributes at least 3/2 if one of B_w, B_u has one point, and 2 if both have.
- If u ⊊ w, the pair contributes h(u,w). This is 1, except when B_u = {r,s} with r ∈ w and s ∉ w; then it is 1/2, and 1/2 is missing.

In the exceptional case let v be the largest member that does not contain r. It exists, because u does not contain r, and v ≠ T. Here B_v = {r}. Since B_u is smallest, {r} alone does not have the property required of B_u, so v is not contained in u, hence s ∈ v. So s ∈ v \ w and r ∈ w \ v: neither of v, w contains the other. Every member contained in v ∩ w is disjoint from {r,s}, hence contained in u, so u is the largest member contained in v ∩ w. We charge the missing 1/2 to the pair {v,w}.

Given the pair {v,w} and which of the two plays the part of v, the member u is determined. If |B_w| = 2, then only v can play this part, so the pair is charged at most once, and it has 1/2 to spare. If |B_w| = 1, it is charged at most twice, and it has 1 to spare. So every missing 1/2 is covered.

*Part 2.* Let S be the set of w ≠ T for which B_w is disjoint from s. The map w ↦ w ∪ s is injective on S: if w ∪ s = w′ ∪ s, then B_w is disjoint from w ∪ s, so from w′, hence w′ ⊆ w, and in the same way w ⊆ w′. Also w ∪ s ≠ T ∪ s, because B_w ⊆ T is nonempty and disjoint from w ∪ s. So |S| ≤ j(s)−1. Each w ∈ S contributes −1 to the sum of 2|B_w ∩ s|/|B_w|−1 over all w ≠ T. Every other w contributes at least 0, because |B_w| ≤ 2. Hence (d−1)(2λ(s)−1) ≥ −(j(s)−1). ∎

## 4. Check by computer

`local_tools_check.py` tests the three statements on random families in exact arithmetic. The proofs do not use it.
