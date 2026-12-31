# A small member that meets every member

Notation and (1.1)–(1.4) are in `proof.md`. These proofs were found and written by an AI system; one separate AI session has checked them, and no mathematician has.

A **trace family** on a finite set W is a family of nonempty subsets of W that is closed under union and contains W. Its breadth is defined as for F.

## Statements

**Theorem 8.** *Let F have breadth at most 3, and let W ∈ F be a member with at most five points that meets every nonempty member. Then some point of W has frequency at least N/2.*

W need not be a minimal member, and nothing is assumed about the other minimal members. For |W| ≤ 3 the proof below does not use the bound on the breadth.

**Proposition 9.** *Let F be any finite union-closed family with ∅ ∈ F, and let M be a minimal member with at most four points that meets every nonempty member. Then some point of M has frequency at least N/2. For every size of at least five points this becomes false.*

Both conditions on M matter.
- *Without "meets every member":* there are families whose unique smallest member has three points, none of frequency at least N/2 (Renaud and Sarvate; Poonen 1992). By Proposition 9, such a family must have members disjoint from its smallest member.
- *Without "is a member":* for every k ≥ 3 there are families with a k-point transversal that contains no point of frequency at least N/2 ([Dugongue/MathProofs](https://github.com/Dugongue/MathProofs/tree/main/FranklThreePointTransversals)). There the transversal is not a member.

For one and two points, Proposition 9 is the classical observation of Sarvate and Renaud, which does not even need the meeting condition.

The method is Poonen's decomposition of a family over a fixed set (B. Poonen, *Union-closed families*, J. Combin. Theory Ser. A 59 (1992)). The statements are short and close to Poonen's, so they may be folklore; we found them nowhere.

## Fibres

Let W ∈ F meet every nonempty member, and k = |W|. For Y disjoint from W put

  A_Y = {S ⊆ W : S ∪ Y ∈ F}.

Every member X lies in exactly one of these, namely the one with Y = X \ W and S = X ∩ W. So for weights c on W,

  Σ_{X∈F} c(X) = Σ_Y Σ_{S∈A_Y} c(S).   (∗)

The fibres have four properties.
- **(F1)** A_Y is closed under union, because (S ∪ Y) ∪ (S′ ∪ Y) = (S ∪ S′) ∪ Y.
- **(F2)** If A_Y is not empty, it contains W, because (S ∪ Y) ∪ W = W ∪ Y.
- **(F3)** If Y ≠ ∅, every S ∈ A_Y is nonempty, because S ∪ Y meets W.
- **(F4)** A_∅ consists of ∅ and the members inside W. If W is a minimal member, A_∅ = {∅, W}.

So every nonempty A_Y with Y ≠ ∅, and A_∅ \ {∅}, is a trace family on W.

**Traces have breadth at most 3.** Let T be the family of all traces X ∩ W of nonempty members X. Then T is a trace family on W. If F has breadth at most 3, so does T: suppose four traces S_i = X_i ∩ W each had a point p_i outside the union of the other three. Then p_i ∈ X_i. Also p_i ∉ X_j for j ≠ i, because p_i ∈ W and X_j ∩ W = S_j. So X_1, …, X_4 would be irredundant. Every fibre is a subfamily of T.

## The finite lemma

**Lemma 10.**
- *(a) For k ≤ 4, every trace family on k points has average size at least k/2, and for k ≤ 3 strictly more than k/2.*
- *(b) For k = 4 and k = 5, let T be a trace family of breadth at most 3 on W. Then there are weights c ≥ 0 on W with total mass 1 such that Σ_{S∈A} c(S) > |A|/2 for every trace family A ⊆ T.*

Both parts are finite checks, done by `small_member/check_small_member.py` in integer arithmetic, with the standard library only.

*(a)* The program lists all trace families on k ≤ 4 points: 1, 4, 45 and 2271 of them. The least averages are 1, 4/3, 12/7 and 2. For k = 4 equality holds, for example for {1, 2, 12, 1234}.

*(b)* The program lists all trace families of breadth at most 3 on four and on five points: 2270 and 1 330 499 of them. Among them, 4 and 200 are maximal under inclusion. For every maximal family the file `small_member/weights.json` stores integer weights, and the program checks the strict inequality for every trace family inside it.
- The least normalized slack (Σ c(S) − |A|/2)/|A| is 437/13986 for k = 4 and 2/143 for k = 5.
- A smaller T is contained in a maximal one and takes its weights.

**Why the listing is complete.** It starts from {W} and repeatedly adds any proper nonempty subset, then closes under union. A 4-set of irredundant members stays irredundant in a larger family, so families of breadth greater than 3 can be dropped at once. Every trace family is reached by adding its own members one by one; all intermediate families lie inside it, and from every family reached all subsets are tried.

## Proofs

**Proof of Proposition 9.** Take c uniform on M. By (∗) and (F1)–(F3), each fibre with Y ≠ ∅ contributes at least |A_Y|/2, by Lemma 10(a). By (F4), A_∅ = {∅, M} contributes c(∅) + c(M) = 1 = |A_∅|/2. So Σ_{x∈M} c(x)·freq(x) = Σ_X c(X) ≥ N/2, and some point of M has frequency at least N/2. ∎

**Proof of Theorem 8.** Choose c as follows. If k ≤ 3, take c uniform on W. If k = 4 or 5, take the weights of Lemma 10(b) for the trace family T of all traces. In both cases, Σ_{S∈A} (2c(S) − 1) > 0 for every trace family A that occurs below.

The nonempty members are partitioned as follows:
- the sets S ∪ Y with Y ≠ ∅ and S ∈ A_Y;
- the members of A_∅ \ {∅}.

Each block is a trace family inside T (it contains W), so each contributes a positive amount to Σ (2c(X) − 1). Hence Σ_{X≠∅} (2c(X) − 1) > 0, and (1.3) with m = 1 gives the claim. For k ≤ 3 only Lemma 10(a) was used, which needs no bound on the breadth. ∎

## Five points without a bound on the breadth

Take points 1, …, 8 and let F consist of ∅ and all unions of the 13 sets

  {1,7}, {3,7}, {1,7,8}, {2,6,8}, {3,7,8}, {4,6,8}, {5,6,8}, {1,6,7,8}, {2,6,7,8}, {3,6,7,8}, {4,6,7,8}, {5,6,7,8}, {1,2,3,4,5}.

- N = 49. The set M = {1,2,3,4,5} is a minimal member and meets every nonempty member.
- Each of the points 1, …, 5 lies in 24 < 49/2 members. Points 6, 7 and 8 lie in 39, 39 and 43 members.
- By Theorem 8, F has breadth greater than 3.

Replacing the point 1 by several copies, which lie in the same members, gives examples in which M has any larger number of points.

## Consequences in this folder

- **Any two minimal members meet.** Then every nonempty member, containing a minimal member, meets every minimal member. So Theorem 8 settles all such families with a minimal member of at most five points.
- **The 27-member example** at the end of `more_members.md` is settled: its minimal member {2,3,6} meets every nonempty member. Proposition 9 is already enough here.
- **Two disjoint minimal members V₁, V₂, and every member meets V₁ ∪ V₂:** settled if |V₁| + |V₂| ≤ 5.

## What was checked

- `small_member/check_small_member.py` re-lists all trace families from scratch and checks the stored weights exactly. It also checks the 49-member example. It rejects weights that were damaged on purpose.
- A separate AI session listed the trace families in a different order (adding sets from large to small, each family once) and obtained the same counts and the same maximal families. It found other weights that also pass, with least slack 1/32 and 1/71.
- In random families of breadth at most 3, every member of at most five points that meets every nonempty member was tested, several million times with repetitions. No exception was found.

```
cd problems/Union-closed-breadth-3/small_member
python3 check_small_member.py weights.json     # about 7 minutes, standard library only
```

**Where the method stops.** The same argument with six points fails: some trace families of breadth 3 on six points have no weights that work for all their trace subfamilies. Six-point members are therefore not covered.
