# Members that are unions of many independent members

[← Breadth at most 3](README.md)

**Partial result, 31 December 2026. It holds for every breadth, but it says nothing about members of low rank, so it does not prove Frankl's conjecture for breadth at most 3. No mathematician has checked the proofs.**

## Setting

F is a finite union-closed family. Members x₁, …, x_a of F are *independent* if each x_i has a point that lies in no other x_k. Such a point is a *private point* of x_i. The *breadth* b of F is the largest number of independent members; we assume b ≥ 1. The *rank* of a nonempty member m is the largest a for which m is the union of a independent members. Every nonempty member has rank at least 1 and at most b. Call m *full* if its rank is b. Full members exist: the union of b independent members is one.

For each nonempty member m fix a representation m = x₁ ∪ … ∪ x_a as a union of independent members, where a is the rank of m, and fix a private point t_i of each x_i. The a points t₁, …, t_a are the *tokens* of m. They are different points of m.

## Results

**Lemma 1.** Let m have tokens t₁, …, t_a and let m′ have tokens t′₁, …, t′_{a′}. At most b of these a + a′ tokens are *uncovered*, where t_i is uncovered if t_i ∉ m′, and t′_k is uncovered if t′_k ∉ m.

*Proof.* Let m = x₁ ∪ … ∪ x_a and m′ = x′₁ ∪ … ∪ x′_{a′} be the fixed representations. Take all x_i with t_i uncovered and all x′_k with t′_k uncovered. The point t_i lies in no other member of the first representation, and it lies in no x′_k, because it is not in m′. In the same way t′_k lies in no other member of this collection. So the members taken are independent and different, and there are at most b of them. ∎

**Theorem 2.** Let 1 ≤ r ≤ b, and let G be the set of members of rank at least r, with g = |G|. Then some point lies in at least

(1 − b/(2r))·g + b/(2r)

members of G. In particular (r = b), **some point lies in at least (g + 1)/2 of the g full members.**

*Proof.* For m in G let P_m(m′) be the share of the tokens of m that lie in m′. For m ≠ m′ in G, Lemma 1 and the ranks a, a′ ≥ r give P_m(m′) + P_{m′}(m) ≥ 2 − b/r, because each uncovered token costs at most 1/r. For m = m′ the sum is 2. Add this up over all ordered pairs. With f_G(p) the number of members of G that contain p, the left side is 2·Σ_m (average of f_G over the tokens of m). The right side is at least (2 − b/r)·g(g − 1) + 2g. So the mean over m in G of the average of f_G over the tokens of m is at least (1 − b/(2r))(g − 1) + 1 = (1 − b/(2r))·g + b/(2r). Some point has at least this value. ∎

**What this gives for Frankl's conjecture.** If all nonempty members are full, the conjecture holds for F. In general some point p has f(p) ≥ (g + 1)/2, so a counterexample that contains ∅ and has N members has at least one nonempty member that is not full. For breadth 3 the theorem gives one half for the members of rank 3 and one quarter for the members of rank at least 2. The open part is families with many members of rank 1 or 2. In small random families most members are of this kind, so Theorem 2 alone settles few families.

We do not know whether the constant 1/2 for full members is best possible for large g.

## Families made of long chains

The same kind of count shows why examples built from a few long chains do not lead to a counterexample.

Let the ground set be split into blocks B₁, …, B_q, each with a fixed order of its points. Let p_i be the first point of B_i. For two disjoint sets S and A of blocks, the *cell* (S, A) is the set of all unions of the blocks in S and one proper nonempty beginning of each block in A. The size of a cell is the product of |B| − 1 over the blocks B in A. A *pattern* is a finite list of cells whose union is union-closed for all block sizes under consideration.

**Theorem 3.** Fix a pattern in which some cell has nonempty A, and fix positive integers l₁, …, l_q. Let |B_i| = l_i·n for every block that occurs in some A; the other blocks do not change. Let D be the largest |A| in the pattern, and let k be the number of cells with |A| = D. Then, as n → ∞, some first point p_i lies in at least a share 1/2 + 1/(2k) − o(1) of all members.

*Proof.* The cells with |A| = D contain all but a share o(1) of the members. Take two of them, (S, A) and (S′, A′), possibly equal. In the union of a member of the first and a member of the second, each block in A but not in S′, and each block in A′ but not in S, shows a proper nonempty beginning, and all other blocks that occur are complete. So this union lies in a cell with exactly that many cut blocks, and there are at most D of them. Let s = |A ∩ A′|. The union A ∪ A′ has 2D − s blocks, so at least D − s of them are blocks of A in S′ or blocks of A′ in S.

A block of A has its first point in every member of (S′, A′) if it lies in S′ or in A′. So the number of blocks of A whose first point lies in every member of (S′, A′), plus the same number with the two cells exchanged, is at least (D − s) + 2s = D + s.

Now choose the two cells independently, each with probability proportional to its size, and choose a block uniformly in A. By symmetry the expected share of the members, counted in the cells with |A| = D, that contain the first point of this block is at least (D + E(s))/(2D). The two cells are equal with probability at least 1/k, and then s = D. So the share is at least 1/2 + 1/(2k), and some first point reaches it. ∎

That some point lies in more than half of the members of such a family for large n is not new. The breadth of such a family is at most q, because two beginnings of the same block are nested, and [Martín Salvador](https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/union_closed_bounded_vc) (December 2026) proved this for all sufficiently large families of bounded breadth. Theorem 3 only adds a short direct proof for this special kind of family, and the explicit surplus 1/(2k).

## What was checked

- The proofs were written by hand by one AI session. Other AI sessions read Lemma 1, Theorem 2 for r = b, and Theorem 3 again and found no error. Theorem 2 for r < b was added in the last reading.
- `three_point_sets/check_full_members.py` tests Lemma 1 and Theorem 2, for all r, on random families. It uses only the standard library and takes about a second.
- Search for earlier work on 31 December 2026: arXiv and alphaXiv (two searches), the web, GitHub issues, and the texts on bounded breadth in [Dugongue/MathProofs](https://github.com/Dugongue/MathProofs) and in Martín Salvador's repository, which were searched for the key words. Nothing that states Lemma 1 or Theorem 2 was found. The proofs are short, so they may exist in other words.
