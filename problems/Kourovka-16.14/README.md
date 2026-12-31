# Kourovka 16.14

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question (Berkovich).** Let G be a finite 2-group in which every involution is central. Is the rank of G/G^2 at most twice the rank of Z(G)?

**Answer: yes.** Write d for the rank of G/G^2, z for the rank of Z(G), and t for the number of x in G with x^2 = 1.

**Lemma.** For every finite 2-group G, 2^⌈d/2⌉ divides t.
- By Frobenius–Schur, t is the sum of ν(χ)χ(1) over the irreducible complex characters χ, with ν(χ) in {1, 0, −1}.
- G/G^2 is elementary abelian of rank d, so there are exactly 2^d homomorphisms λ from G to {±1}. They act on these characters by χ ↦ λχ. The action preserves χ(1), and it preserves ν(χ) because λ(g^2) = 1.
- Let χ(1) = 2^m. The stabilizer of χ is a subgroup, so it has order 2^j for some j ≤ d. If λχ = χ, then ⟨χ·conj(χ), λ⟩ = ⟨χ, λχ⟩ = 1, so λ is a constituent of χ·conj(χ) with multiplicity 1. Comparing degrees gives 2^j ≤ χ(1)^2, so m ≥ j/2.
- The characters split into orbits, and t is the sum of the orbit contributions. The orbit of χ has 2^(d−j) members and contributes ν(χ)·2^(d−j+m). The exponent is an integer and is at least d − j/2 ≥ d/2, so it is at least ⌈d/2⌉. Hence 2^⌈d/2⌉ divides every contribution, and so divides t.

**Theorem.** If every involution of G is central, then d ≤ 2z.
- The solutions of x^2 = 1 then form the subgroup Ω_1(Z(G)). A finite abelian 2-group of rank z has exactly 2^z such elements, so t = 2^z, and the lemma gives ⌈d/2⌉ ≤ z.
- The factor 2 cannot be lowered: for G = Q8^k, z = k and d = 2k.

**Relation to the literature.** The result is not new in substance.
- The proof of Theorem 1.3 in B. Sambale, *Exponent and p-rank of finite p-groups and applications*, Arch. Math. 103 (2014), 11–20, gives |C : Φ(C)| ≤ 2^(2r), where E is a maximal elementary abelian normal subgroup of rank r and C is its centralizer. It counts involutions and uses a theorem of MacWilliams (Theorem 37.1 in Berkovich, *Groups of Prime Power Order*, Vol. 1). See also [arXiv:2305.02037](https://arxiv.org/abs/2305.02037).
- When every involution is central, E = Ω_1(G) and C = G, which is the statement asked.
- The text of Theorem 37.1 was not consulted, so the proof above may coincide with the one there.
- The proof has not yet been checked by a human mathematician.

**Computer check.** All 58,760 groups of order 2 to 256 in GAP's SmallGroups library; 5,226 satisfy the hypothesis.
- `structural.g` uses GAP's own algorithms. `export.g` and `table_check.c` take only a presentation from GAP, build the full multiplication table, verify the group axioms and evaluate everything element by element. The two agree on every group (`summary.txt`).
- There is no counterexample to the theorem, and `table_check.c` also confirms the lemma for every group. Equality d = 2z holds for 38 groups.

```
cd problems/Kourovka-16.14
for x in 2:1 4:2 8:5 16:14 32:51 64:267 128:2328 256:56092; do
  args="ORD:=${x%:*}; A:=1; B:=${x#*:};"
  gap -q -A --nointeract -c "$args OUT:=\"/tmp/s_${x%:*}.txt\";" structural.g
  gap -q -A --nointeract -c "$args OUT:=\"/tmp/p_${x%:*}.txt\";" export.g
done
cat /tmp/s_*.txt > /tmp/all_s.txt
gcc -O3 table_check.c && cat /tmp/p_*.txt | ./a.out > /tmp/all_t.txt
python3 summary.py /tmp/all_s.txt /tmp/all_t.txt
```
