# Disjoint Golomb rulers, Conjecture 5

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question (Xu–Xiu–Fan–Liang).** For I ≥ 4, can [1, I(I+2)] be partitioned into I Golomb rulers with I+2 marks each?

**Observation.**
- Every ruler in such a partition has length ≤ I(I+2) − 1. With m = I + 2, Conjecture 5 therefore implies G(m) ≤ m^2 − 2m − 1 for all m ≥ 6, where G(m) is the optimal Golomb ruler length.
- Even G(m) < m^2 for all m is open; it is "Hypothesis B" of [Rokicki and Dogon](https://cube20.org/golomb/indexp2.html).
- Rokicki and Dogon report no known ruler of length < m^2 for m = 492,116 to 492,118. So whether Conjecture 5 holds at I ≈ 492,114 to 492,116 depends on their open hypotheses.

**Small cases.**
- `mirror_sat.py` imposes the mirror symmetry x ↦ N + 1 − x pairing the rulers. With it, SAT finds I = 6 in seconds.
- Odd I cannot have a mirror-symmetric partition, because a Golomb ruler symmetric about its center has at most 2 marks.
- **I = 8: a partition exists.** `python3 mirror_sat.py 8 0 kissat404` found one after about 25 hours (90,914 s). `verify_I8.py` checks it directly: the rulers partition [1, 80], each has 10 marks and distinct differences, and x ↦ 81 − x swaps the rulers in pairs.
  - {1,8,11,33,37,38,49,51,57,72}, {9,24,30,32,43,44,48,70,73,80}
  - {3,16,20,26,31,34,58,60,67,79}, {2,14,21,23,47,50,55,61,65,78}
  - {4,10,12,36,41,52,53,56,66,75}, {6,15,25,28,29,40,45,69,71,77}
  - {13,19,22,27,42,46,63,64,74,76}, {5,7,17,18,35,39,54,59,62,68}
