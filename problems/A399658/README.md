# A399658

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** For a walk whose jump sizes are visit counts, is a(n) ≥ n^2 − 5n?

- `walk.cpp` computes a layered deficit structure that matches direct simulation for n ≤ 3000 (`./walk test`). The OEIS author's suggested route is a maximum deficit ≤ 3 at every vertex.
- **Result: no vertex of deficit 4 for k ≤ 2·10^6**, plus powers of two to 2^26 and 4904 hand-picked dangerous k ≤ 8·10^6.
- Note: the conjecture as formalized only needs the *average* deficit to be ≤ 3, which is much weaker. The largest average observed for k ≤ 20000 is about 2.19 (at k = 2^14).
