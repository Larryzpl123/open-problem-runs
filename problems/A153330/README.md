# A153330

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Sequence.** a(n) = s(n+1) − s(n), where s is the number of Collatz steps to reach 1. Conjecture 2 (Lu): 1, 6, 16 occur once and 3 occurs twice. Conjecture 3 (Lu): apart from 1, 3, 6, every |a(n)| has the form 5x + 8y with x, y ≥ 0.

**Background.** PR #10156 on formal-conjectures cites Nikzad, Frinkle and Bagherzadeh (Hexagon 2611.00033) for Conjecture 2. The key input is a computer-assisted bound: writing d = a(n) and j for the difference in odd-step counts, 3/4 < 6^j/2^d < 4/3 for all n except 1, 2, 4, 5, 8.

**Observation: Conjecture 3 follows from the same bound.**
- Derivation: with E, O the even and odd step counts, 2^E/(3^O n) = ρ(n) = ∏ (1 + 1/(3x)) over the odd iterates x. Dividing the identities for n and n+1 gives 6^j/2^d = (n/(n+1))·ρ(n)/ρ(n+1).
- `check_admissible.py` lists every d for which some integer j puts 6^j/2^d strictly inside (3/4, 4/3). Every admissible d has |d| of the form 5x + 8y.
- The values of |d| ≤ 27 not of that form are 1, 2, 3, 4, 6, 7, 9, 11, 12, 14, 17, 19, 22, 27. Every integer ≥ 28 is of that form, since 27 is the Frobenius number of 5 and 8.
- The only delicate case is d = 3, where j = 1 gives exactly 3/4, on the boundary. It is excluded by the strict inequality in the cited bound, which is the same fact needed for the "3 occurs twice" part of Conjecture 2.
- The exceptional n = 1, 2, 4, 5, 8 give a(n) = 1, 6, 3, 3, 16, matching the exceptions in Conjecture 3.
- **Caveat:** this inherits the computer-assisted part of the cited paper, which was not independently verified here.

**Computation (`collatz_diff_search.c`).** For n < 10^10: no counterexample to Conjecture 2 or 3, and 6^j/2^d stays inside (3/4, 4/3) except at the five listed n.
