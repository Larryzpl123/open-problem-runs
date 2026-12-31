# A063880

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** Numbers n with σ(n) = 2·usigma(n). Conjectures: every term is ≡ 108 (mod 216), and 108 is the only primitive term.

**Reduction.** σ(n)/usigma(n) is multiplicative and equals 1 on squarefree parts. So membership depends only on the powerful part P of n: it is required that ∏ σ(p^e)/(p^e + 1) = 2 over p^e ‖ P. Both conjectures are equivalent to: P = 108 is the only powerful solution.

**Search 1, exhaustive by size (`search_bounded.c`).**
- Depth-first search over powerful P ≤ 10^30. The ratio only increases as factors are added, so a branch is cut once it exceeds 2. A branch is also cut when no admissible extension within the remaining budget can reach 2.
- Primes up to 2·10^8 are enumerated. Any larger prime q can multiply the ratio by less than 1 + 1/(q − 1). The program flags every node whose ratio is close enough to 2 for such a completion to matter.
- At 10^30 the flagged nodes are 108 itself (ratio exactly 2, so any extra factor overshoots) and the pure powers 2^29 to 2^44. For 2^a the remaining budget allows a single large prime q with exponent 2. That would require 3q^2 − Mq + 3 = 0 with M = 2^(a+1) − 1. The discriminant M^2 − 36 is a square only if (M − k)(M + k) = 36, which has no solution with M a large odd number.
- Floating point is used only as a filter. Every candidate is re-checked with exact fractions (`verify_exact.py`), which removed near misses such as 2^3·5^2·157^2·12211^2·34025581^2 (off from 2 by about 10^-15).
- Scale: 3.5·10^10 nodes at 10^30.

**Search 2, last prime unbounded (`search_last_prime.c`).** For every powerful prefix P0 ≤ 10^16, solve exactly for one further prime factor q^2 or q^3 of any size. The condition reduces to a quadratic in q whose discriminant must be a perfect square. Only 108 appears.

```
cd problems/A063880
gcc -O3 -march=native search_bounded.c -o sb -lm && ./sb 28 | python3 verify_exact.py
gcc -O3 -march=native search_last_prime.c -o sl -lm && ./sl 16
```
