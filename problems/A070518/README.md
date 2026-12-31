# A070518

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** a(n) = Φ_n(n). Known: 283411^2 divides a(28341). What is the least n > 28341 with a(n) not squarefree?

- For n > 1, a prime p divides Φ_n(n) only if ord_p(n) = n, which forces p = kn + 1. In that case v_p(Φ_n(n)) = v_p(n^n − 1), and k = 1 is impossible for n > 2. So a square factor needs a prime p = kn + 1 with k ≥ 2, ord_p(n) = n and n^n ≡ 1 (mod p^2). `xcheck.py` confirms this criterion against exact values for n ≤ 300.
- `search.c` tests every pair with k^2·n ≤ 2·10^10. Equivalently, for every 28341 < n ≤ 5·10^9 it excludes square factors p^2 with p ≤ sqrt(2·10^10·n).
- Control: for n ≤ 28341 it finds exactly n = 28341, p = 283411.
- **Result: no square factor found in that range** (`runs.txt`, about 1.1·10^9 primes tested). This cannot settle the question by itself, since a larger prime square could divide a smaller term.
