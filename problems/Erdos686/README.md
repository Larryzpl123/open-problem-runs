# Erdős 686

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question (variants `four` and `twenty_five`).** Can 4 or 25 be written as ∏(m+i)/∏(n+i), i = 1..k, with k ≥ 2 and m ≥ n + k? PR #7915 excludes k ≤ 4 for both.

- `search.c` solves for m with a floating-point filter and checks candidates exactly modulo two 64-bit primes. It recovers the known witnesses for 9 (k = 3, n = 11, m = 25) and 16 (k = 3, n = 4, m = 13).
- A proven lower bound on n follows from m ≥ n + k.
- **Result: no representation** for k = 5 to 12 with n ≤ 10^9, or for k = 13 to 2000 with n ≤ n_min + 10k^2 + 10^6 (`runs_N4.txt`, `runs_N25.txt`).
