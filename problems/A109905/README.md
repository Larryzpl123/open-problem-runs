# A109905

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** a(n) is the largest prime of the form k(n−k)+1 with 1 ≤ k ≤ n/2, or 0 if there is none. Is there n with a(n) = 0 besides 1, 6, 30, 54?

- `search.c` uses deterministic 64-bit Miller–Rabin. `verify.py` reproduces {1, 6, 30, 54} for n ≤ 20000 and spot-checks random n near 10^9.
- **Result: no new n for 10^9 < n ≤ 1.26·10^9** (`run_tail.txt`; OEIS records none up to 10^9). The largest k ever needed to reach a prime in this range was 1440.
