# A195441

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question (Kellner).** The n ≥ 1 with a(n−1) = rad(n+1) are exactly 3, 5, 8, 9, 11, 27, 29, 35, 59. Kellner proved the set is finite, but the proof is not effective.

- Uses the Kellner–Sondow formula: a(n−1) is the product of the primes p ≤ (n+1)/(2 + ((n−1) mod 2)) whose base-p digit sum of n is at least p. `verify.py` checks this against the definition for small n.
- `search.c` rules out n by exhibiting such a prime that does not divide n+1. Only 50 values of n survive the fast sieve, and each is then checked exactly.
- **Result: no 10th solution for n ≤ 10^11** (`run_1e11.txt`).
