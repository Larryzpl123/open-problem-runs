# A113609

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** Is there q ≥ 10^6 with q and q+2 both prime powers and neither prime? This is p^a − r^b = 2 with odd primes p, r and a, b ≥ 2, a case of Pillai's equation.

- `search.c` enumerates every p^a with a ≥ 3 up to 10^27 and checks q ± 2. Two squares cannot differ by 2, so at least one exponent is ≥ 3.
- `brute_check.py` checks all perfect powers up to 10^12 independently.
- **Result: only (25, 27)** (`run_1e27.txt`).
