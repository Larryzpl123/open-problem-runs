# A086766

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** a(n) is the least r > 0 such that n written r times in a row, followed by the digit 1, is prime (0 if none). Conjecture 1 asks for the least m > 1 with a(10^m) ≠ 0. Conjecture 3 asks for the least odd prime p with (10^(p^2) − 1)/(10^p − 1) = Φ_{p^2}(10) prime.

**Structure theorem (proved).**
- Let x = 10^(m+1). The candidate for r is (x^(r+1) − 1)/(x − 1).
- If r + 1 = ab is composite, (x^a − 1)/(x − 1) is a proper factor, so r + 1 must be a prime q.
- The candidate then equals the product of Φ_d(10) over the divisors d of (m+1)q that do not divide m+1. Each factor exceeds 1.
- **Hence a(10^m) is either 0 or q − 1, and it is nonzero exactly when m + 1 = q^k (k ≥ 1) and Φ_{q^(k+1)}(10) is prime.** This contains Firoozbakht's earlier result that a(10^m) = r implies (r+1) | (m+1).
- No covering set or algebraic factorization can rule these out wholesale: for p > 3 every prime factor of Φ_{p^j}(10) is ≡ 1 (mod p^j).

**Computation.**
- `a_check.py` reproduces the first 100 OEIS terms and checks the closed form.
- `parse_kamada.py` reads Makoto Kamada's table of Φ_n(10) for n ≤ 300000 ([stdkmd.net](https://stdkmd.net/), file Phin10.txt). Among prime powers q^j ≤ 300000 with j ≥ 2, every Φ_{q^j}(10) is composite except j = 2, q = 2.
- Of these, 124 have a known factor in the table and 30 are composite only by a failed primality test. 14 of the 30 were re-confirmed here with an independent base-2 Fermat test (`fermat_check.py`, `fermat_results.txt`); the remaining 16 rely on Kamada's results.
- **Result:** no m in [2, 555] has a(10^m) ≠ 0, and no odd prime p ≤ 547 makes Φ_{p^2}(10) prime. The first open case for both is p = 557 (Φ_{557^2}(10), about 309,700 digits).
