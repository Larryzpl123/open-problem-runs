# MathOverflow 432432

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** Is there an integer z other than −1, 0, 2, 23 with |z^3 + 1| powerful?

- Write a = z + 1 and b = a^2 − 3a + 3, so z^3 + 1 = ab with gcd(a, b) dividing 3. `search.c` enumerates every a whose 3-free part is powerful, both signs, |a| ≤ 10^13. It trial-divides b by primes ≡ 1 (mod 3) up to b^(1/5); after that the cofactor must be 1, a square or a cube, so the test is exact.
- `brute.c` independently factors all |z| ≤ 3·10^5 and finds exactly −1, 0, 2, 23.
- **Result: no new z with |z| ≤ 10^13** (`run_1e13.txt`).
