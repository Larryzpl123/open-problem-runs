# A109227

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** a(n) is the 0/1 string of prime indicators for 1..p_n, read as a decimal number (so a(n) = a(n−1)·10^(p_n − p_{n−1}) + 1). a(2) and a(121) are prime. Are there more?

- Terms with n ≡ 0 (mod 3) are divisible by 3 (the digit sum is n). Others are trial-divided by primes 7 to 10^5, then given a base-2 Fermat test.
- Sanity check: n = 121 is recovered.
- **Result: a(n) is composite for every 122 ≤ n ≤ 3415** (a(3415) has about 31,750 digits).
