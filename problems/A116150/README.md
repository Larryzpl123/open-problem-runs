# A116150

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** a(n) = Σ_{j=1..n} (3^j + (−2)^j) is prime for n = 11, 17, 71, 91, 431. What is the next n?

- Identity: 6·a(n) = 3^(n+2) + (−2)^(n+2) − 13, and a(n) ≡ n (mod 2).
- `search.py` removes terms with a prime factor ≤ 47 and runs a base-2 Fermat test on the rest. A failed Fermat test proves compositeness.
- Sanity check: for n ≤ 600 it finds exactly the five known primes.
- **Result: a(n) is composite for every 432 ≤ n ≤ 60000.**
- Heuristic note: divisibility of a(n) by small primes is strongly correlated across primes. The measured sieve survival rate is about 0.67 times that of a random integer (an independence assumption would wrongly give about 0.094). With this correction about 3.0 primes were expected in the range, so finding none is unlucky (probability about 5%), not anomalous.
