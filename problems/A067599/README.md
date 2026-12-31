# A067599

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** Write the prime factorization of n as p1 e1 p2 e2 … (primes increasing, exponents always written) and read it as a decimal number. Is any n ≥ 2 equal to its own encoding?

- `brute.c` checks every n up to 10^9 and also prints a few known encodings as a self-test: none is a fixed point.
- Search for large solutions, adapting Davis's method for Conway's variant: write n = m·p with p prime and larger than every prime of m. The condition becomes (m − 10)·p = enc(m)·10^(d+1) + 1, where d is the number of digits of p. So 10^(d+1) must lie in one residue class modulo m − 10 (a discrete logarithm condition), and the size constraint forces m to have large exponents so that enc(m) is short.
- Pipeline: `cand.py` (size filter for m ≤ 10^8) → `dlog.py` (solvable residue classes) → `ptest.py` (probable-prime tests of the resulting p). `dfs2.py` and `ptest2.py` do the same for smooth m ≤ 10^20 built from primes 3 to 59.
- **Result:** no fixed point for n ≤ 10^9, and no prime p in any candidate family searched (198 candidates up to 30,000 digits from m ≤ 10^8, and 21 from smooth m ≤ 10^20). The case where the largest prime has exponent ≥ 2 was not searched beyond the brute-force range.
- Heuristically infinitely many fixed points are expected, but the first one is probably very large.
