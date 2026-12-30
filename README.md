# open-problem-runs

Computational experiments on open problems, most of them listed in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures), done for fun in December 2026. One question, the [CTLN threshold](#ctln-threshold), comes instead from two recent arXiv papers by Liu.

**How this was made.** All code, computations and write-ups in this repository were produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong. Every claimed result was checked by at least two independent implementations or by an exact verification step, as described in each section. Mathematical errors are possible; issues are welcome.

**What this is not.** Nothing here is a major result. One listed problem, [Kourovka 16.14](#kourovka-1614), is answered with a short proof, but the answer already follows from published work. The [CTLN threshold](#ctln-threshold) question of Liu is answered with a proof checked in Lean 4, but Atala Ríos had already answered it two days earlier with a better constant. No human mathematician has read either proof, as far as is known here. For [Kourovka 17.128](#kourovka-17128), some cases are proved (T of class less than p; P = TA of class less than 3p − 2; T metabelian, for odd p; T of class at most 12 for p = 7, with a computation), but the problem as a whole stays open; these proofs have not been checked by a human mathematician either. The rest are extended verification ranges, two independent re-checks of results already claimed by others, two small observations (A153330 Conjecture 3, and a structure theorem for A086766), and an example showing that one proof strategy for Kourovka 19.108 fails as stated.

## Summary

| Problem | Result | Previously recorded |
|---|---|---|
| [A063880](#a063880) σ(n) = 2·usigma(n) | Only primitive term with powerful part ≤ 10^30 is 108 | < 10^18 (OEIS) |
| [A108301](#a108301) digit sum of Fermat numbers | a(28) to a(32) computed, none prime | data to n = 27 (OEIS) |
| [A116150](#a116150) Σ (3^j + (−2)^j) | Composite for all 432 ≤ n ≤ 60000 | last prime a(431); data to n = 1000 |
| [A109227](#a109227) prime indicator string read in base 10 | Composite for all 122 ≤ n ≤ 3415 | a(2), a(121) prime; no range recorded |
| [A153330](#a153330) Collatz step differences, Conjecture 3 | Follows from the bound cited for Conjecture 2 | Conjecture 2 cited as solved (PR #10156) |
| [A195441](#a195441) a(n−1) = rad(n+1) | No 10th solution for n ≤ 10^11 | about 10^7 (Kellner) |
| [A113609](#a113609) p^a − r^b = 2 | Only 25, 27 for p^a ≤ 10^27 | 10^6 (OEIS) |
| [A109905](#a109905) no prime k(n−k)+1 | No new n for 10^9 < n ≤ 1.26·10^9 | 10^9 (OEIS) |
| [A070518](#a070518) Φ_n(n) squarefree | No square factor found in the searched range | no search past n = 28341 recorded |
| [MO 432432](#mathoverflow-432432) z^3 + 1 powerful | No new z with \|z\| ≤ 10^13 | \|z\| ≤ 2·10^7 (MO comments) |
| [Erdős 686](#erdős-686) N = 4 and N = 25 | No representation in the searched range | k ≤ 4 excluded (PR #7915) |
| [A086766](#a086766) repeated-concatenation primes | Structure theorem; no a(10^m) ≠ 0 for 2 ≤ m ≤ 555 | m ≤ 275 (OEIS) |
| [A067599](#a067599) n equal to its own factorization string | No fixed point for 2 ≤ n ≤ 10^9 | n < 3·10^6 (OEIS) |
| [A391791](#a391791) two-basket coin game | a(23) to a(27) computed; conjecture holds | data to n = 22 (OEIS) |
| [A399658](#a399658) visit-count walk | No vertex of deficit 4 for k ≤ 2·10^6 | n ≤ 10^5 (OEIS) |
| [Disjoint Golomb rulers](#disjoint-golomb-rulers-conjecture-5) Conjecture 5 | Holds for I = 8; implies an open ruler-length hypothesis | verified for I ≤ 7 |
| [Kourovka 16.14](#kourovka-1614) rank of G/G^2 vs. rank of Z(G) for 2-groups | Yes, short proof; also follows from published work | listed as open (Kourovka Notebook v52) |
| [Kourovka 17.128](#kourovka-17128) splitting action of C_p × C_p on a p-group | Yes if T has class < p, if P = TA has class < 3p − 2, or if T is metabelian (p odd; p = 2 follows from Hughes's theorem); for p = 7 also if T has class ≤ 12 (computer-assisted); general case open | listed as open (Kourovka Notebook v52); p = 5 answered yes by A. Ductan, Dec 2026 |
| [Kourovka 19.108](#kourovka-19108) zeros of characters of p-groups | Open; a natural extension of Wilde's metabelian proof fails as stated, even for the modules that arise; his key proposition for any H is equivalent to an orbit inequality | metabelian case proved (Wilde 2019) |
| [CTLN threshold](#ctln-threshold) growth of q\*(n) for non-clique stable fixed points | q\*(n) ≥ c√n for large n, an independent proof checked in Lean | 0.089√n − 1.1 for all n (Atala Ríos 2026) |

Two results already claimed elsewhere were independently re-checked: [A251758](#re-checks) and [A092243](#re-checks).

## A063880

**Question.** Numbers n with σ(n) = 2·usigma(n). Conjectures: every term is ≡ 108 (mod 216), and 108 is the only primitive term.

**Reduction.** σ(n)/usigma(n) is multiplicative and equals 1 on squarefree parts. So membership depends only on the powerful part P of n: it is required that ∏ σ(p^e)/(p^e + 1) = 2 over p^e ‖ P. Both conjectures are equivalent to: P = 108 is the only powerful solution.

**Search 1, exhaustive by size (`search_bounded.c`).**
- Depth-first search over powerful P ≤ 10^30. The ratio only increases as factors are added, so a branch is cut once it exceeds 2. A branch is also cut when no admissible extension within the remaining budget can reach 2.
- Primes up to 2·10^8 are enumerated. Any larger prime q can multiply the ratio by less than 1 + 1/(q − 1). The program flags every node whose ratio is close enough to 2 for such a completion to matter.
- At 10^30 the flagged nodes are 108 itself (ratio exactly 2, so any extra factor overshoots) and the pure powers 2^29 to 2^44. For 2^a the remaining budget allows a single large prime q with exponent 2. That would require 3q^2 − Mq + 3 = 0 with M = 2^(a+1) − 1. The discriminant M^2 − 36 is a square only if (M − k)(M + k) = 36, which has no solution with M a large odd number.
- Floating point is used only as a filter. Every candidate is re-checked with exact fractions (`verify_exact.py`), which removed near misses such as 2^3·5^2·157^2·12211^2·34025581^2 (off from 2 by about 10^-15).
- Scale: 3.5·10^10 nodes at 10^30.

**Search 2, last prime unbounded (`search_last_prime.c`).** For every powerful prefix P0 ≤ 10^16, solve exactly for one further prime factor q^2 or q^3 of any size. The condition reduces to a quadratic in q whose discriminant must be a perfect square. Only 108 appears.

```
gcc -O3 -march=native A063880/search_bounded.c -o sb -lm && ./sb 28 | python3 A063880/verify_exact.py
gcc -O3 -march=native A063880/search_last_prime.c -o sl -lm && ./sl 16
```

## A108301

**Question.** Is the digit sum of the Fermat number 2^(2^n) + 1 prime for any n > 11?

Computed directly with GMP (`fermat_digit_sum.py`). Values for n = 20 to 27 match OEIS.

| n | digits | digit sum | factorization |
|---|---|---|---|
| 28 | 80,807,125 | 363,621,635 | 5·13·1811·3089 |
| 29 | 161,614,249 | 727,264,094 | 2·23·83·239·797 |
| 30 | 323,228,497 | 1,454,462,846 | 2·17·47·910177 |
| 31 | 646,456,994 | 2,909,138,567 | 29·9137·10979 |
| 32 | 1,292,913,987 | 5,818,129,073 | 31·6397·29339 |

## A116150

**Question.** a(n) = Σ_{j=1..n} (3^j + (−2)^j) is prime for n = 11, 17, 71, 91, 431. What is the next n?

- Identity: 6·a(n) = 3^(n+2) + (−2)^(n+2) − 13, and a(n) ≡ n (mod 2).
- `search.py` removes terms with a prime factor ≤ 47 and runs a base-2 Fermat test on the rest. A failed Fermat test proves compositeness.
- Sanity check: for n ≤ 600 it finds exactly the five known primes.
- **Result: a(n) is composite for every 432 ≤ n ≤ 60000.**
- Heuristic note: divisibility of a(n) by small primes is strongly correlated across primes. The measured sieve survival rate is about 0.67 times that of a random integer (an independence assumption would wrongly give about 0.094). With this correction about 3.0 primes were expected in the range, so finding none is unlucky (probability about 5%), not anomalous.

## A109227

**Question.** a(n) is the 0/1 string of prime indicators for 1..p_n, read as a decimal number (so a(n) = a(n−1)·10^(p_n − p_{n−1}) + 1). a(2) and a(121) are prime. Are there more?

- Terms with n ≡ 0 (mod 3) are divisible by 3 (the digit sum is n). Others are trial-divided by primes 7 to 10^5, then given a base-2 Fermat test.
- Sanity check: n = 121 is recovered.
- **Result: a(n) is composite for every 122 ≤ n ≤ 3415** (a(3415) has about 31,750 digits).

## A153330

**Sequence.** a(n) = s(n+1) − s(n), where s is the number of Collatz steps to reach 1. Conjecture 2 (Lu): 1, 6, 16 occur once and 3 occurs twice. Conjecture 3 (Lu): apart from 1, 3, 6, every |a(n)| has the form 5x + 8y with x, y ≥ 0.

**Background.** PR #10156 on formal-conjectures cites Nikzad, Frinkle and Bagherzadeh (Hexagon 2611.00033) for Conjecture 2. The key input is a computer-assisted bound: writing d = a(n) and j for the difference in odd-step counts, 3/4 < 6^j/2^d < 4/3 for all n except 1, 2, 4, 5, 8.

**Observation: Conjecture 3 follows from the same bound.**
- Derivation: with E, O the even and odd step counts, 2^E/(3^O n) = ρ(n) = ∏ (1 + 1/(3x)) over the odd iterates x. Dividing the identities for n and n+1 gives 6^j/2^d = (n/(n+1))·ρ(n)/ρ(n+1).
- `check_admissible.py` lists every d for which some integer j puts 6^j/2^d strictly inside (3/4, 4/3). Every admissible d has |d| of the form 5x + 8y.
- The values of |d| ≤ 27 not of that form are 1, 2, 3, 4, 6, 7, 9, 11, 12, 14, 17, 19, 22, 27. Every integer ≥ 28 is of that form, since 27 is the Frobenius number of 5 and 8.
- The only delicate case is d = 3, where j = 1 gives exactly 3/4, on the boundary. It is excluded by the strict inequality in the cited bound, which is the same fact needed for the "3 occurs twice" part of Conjecture 2.
- The exceptional n = 1, 2, 4, 5, 8 give a(n) = 1, 6, 3, 3, 16, matching the exceptions in Conjecture 3.
- **Caveat:** this inherits the computer-assisted part of the cited paper, which was not independently verified here.

**Computation (`collatz_diff_search.c`).** For n < 10^10: no counterexample to Conjecture 2 or 3, and 6^j/2^d stays inside (3/4, 4/3) except at the five listed n.

## A195441

**Question (Kellner).** The n ≥ 1 with a(n−1) = rad(n+1) are exactly 3, 5, 8, 9, 11, 27, 29, 35, 59. Kellner proved the set is finite, but the proof is not effective.

- Uses the Kellner–Sondow formula: a(n−1) is the product of the primes p ≤ (n+1)/(2 + ((n−1) mod 2)) whose base-p digit sum of n is at least p. `verify.py` checks this against the definition for small n.
- `search.c` rules out n by exhibiting such a prime that does not divide n+1. Only 50 values of n survive the fast sieve, and each is then checked exactly.
- **Result: no 10th solution for n ≤ 10^11** (`run_1e11.txt`).

## A113609

**Question.** Is there q ≥ 10^6 with q and q+2 both prime powers and neither prime? This is p^a − r^b = 2 with odd primes p, r and a, b ≥ 2, a case of Pillai's equation.

- `search.c` enumerates every p^a with a ≥ 3 up to 10^27 and checks q ± 2. Two squares cannot differ by 2, so at least one exponent is ≥ 3.
- `brute_check.py` checks all perfect powers up to 10^12 independently.
- **Result: only (25, 27)** (`run_1e27.txt`).

## A109905

**Question.** a(n) is the largest prime of the form k(n−k)+1 with 1 ≤ k ≤ n/2, or 0 if there is none. Is there n with a(n) = 0 besides 1, 6, 30, 54?

- `search.c` uses deterministic 64-bit Miller–Rabin. `verify.py` reproduces {1, 6, 30, 54} for n ≤ 20000 and spot-checks random n near 10^9.
- **Result: no new n for 10^9 < n ≤ 1.26·10^9** (`run_tail.txt`; OEIS records none up to 10^9). The largest k ever needed to reach a prime in this range was 1440.

## A070518

**Question.** a(n) = Φ_n(n). Known: 283411^2 divides a(28341). What is the least n > 28341 with a(n) not squarefree?

- For n > 1, a prime p divides Φ_n(n) only if ord_p(n) = n, which forces p = kn + 1. In that case v_p(Φ_n(n)) = v_p(n^n − 1), and k = 1 is impossible for n > 2. So a square factor needs a prime p = kn + 1 with k ≥ 2, ord_p(n) = n and n^n ≡ 1 (mod p^2). `xcheck.py` confirms this criterion against exact values for n ≤ 300.
- `search.c` tests every pair with k^2·n ≤ 2·10^10. Equivalently, for every 28341 < n ≤ 5·10^9 it excludes square factors p^2 with p ≤ sqrt(2·10^10·n).
- Control: for n ≤ 28341 it finds exactly n = 28341, p = 283411.
- **Result: no square factor found in that range** (`runs.txt`, about 1.1·10^9 primes tested). This cannot settle the question by itself, since a larger prime square could divide a smaller term.

## MathOverflow 432432

**Question.** Is there an integer z other than −1, 0, 2, 23 with |z^3 + 1| powerful?

- Write a = z + 1 and b = a^2 − 3a + 3, so z^3 + 1 = ab with gcd(a, b) dividing 3. `search.c` enumerates every a whose 3-free part is powerful, both signs, |a| ≤ 10^13. It trial-divides b by primes ≡ 1 (mod 3) up to b^(1/5); after that the cofactor must be 1, a square or a cube, so the test is exact.
- `brute.c` independently factors all |z| ≤ 3·10^5 and finds exactly −1, 0, 2, 23.
- **Result: no new z with |z| ≤ 10^13** (`run_1e13.txt`).

## Erdős 686

**Question (variants `four` and `twenty_five`).** Can 4 or 25 be written as ∏(m+i)/∏(n+i), i = 1..k, with k ≥ 2 and m ≥ n + k? PR #7915 excludes k ≤ 4 for both.

- `search.c` solves for m with a floating-point filter and checks candidates exactly modulo two 64-bit primes. It recovers the known witnesses for 9 (k = 3, n = 11, m = 25) and 16 (k = 3, n = 4, m = 13).
- A proven lower bound on n follows from m ≥ n + k.
- **Result: no representation** for k = 5 to 12 with n ≤ 10^9, or for k = 13 to 2000 with n ≤ n_min + 10k^2 + 10^6 (`runs_N4.txt`, `runs_N25.txt`).

## A086766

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

## A067599

**Question.** Write the prime factorization of n as p1 e1 p2 e2 … (primes increasing, exponents always written) and read it as a decimal number. Is any n ≥ 2 equal to its own encoding?

- `brute.c` checks every n up to 10^9 and also prints a few known encodings as a self-test: none is a fixed point.
- Search for large solutions, adapting Davis's method for Conway's variant: write n = m·p with p prime and larger than every prime of m. The condition becomes (m − 10)·p = enc(m)·10^(d+1) + 1, where d is the number of digits of p. So 10^(d+1) must lie in one residue class modulo m − 10 (a discrete logarithm condition), and the size constraint forces m to have large exponents so that enc(m) is short.
- Pipeline: `cand.py` (size filter for m ≤ 10^8) → `dlog.py` (solvable residue classes) → `ptest.py` (probable-prime tests of the resulting p). `dfs2.py` and `ptest2.py` do the same for smooth m ≤ 10^20 built from primes 3 to 59.
- **Result:** no fixed point for n ≤ 10^9, and no prime p in any candidate family searched (198 candidates up to 30,000 digits from m ≤ 10^8, and 21 from smooth m ≤ 10^20). The case where the largest prime has exponent ≥ 2 was not searched beyond the brute-force range.
- Heuristically infinitely many fixed points are expected, but the first one is probably very large.

## A391791

**Question.** In the two-basket coin game, is coin ⌊(n+3)/2⌋ the optimal opening for n > 9?

- Exact dynamic programming (`coin.cpp`): W(S, d) = max_c W(S − c, d + c) + max_c W(S − c, |d − c|), layered by |S|. `./coin test` checks a(1..22) against OEIS.
- New values: a(23) = 884741548, a(24) = 1922512940, a(25) = 4164198462, a(26) = 8991285493, a(27) = 19359647588. In every case the conjectured opening is the unique best one (`p23.txt` to `p25.txt`, `n26_n27.txt`).
- n = 28 needs about 33 GB of RAM and was not run.

## A399658

**Question.** For a walk whose jump sizes are visit counts, is a(n) ≥ n^2 − 5n?

- `walk.cpp` computes a layered deficit structure that matches direct simulation for n ≤ 3000 (`./walk test`). The OEIS author's suggested route is a maximum deficit ≤ 3 at every vertex.
- **Result: no vertex of deficit 4 for k ≤ 2·10^6**, plus powers of two to 2^26 and 4904 hand-picked dangerous k ≤ 8·10^6.
- Note: the conjecture as formalized only needs the *average* deficit to be ≤ 3, which is much weaker. The largest average observed for k ≤ 20000 is about 2.19 (at k = 2^14).

## Disjoint Golomb rulers, Conjecture 5

**Question (Xu–Xiu–Fan–Liang).** For I ≥ 4, can [1, I(I+2)] be partitioned into I Golomb rulers with I+2 marks each?

**Observation.**
- Every ruler in such a partition has length ≤ I(I+2) − 1. With m = I + 2, Conjecture 5 therefore implies G(m) ≤ m^2 − 2m − 1 for all m ≥ 6, where G(m) is the optimal Golomb ruler length.
- Even G(m) < m^2 for all m is open; it is "Hypothesis B" of [Rokicki and Dogon](https://cube20.org/golomb/indexp2.html).
- Rokicki and Dogon report no known ruler of length < m^2 for m = 492,116 to 492,118. So whether Conjecture 5 holds at I ≈ 492,114 to 492,116 depends on their open hypotheses.

**Small cases.**
- `mirror_sat.py` imposes the mirror symmetry x ↦ N + 1 − x pairing the rulers. With it, SAT finds I = 6 in seconds.
- Odd I cannot have a mirror-symmetric partition, because a Golomb ruler symmetric about its center has at most 2 marks.
- **I = 8: a partition exists.** `python3 mirror_sat.py 8 0 kissat404` found one after about 25 hours (90,914 s). `verify_I8.py` checks it directly: the rulers partition [1, 80], each has 10 marks and distinct differences, and x ↦ 81 − x swaps the rulers in pairs.
  - {1,8,11,33,37,38,49,51,57,72}, {9,24,30,32,43,44,48,70,73,80}
  - {3,16,20,26,31,34,58,60,67,79}, {2,14,21,23,47,50,55,61,65,78}
  - {4,10,12,36,41,52,53,56,66,75}, {6,15,25,28,29,40,45,69,71,77}
  - {13,19,22,27,42,46,63,64,74,76}, {5,7,17,18,35,39,54,59,62,68}

## Kourovka 16.14

**Question (Berkovich).** Let G be a finite 2-group in which every involution is central. Is the rank of G/G^2 at most twice the rank of Z(G)?

**Answer: yes.** Write d for the rank of G/G^2, z for the rank of Z(G), and t for the number of x in G with x^2 = 1.

**Lemma.** For every finite 2-group G, 2^⌈d/2⌉ divides t.
- By Frobenius–Schur, t is the sum of ν(χ)χ(1) over the irreducible complex characters χ, with ν(χ) in {1, 0, −1}.
- G/G^2 is elementary abelian of rank d, so there are exactly 2^d homomorphisms λ from G to {±1}. They act on these characters by χ ↦ λχ. The action preserves χ(1), and it preserves ν(χ) because λ(g^2) = 1.
- Let χ(1) = 2^m. The stabilizer of χ is a subgroup, so it has order 2^j for some j ≤ d. If λχ = χ, then ⟨χ·conj(χ), λ⟩ = ⟨χ, λχ⟩ = 1, so λ is a constituent of χ·conj(χ) with multiplicity 1. Comparing degrees gives 2^j ≤ χ(1)^2, so m ≥ j/2.
- The characters split into orbits, and t is the sum of the orbit contributions. The orbit of χ has 2^(d−j) members and contributes ν(χ)·2^(d−j+m). The exponent is an integer and is at least d − j/2 ≥ d/2, so it is at least ⌈d/2⌉. Hence 2^⌈d/2⌉ divides every contribution, and so divides t.

**Theorem.** If every involution of G is central, then d ≤ 2z.
- The solutions of x^2 = 1 then form the subgroup Ω_1(Z(G)). A finite abelian 2-group of rank z has exactly 2^z such elements, so t = 2^z, and the lemma gives ⌈d/2⌉ ≤ z.
- The factor 2 cannot be lowered: for G = Q8^k, z = k and d = 2k.

**Relation to the literature.** The result is not new in substance.
- The proof of Theorem 1.3 in B. Sambale, *Exponent and p-rank of finite p-groups and applications*, Arch. Math. 103 (2014), 11–20, gives |C : Φ(C)| ≤ 2^(2r), where E is a maximal elementary abelian normal subgroup of rank r and C is its centralizer. It counts involutions and uses a theorem of MacWilliams (Theorem 37.1 in Berkovich, *Groups of Prime Power Order*, Vol. 1). See also [arXiv:2305.02037](https://arxiv.org/abs/2305.02037).
- When every involution is central, E = Ω_1(G) and C = G, which is the statement asked.
- The text of Theorem 37.1 was not consulted, so the proof above may coincide with the one there.
- The proof has not yet been checked by a human mathematician.

**Computer check.** All 58,760 groups of order 2 to 256 in GAP's SmallGroups library; 5,226 satisfy the hypothesis.
- `structural.g` uses GAP's own algorithms. `export.g` and `table_check.c` take only a presentation from GAP, build the full multiplication table, verify the group axioms and evaluate everything element by element. The two agree on every group (`summary.txt`).
- There is no counterexample to the theorem, and `table_check.c` also confirms the lemma for every group. Equality d = 2z holds for 38 groups.

```
cd Kourovka-16.14
for x in 2:1 4:2 8:5 16:14 32:51 64:267 128:2328 256:56092; do
  args="ORD:=${x%:*}; A:=1; B:=${x#*:};"
  gap -q -A --nointeract -c "$args OUT:=\"/tmp/s_${x%:*}.txt\";" structural.g
  gap -q -A --nointeract -c "$args OUT:=\"/tmp/p_${x%:*}.txt\";" export.g
done
cat /tmp/s_*.txt > /tmp/all_s.txt
gcc -O3 table_check.c && cat /tmp/p_*.txt | ./a.out > /tmp/all_t.txt
python3 summary.py /tmp/all_s.txt /tmp/all_t.txt
```

## Kourovka 17.128

**Question (Jabara).** Let T be a finite p-group and A an elementary abelian group of automorphisms of T of order p^2, such that every element of P = TA outside T has order p. Must T have exponent p?

**Status: open in general; some special cases are settled here.**
- **Theorem 1.** If T has nilpotency class less than p, then T has exponent p.
- **Theorem 2.** For odd p, if T is metabelian, then T has exponent p. (For p = 2 the answer is yes for every T, by Hughes's theorem.)
- **Theorem 3.** If P = TA has nilpotency class less than 3p − 2, then T has exponent p (every prime p; for p = 5 first proved by A. Ductan).
- **Theorem 4 (computer-assisted).** For p = 7, if T has nilpotency class at most 12, then T has exponent 7.
- Proofs are in [`proof.md`](Kourovka-17.128/proof.md). They have not been checked by a human mathematician.
- So a counterexample needs T of class at least p (at least 13 for p = 7), T of derived length at least 3, and P of class at least 3p − 2.

**Idea.**
- It is enough to look at P generated by A and one element c of T.
- Theorem 1: the Lazard correspondence turns T into a Lie ring. Replacing x by nx for n = 1, …, p − 1 separates the homogeneous parts of the relation x·x^b⋯x^(b^(p−1)) = 1, so the sum of x over each subgroup of order p in A is 0. Adding these up over the p + 1 subgroups gives px = 0.
- Theorem 2: linear algebra in the graded Lie algebra of T shows that the T generated by the conjugates of c has class at most p − 1. Then Theorem 1 applies.
- Theorem 3: in a counterexample of smallest class n, c^p lies in the last term of the lower central series of P. The automorphisms a → a^r, b → b^s, c → c^u and b → b·a^t fix or scale c^p, and this leaves only commutators with at least p entries c, p − 1 entries a and p − 1 entries b.
- Theorem 4: for p = 7 a computation in a graded Lie algebra leaves one possible place for c^7, with 7 entries c, 6 entries a and 6 entries b. There c^7 equals an explicit Lie polynomial V, and the program finds V = 0.

**Relation to known results.**
- If T had exponent greater than p, P would be a counterexample to the Hughes conjecture, so known cases of that conjecture apply. It holds for p = 2 (Hughes) and p = 3 (Straus and Szekeres 1958), for metabelian P (Hogan and Kappe 1969) and for P of class less than 2p − 1 (Macdonald 1971); see the survey in [Havas and Vaughan-Lee](https://staff.itee.uq.edu.au/havas/hughes/hpp.pdf).
- Theorems 1 and 2 restrict T instead of P. In the group of order 5^97 below, T is metabelian and P has class 9 = 2p − 1, so P is outside Macdonald's bound. Theorem 3 replaces Macdonald's 2p − 1 by 3p − 2 for the groups P of this problem. It uses that A is elementary abelian, so [a,b] = 1. Without this the bound 2p − 1 is sharp for p = 5, 7 and 11 (same survey): there the counterexamples of class 2p − 1 come from commutators with one entry c, which vanish when [a,b] = 1.
- **Theorem 3** for p = 5 is due to Amos Ductan: `codex-check/ANSWER.md` in [his repository](https://github.com/amosductan/kourovka-17-128-p5) (29 December 2026) proves that a counterexample has class at least 13 = 3p − 2. The version here extends his argument to every prime p.
- A search of the web, OpenAlex (including the papers that cite Macdonald 1971, Khukhro 1987 and 2012, and Havas and Vaughan-Lee 2009) and the Kourovka Notebook found no earlier statement of Theorems 1, 2 and 4, or of Theorem 3 for p > 5. MathSciNet, zbMATH and Khukhro's book on nilpotent groups and their automorphisms were not checked.

**The case p = 5 (not first here).**
- Amos Ductan published a computer-assisted "yes" for p = 5 shortly before this computation was run: [repository](https://github.com/amosductan/kourovka-17-128-p5), [Zenodo](https://doi.org/10.5281/zenodo.25768462).
- `pquotient.py` was written without knowledge of that work and gives the same answer from different relators: the largest 5-quotient of the sampled presentation has order 5^209 and class 12, and c^5 = 1 in it. The orders for classes 2 to 12 agree with his.
- For p = 3, where the answer was known, the same program gives order 3^5 and c^3 = 1.

**Checks (`results.txt`).**
- `step_check.py` solves the linear system in the proof of Theorem 2 exactly. The only solution is 0 for all bidegrees tested: total degree up to 9 for p = 3, up to 10 for p = 5 and up to 8 for p = 7.
- `lie.cpp` computes the graded Lie algebra and predicts the group order for each class. `pquotient.py` computes the same orders from group presentations with the ANU p-Quotient program. They agree for p = 5 (5^209), for p = 5 with T metabelian (5^97), and for p = 7 with T metabelian up to class 8 (7^341).
- `p7.py` with `engine.py` does the computation for Theorem 4. The relations are sampled at random, which can only make the computed space too large, so a zero result is safe. Two seeds agree. The dimensions predict the orders 7^5, 7^10, 7^20, 7^44, 7^94, 7^187, 7^407 for classes 2 to 8, the same as the ANU p-Quotient program gives for the group itself.

```
cd Kourovka-17.128
g++ -O2 -o lie lie.cpp
./lie 5 7 9 9                                  # 5^209
MET=1 ./lie 5 6 9 9                            # T metabelian: 5^97
PM=20 MET=1 ./lie 7 7 7 7                      # T metabelian, p = 7, complete up to class 8
python3 step_check.py
python3 p7.py store 2024                       # Theorem 4; needs numpy and numba, about 11 minutes, 0.8 GB in ./store
# the next lines need the program pq from https://github.com/gap-packages/anupq in this folder
python3 pquotient.py full 5 13 1500 9 1
python3 pquotient.py metabelian 5 11 1500 1
python3 pquotient.py metabelian 7 8 900 1
python3 pquotient.py full 7 8 600 1 1
```

## Kourovka 19.108

**Question (Wilde).** Let P be a finite p-group with p odd, let χ be an irreducible complex character of P, and let x ∈ P with χ(x) ≠ 0. Does the order of x divide |P|/χ(1)^2?

**Status: open; no result here.** T. Wilde, *Zeros of irreducible characters of metabelian p-groups*, Rend. Sem. Mat. Univ. Padova 141 (2019), 9–18, proves the metabelian case. This section records a natural way to extend that proof and an example showing that it does not work as stated.

**The route.**
- Wilde's proof rests on his Proposition 2.1: A and H are abelian p-groups with p odd, H acts on A, λ ∈ Irr(A) and ψ = Σ_{h∈H} λ^h. If ψ(x) ≠ 0, the order of x divides |A|/|H : C_H(λ)|.
- That H is abelian is used only in his Lemmas 2.4 and 2.7. Write A additively with H acting on the right, and suppose x generates A as a Z[H]-module, with exp A = exp [A,H] = p^e and 1 ≤ r ≤ e − 2. For a Z[H]-submodule B containing Ω_r(A) (the elements of order dividing p^r), let
  - K(B) = {α in the augmentation ideal of Z[H] : xα ∈ B},
  - D(B) = {b ∈ B : bβα = 0 for all β ∈ Z[H] and α ∈ K(B)}.
- With D(B) in place of Wilde's B♮, Lemmas 2.4 to 2.6 and Section 3 of the paper go through for any finite p-group H. So Proposition 2.1 would hold for non-abelian H if the following were true.
  - **Lemma 2.7′.** Some Z[H]-submodule B ⊇ Ω_r(A) has exp D(B) ≥ p^2.
- For abelian H this holds with Wilde's choice B/Ω_r(A) = C_{A/Ω_r(A)}(H), by his Lemma 2.7.
- This reduction has not been checked by a human mathematician.

**Lemma 2.7′ fails in general.**
- Take H = SmallGroup(27,3), p = 3, e = 3, r = 1, A = (Z/27)[H]/I and x = 1 + I, where I is the right ideal generated by the elements listed in `example1.json` or `example2.json`. Then |A| = 3^19 and 3^28.
- In both, x has order 27, [A,H] has exponent 27, and Wilde's B gives exp D(B) = 3. `check_howell.py` (Howell forms over Z/27) and `check_hnf.py` (integer Hermite normal forms) compute this independently.
- `check_howell.py` also finds exp D(B) = 3 for seven other natural choices of B, listed in the script (one implementation). Not every B was tried.

**It also fails for the modules that matter, so module structure alone is not enough.**
- In a minimal counterexample to Proposition 2.1 one may assume that the intersection of the kernels of the λ^h is trivial, as in Wilde's proof. Then a ↦ (λ(ah))_{h∈H}, with values read in Z/p^e, embeds A into (Z/p^e)^H, so A = v·Z[H] for a function v : H → Z/p^e. Its fixed points C_A(H) are constant functions, so C_A(H) is cyclic. In both examples above C_A(H) is not cyclic.
- `example3.json` is of this form: H = SmallGroup(27,3) and A = v·(Z/27)[H] with x = v. Here C_A(H) is cyclic of order 3, x has order 27, [A,H] has exponent 27, and Wilde's B again gives exp D(B) = 3. Both scripts compute this independently.
- This does not contradict Proposition 2.1 for non-abelian H, or 19.108. Here |A| = 3^42, while a minimal counterexample has |A| < p^e·|H : C_H(λ)|. A proof along this route would have to use that bound, or other information about the characters.

```
cd Kourovka-19.108
gap -q --nointeract tables.g          # rewrites tables.txt (SmallGroup(27,3), element order of GAP's Elements)
for i in 1 2 3; do python3 check_howell.py tables.txt example$i.json; done
for i in 1 2 3; do python3 check_hnf.py tables.txt example$i.json; done   # slower
```

**An equivalent form of Proposition 2.1 for any p-group H.**
- Keep the notation above, but let A be any finite abelian p-group with exp A = p^e, and H any finite p-group acting on A. Put X = [A,H] and let O be the H-orbit of λ ∈ Irr(A), so |O| = |H : C_H(λ)|. Write the character group Irr(A) additively, with λ^h(a) = λ(ah^{−1}).
- Consider
  - **(W)** Proposition 2.1 with H any p-group: if ψ(x) ≠ 0, the order of x divides |A|/|O|.
  - **(P)** If C_H(λ|_X) = C_H(λ), then p^e·|O| ≤ |A|.
- (P) involves no element x and no character value. **(P) and (W) are equivalent.** So (P) is a restatement, not a stronger claim, and proving it is exactly as hard as (W).
- **(P) implies (W).**
  - Let ψ(x) ≠ 0, A′ = x·Z[H] and X′ = [A′,H]; restrict λ to A′.
  - Let K = C_H(λ|_{X′}). For k ∈ K, c(k) = λ^k − λ vanishes on X′, so c(k) is H-invariant. Hence c is a homomorphism from K to the H-invariant characters of A′, with kernel C_H(λ|_{A′}). Since A′/X′ is generated by x, c(k) = 0 exactly when c(k)(x) = 1.
  - λ^{kg} = λ^g + c(k), so ψ(x) = Σ_{g ∈ K\H} λ^g(x) · Σ_{k∈K} c(k)(x). The inner sum is a sum of a linear character of K, and it is zero unless K = C_H(λ|_{A′}).
  - So (P) applies to A′, whose exponent is the order of x, and gives o(x)·|H : C_H(λ|_{A′})| ≤ |A′|. Restriction maps O onto the orbit of λ|_{A′} with fibres of size at most |A/A′|, which gives o(x) ≤ |A|/|O|. All terms are powers of p.
- **(W) implies (P).**
  - Assume C_H(λ|_X) = C_H(λ). It is enough to find a ∈ A of order p^e with ψ(a) ≠ 0, since (W) applied to a then gives p^e·|O| ≤ |A|.
  - Suppose instead that ψ vanishes on every element of order p^e, so ψ is supported on Ω_{e−1}(A). Fourier inversion, Σ_a ψ(a)·μ(a)^{−1} = |A|·|C_H(λ)|·[μ ∈ O], then shows that O is invariant under translation by the characters trivial on Ω_{e−1}(A). These form U = p^{e−1}·Irr(A).
  - U is a nonzero H-invariant p-group, so it contains some μ ≠ 0 fixed by H. Then λ + μ = λ^h for some h ∈ H, with λ^h ≠ λ. Since μ is H-invariant it vanishes on X, so h ∈ C_H(λ|_X) but h ∉ C_H(λ), a contradiction.
- Neither direction uses that p is odd. This equivalence has not been checked by a human mathematician.

## CTLN threshold

**Question (Liu).** A combinatorial threshold-linear network (CTLN) is a recurrent network whose connection strengths take two values, set by a directed graph and parameters ε, δ. Put q = δ(1−ε)/ε. Let q\*(n) be the supremum of the q > 1 for which some nondegenerate network on n neurons that is not a clique has a linearly stable fixed point with every neuron active. Is q\*(n) = Ω(√n) ([arXiv:2612.00072](https://arxiv.org/abs/2612.00072), Section 5)? Is q\*(n) = Ω(n^α) for some α > 0 ([arXiv:2612.31900](https://arxiv.org/abs/2612.31900), Section 7, Problem 1)?

**Answer: yes to both, first shown by Atala Ríos** ([Zenodo 25727150](https://zenodo.org/records/25727150), 28 December 2026): q\*(n) > 0.089√n − 1.1 for all n. This folder has another proof that q\*(n) ≥ c√n for all large n. It was found independently, before that preprint was known here, and it is checked in Lean. Its constant is far worse.

| | bound | source |
|---|---|---|
| lower | tends to infinity | Liu, arXiv:2612.00072 |
| lower | order log n | He, [Zenodo 24798616](https://zenodo.org/records/24798616); also proved in Lean, [trureturing PR 41375](https://github.com/the-omega-institute/trureturing/pull/41375) |
| lower | order (log n)^2 | Liu, arXiv:2612.31900 |
| lower | 0.089√n − 1.1, all n | Atala Ríos, [Zenodo 25727150](https://zenodo.org/records/25727150) |
| lower | c√n, large n | here (Lean) |
| upper | n − 2 | Geneson, [arXiv:2607.21396](https://arxiv.org/abs/2607.21396) |
| upper | o(n) | bigdog69-lab, [Left to Solve PR 387934](https://github.com/lefttosolve2/open-math-agents/pull/387934) (Lean) |

**Idea.**
- Attach a large clique of identical neurons to a hub. Stability then reduces to one polynomial F having no root with real part ≤ −1/(q+1). The coefficients of F count walks in an acyclic core.
- Start from a rescaled Chebyshev polynomial, whose roots lie on a segment of the imaginary axis, and correct its coefficients to integers one at a time (Fekete–Robinson patching). The roots stay in a thin strip.
- Build a core with exactly those walk counts by writing each count in binary. Every level exists twice, once connected to the hub and once not. Choosing between the two copies sets a digit and changes nothing else in F.
- With about m levels, the core and the clique both have O(m^2) neurons, and q grows like m.

**What was checked.**
- `lean/` proves the theorem in Lean 4 with Mathlib. The statement in `Target.lean` is the one registered for this question by [Lean4Human](https://github.com/lean4human/L4H-20261211-221420-8AA8-LiuSquareRootLowerBoundForStabilityThreshold). The only axioms used are `propext`, `Classical.choice` and `Quot.sound`, and Lean's `leanchecker` and the independent checker NanoDa both accept the proof.
- `sqrt_lower_bound.pdf` is a written proof. The Lean proof follows the same plan with a simpler core and other constants (c = 10^−12, n ≥ 2·10^17·(10^16 + 1)^2), so it confirms the theorem and not each line of the PDF.
- `ctln_sqrt.py` builds small networks of this kind and checks them in exact arithmetic, for example q = 13.75 at n = 242,731 and q = 18.70 at n = 1,253,303.
- For small n, Liu's examples are better (q = 6 at n = 5,886).

**Caveats.**
- The proof has not yet been checked by a human mathematician.
- The result is not new. An earlier version of this README said that no earlier polynomial lower bound had been found; the search had missed the preprint of Atala Ríos.
- Whether √n is the true order is open. The constants here are very poor: at n = 242,731 the bound of Atala Ríos already gives q > 42.

```
cd CTLN-threshold
python3 ctln_sqrt.py                              # table of examples
cd lean && lake exe cache get && lake build       # checks the proof and prints its axioms
```

## Re-checks

Independent implementations confirming results that others already claimed on formal-conjectures:

- **A251758** (PR #8297 and others). 35336848261 = 11·13·17·19·23·29·31·37 is the least x ≥ 2 with ⌊x^2/s(x)⌋ = 8.
  - Proof idea: T(n) = s/n^2 = Σ 1/(d_i d_{i+1}) over consecutive divisors, and a(n) = 8 iff 1/9 < T ≤ 1/8.
  - T > 1/p for composite n with smallest prime p, so p ≥ 11. A telescoping tail bound then gives a pruned exhaustive search.
  - `search_general_K.c` agrees with `brute.c` for many K up to 10^6.
- **A092243** (PRs #8403, #8626). The prime-gap tug-of-war score first becomes positive again after n = 250000 at n = 261150 (a(250000) = −139, a(261150) = 1), confirmed by three implementations.

## License

MIT, see [LICENSE](LICENSE).
