# A108301

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** Is the digit sum of the Fermat number 2^(2^n) + 1 prime for any n > 11?

Computed directly with GMP (`fermat_digit_sum.py`). Values for n = 20 to 27 match OEIS.

| n | digits | digit sum | factorization |
|---|---|---|---|
| 28 | 80,807,125 | 363,621,635 | 5·13·1811·3089 |
| 29 | 161,614,249 | 727,264,094 | 2·23·83·239·797 |
| 30 | 323,228,497 | 1,454,462,846 | 2·17·47·910177 |
| 31 | 646,456,994 | 2,909,138,567 | 29·9137·10979 |
| 32 | 1,292,913,987 | 5,818,129,073 | 31·6397·29339 |
