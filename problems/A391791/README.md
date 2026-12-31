# A391791

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** In the two-basket coin game, is coin ⌊(n+3)/2⌋ the optimal opening for n > 9?

- Exact dynamic programming (`coin.cpp`): W(S, d) = max_c W(S − c, d + c) + max_c W(S − c, |d − c|), layered by |S|. `./coin test` checks a(1..22) against OEIS.
- New values: a(23) = 884741548, a(24) = 1922512940, a(25) = 4164198462, a(26) = 8991285493, a(27) = 19359647588. In every case the conjectured opening is the unique best one (`p23.txt` to `p25.txt`, `n26_n27.txt`).
- n = 28 needs about 33 GB of RAM and was not run.
