# Closed convexity of 3-sparse neural codes (Liu, Open Problem 6.2)

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Status: n ≤ 6 settled (no counterexample), n ≥ 7 open.** Computer-assisted, not refereed. No human mathematician has checked [proof.md](proof.md).

## The question

A neural code C is closed convex if it records the intersection pattern of closed convex sets in some R^d. Adding a non-maximal codeword to a closed convex code can destroy closed convexity (Gambacini, Jeffs, Macdonald and Shiu 2022; on 5 neurons with codewords of size at most 4, Liu 2026). Open Problem 6.2 of [W. Liu, arXiv:2612.03391](https://arxiv.org/abs/2612.03391) asks whether this can happen when every codeword of C has size at most 3.

## Result

**Theorem.** If C is a closed convex code on at most 6 neurons with all codewords of size at most 3, then every code C' with C ⊆ C' ⊆ Δ(C) is closed convex.

The case n ≤ 5 was already recorded in the public research log [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/main/problems/closed-convex-neural-c4) (4 December 2026), which also has sufficient conditions for general n and lists the general question as open. It also follows from [whiteshade15/closed-convex-codes-five-neurons](https://github.com/whiteshade15/closed-convex-codes-five-neurons) (29 December 2026), which states that the question is open for six or more neurons. We found no earlier answer for n = 6 in arXiv, Zenodo, preprints.org (title search), GitHub, or general web search (checked 31 December 2026). The proof here covers n ≤ 6 independently.

So a counterexample to monotonicity with codewords of size at most 3 needs at least 7 neurons. The proof also decides which of these codes are closed convex: a locally good one fails exactly when one of five explicit obstructions applies.

## Proof idea

1. A vertex v missing from C forces order relations between triangles along segments in V_v. These give five obstructions. Each one survives when words are removed from C.
2. A realization in which every triangle has a full-dimensional region extends to every larger code with the same complex. Codes also split along vertices that belong to C.
3. For 6 neurons this leaves a finite list of states. Each is either obstructed or has an explicit rational realization in dimension 2, 3 or 4.

Details are in [proof.md](proof.md).

## Files

| File | Content |
|---|---|
| [proof.md](proof.md) | full proof |
| [check.py](check.py) | checks the finite part; standard library only, exact arithmetic |
| [states.txt](states.txt) | certificate for each of the 3437 states |
| [realizations.txt](realizations.txt) | 245 realizations by rational polytopes |

Run `python3 check.py` (Python 3.9 or later). It uses all cores and takes about half a minute on 4 cores. The last line should start with `ALL CHECKS PASSED`.

## What is not claimed

- Nothing is proved for n ≥ 7.
- The search programs that found the certificates are not included; the proof uses only the certificates and `check.py`.
- Gambacini et al. and Liu already settle codeword sizes 5 and 4. Only the size 3 case is treated here.
