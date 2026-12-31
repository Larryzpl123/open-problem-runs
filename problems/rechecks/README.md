# Re-checks

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

Independent implementations confirming results that others already claimed on formal-conjectures:

- **A251758** (PR #8297 and others). 35336848261 = 11·13·17·19·23·29·31·37 is the least x ≥ 2 with ⌊x^2/s(x)⌋ = 8.
  - Proof idea: T(n) = s/n^2 = Σ 1/(d_i d_{i+1}) over consecutive divisors, and a(n) = 8 iff 1/9 < T ≤ 1/8.
  - T > 1/p for composite n with smallest prime p, so p ≥ 11. A telescoping tail bound then gives a pruned exhaustive search.
  - `search_general_K.c` agrees with `brute.c` for many K up to 10^6.
- **A092243** (PRs #8403, #8626). The prime-gap tug-of-war score first becomes positive again after n = 250000 at n = 261150 (a(250000) = −139, a(261150) = 1), confirmed by three implementations.

A check of a claimed bound for Frankl's union-closed sets conjecture:

- **[Constant 0.406325](Frankl-0.406325/README.md)** (Puniru01, December 2026). The note claims that in every finite union-closed family other than {∅} some element lies in at least 0.406325 of the sets. The derivations were redone by hand and the tables recomputed with new programs. No error was found. This is not a formal proof, and no mathematician has checked it.
