# open-problem-runs

Computational experiments on open problems, done for fun in December 2026. Most of the problems are listed in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures). This page is an index: the proofs, code notes, credits and caveats are in the README of each folder.

**How this was made.** All code, computations and write-ups in this repository were produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong. Computed results were checked by a second implementation or by an exact verification step, as described on each page. Mathematical errors are possible; issues are welcome.

## Proofs and partial results

| Problem | Result | Previously recorded |
|---|---|---|
| <a id="kourovka-17128"></a>[Kourovka 17.128](problems/Kourovka-17.128/README.md) splitting action of C_p × C_p on a p-group | Yes if T has class < p, if P = TA has class < 3p − 2, or if T'' is central in T (for example T metabelian); for p = 7 also if T has class ≤ 12 or T' has class ≤ 3 (computer-assisted); general case open | listed as open (Kourovka Notebook v52); p = 5 answered yes by A. Ductan, Dec 2026 |
| <a id="ctln-threshold"></a>[CTLN threshold](problems/CTLN-threshold/README.md) growth of q\*(n) for non-clique stable fixed points | q\*(n) ≥ n/(214·log₂ n) for n ≥ 40976 and q\*(n) > 0.248√n − 1.9 for all n, both checked in Lean; q\*(n) ≥ c·n/(ln ln n·(ln ln ln n)²) for some c > 0, and q\*(n) ≤ n/(ln ln n)^β for every β < 1/2, both for large n (hand proofs) | lower: 0.089√n − 1.1 for all n (Atala Ríos 2026); upper: o(n), no rate stated (bigdog69-lab 2026) |
| <a id="cube-local-maxima"></a>[Local maxima on the cube](problems/Cube-local-maxima/README.md) of polynomials of degree d | Order of the largest number found for every degree d ≥ 2 and, for each fixed degree, for maxima that are pairwise far apart (checked in Lean) | degree 2: at most C(n, ⌊n/2⌋), attained (Spink 2013) |
| <a id="bks-conjecture"></a>[Benjamini–Kalai–Schramm conjecture](problems/BKS-conjecture/README.md) degree ≤ 1 Fourier weight of linear threshold functions is at least 2/π ≈ 0.6366 | Superseded: at least 0.6 for every linear threshold function (computer-assisted); 2/π when all weights, or all but at most three, are small enough | full proof with Lean announced by S. Premkrishna, 27 Dec 2026 (not rebuilt here); before it 63/100 (Premkrishna, 26 Dec) and 625/1024 (Eriksson, 24 Dec) |
| <a id="bfkr-mixed-logit"></a>[Mixed-logit vanishing derivatives](problems/BFKR-mixed-logit/README.md) (Bajari–Fox–Kim–Ryan) | Holds for n = 2^r + 1, 2^r + 2 and 2^r + 3 against all smaller m, and for every pair with an index that is ≤ 2099 and not a power of 2 (computer-assisted); 2-adic Newton polygon of every P_n; general case open | n = p, p + 1 (Heidrich 1984; Xie 2026), 2p − 1 (Heidrich), 2^r, consecutive pairs, m, n ≤ 40 (Xie) |
| <a id="kuramoto-bipartite"></a>[Bipartite Kuramoto networks](problems/Kuramoto-bipartite/README.md): which degree fraction of the other side forces synchrony? | Exactly 3/4 (computer-assisted proof; not formalized, no human expert review) | No earlier statement found for bipartite graphs; general graphs: 0.6929… (arXiv:2612.25900, 2612.29420) |
| <a id="triple-point-lines-19"></a>[Line arrangements with only triple points](problems/Triple-point-lines-19/README.md) (Urzúa, Question 1.3) | None with 19 lines in characteristic 0 (computer-assisted), so any example besides the dual Hesse arrangement has at least 25 lines; 25 or more open | number of lines is 1, 3, 9 or 19 mod 24 (Golla 2024) |
| <a id="union-closed-near-half"></a>[Union-closed families with maximum frequency close to 1/2](problems/Union-closed-near-half/README.md) | A union-closed family of density at least 1/25 that is not close to a block family has an element of frequency at least 1/2 + c·(log n)/n; its distance from the nearest block family is at most C·nε/log(n + 1/ε) when the maximum frequency is 1/2 + ε; constants not explicit, the order (log n)/n is best possible. Such a bound at every fixed density is equivalent to Frankl's conjecture, which is not proved here | density above 1/2, with explicit constants (Asaka-Astronage 2026); exact classification when all frequencies are at most 1/2 and the density is at least 1/16 (Premkrishna 2026), which our proof uses above 1/16; the same at density about 0.03998, just below 1/25 (shenhuang343 2026), which it uses below; Frankl's conjecture implies the exact classification at all densities (Aguilera 2026; Long 2026) |
| <a id="union-closed-breadth-3"></a>[Frankl's union-closed sets conjecture, breadth at most 3](problems/Union-closed-breadth-3/README.md) | Partial: holds for at most five minimal members (five: computer-assisted), and for any number of them if three are pairwise disjoint (computer-assisted), if all but two disjoint ones share a point, or if some member with at most five points meets every nonempty member (computer-assisted); breadth at most 3 in general stays open. For breadth at most 2 without a common point, some point lies in at least two thirds of the nonempty members | breadth at most 2 with one half (Joshi–Waphare 2019); every fixed breadth for all sufficiently large families (Martín Salvador 2026) |
| <a id="frankl-subalgebra-lattices"></a>[Frankl's conjecture for lattices of subalgebras](problems/Frankl-subalgebra-lattices/README.md) | Holds for the subrings of a finite ring and the subsemigroups of a finite semigroup, and for finite loops with operators that have a suitable quotient; the general conjecture stays open | subgroups of a finite group (Abdollahi–Woodroofe–Zaimi 2017) |
| <a id="fully-frustrated-cube"></a>[Frustration index of the fully frustrated cube](problems/Fully-frustrated-cube/README.md) does C = 2 − √2 suffice in the bound F_n ≤ (n − √n + C/√n)·2^(n−2)? (Wang 2026) | Partial: yes for all n ≤ 2000 (one exact certificate for each n) and for all sufficiently large n (written proof, no explicit threshold); the values in between are open | some absolute constant C works, and C ≥ 2 − √2 is necessary (Wang 2026) |
| <a id="cycle-ssp"></a>[Spectra of a cycle with the strong spectral property](problems/Cycle-SSP/README.md) (Laikhuram–Lin 2025; SP-31) | Yes for every n ≥ 3: every spectrum of a cycle is realized by a matrix with the property, also with all edge entries negative | which spectra occur (Ferguson 1980); the property was open |
| <a id="sparse-threshold-networks"></a>[Sparse threshold networks](problems/Sparse-threshold-networks/README.md) number of stable states with at most nd connections | Largest number is 2^{n(1 − (1/2 + o(1))·log₂(d)/d)} as d → ∞ (checked in Lean) | fully connected case: C(n, ⌊n/2⌋) (Spink 2013); no earlier source found for this question |
| <a id="dale-hollow-spectra"></a>[Dale's law without self-connections](problems/Dale-hollow-spectra/README.md) which linear dynamics are possible | Every trace-zero spectrum for n ≥ 4; full classification up to change of coordinates when there are at least 2 neurons of each type (n ≥ 5); nearly full for 1 | with self-connections: every spectrum (McDonald et al. 2003) |
| <a id="permitted-sets"></a>[Permitted sets](problems/Permitted-sets/README.md) of threshold-linear networks: which simplicial complexes arise | Not all: the smallest failures have 7 neurons (Fano plane); a binary matroid arises from a symmetric network iff it is regular (computer-assisted); about 2^(n³/2) complexes arise on n neurons; for n ≥ 15 some arise from no network at all | open questions in Curto, Degeratu and Itskov 2013, no failing example known |
| <a id="neural-codes-3-sparse"></a>[3-sparse neural codes](problems/Neural-codes-3-sparse/README.md) monotonicity of closed convexity (Liu, Open Problem 6.2) | No counterexample on n ≤ 6 neurons (computer-assisted); n ≥ 7 open | n ≤ 5 (FlareZ123/sniper; whiteshade15, December 2026) |
| <a id="kourovka-1614"></a>[Kourovka 16.14](problems/Kourovka-16.14/README.md) rank of G/G^2 vs. rank of Z(G) for 2-groups | Yes, short proof; also follows from published work | listed as open (Kourovka Notebook v52) |
| <a id="kourovka-19108"></a>[Kourovka 19.108](problems/Kourovka-19.108/README.md) zeros of characters of p-groups | No for p = 3, by B. Xue's counterexample (not ours; we re-checked its Lean proof). Our notes show where a natural extension of Wilde's metabelian proof fails, and restate his key proposition as an orbit inequality. A related divisibility of our own, o(x)·χ(1) divides \|C_P(x)\|, fails already for metabelian groups, for every odd p | metabelian case proved (Wilde 2019); counterexample of order 3^112 (Xue, December 2026) |
| <a id="disjoint-golomb-rulers-conjecture-5"></a>[Disjoint Golomb rulers](problems/DGR-Conjecture5/README.md) Conjecture 5 | Holds for I = 8; implies an open ruler-length hypothesis | verified for I ≤ 7 |
| <a id="a086766"></a>[A086766](problems/A086766/README.md) repeated-concatenation primes | Structure theorem; no a(10^m) ≠ 0 for 2 ≤ m ≤ 555 | m ≤ 275 (OEIS) |
| <a id="a153330"></a>[A153330](problems/A153330/README.md) Collatz step differences, Conjecture 3 | Follows from the bound cited for Conjecture 2 | Conjecture 2 cited as solved (PR #10156) |

## Searches and computed values

These extend the range in which a conjecture has been checked, or add terms to a sequence. None of them settles its question.

| Problem | Result | Previously recorded |
|---|---|---|
| <a id="a063880"></a>[A063880](problems/A063880/README.md) σ(n) = 2·usigma(n) | Only primitive term with powerful part ≤ 10^30 is 108 | < 10^18 (OEIS) |
| <a id="a113609"></a>[A113609](problems/A113609/README.md) p^a − r^b = 2 | Only 25, 27 for p^a ≤ 10^27 | 10^6 (OEIS) |
| <a id="mathoverflow-432432"></a>[MO 432432](problems/MO432432/README.md) z^3 + 1 powerful | No new z with \|z\| ≤ 10^13 | \|z\| ≤ 2·10^7 (MO comments) |
| <a id="erdős-686"></a>[Erdős 686](problems/Erdos686/README.md) N = 4 and N = 25 | No representation in the searched range | k ≤ 4 excluded (PR #7915) |
| <a id="a195441"></a>[A195441](problems/A195441/README.md) a(n−1) = rad(n+1) | No 10th solution for n ≤ 10^11 | about 10^7 (Kellner) |
| <a id="a070518"></a>[A070518](problems/A070518/README.md) Φ_n(n) squarefree | No square factor found in the searched range | no search past n = 28341 recorded |
| <a id="a391791"></a>[A391791](problems/A391791/README.md) two-basket coin game | a(23) to a(27) computed; conjecture holds | data to n = 22 (OEIS) |
| <a id="a399658"></a>[A399658](problems/A399658/README.md) visit-count walk | No vertex of deficit 4 for k ≤ 2·10^6 | n ≤ 10^5 (OEIS) |
| <a id="a116150"></a>[A116150](problems/A116150/README.md) Σ (3^j + (−2)^j) | Composite for all 432 ≤ n ≤ 60000 | last prime a(431); data to n = 1000 |
| <a id="a109227"></a>[A109227](problems/A109227/README.md) prime indicator string read in base 10 | Composite for all 122 ≤ n ≤ 3415 | a(2), a(121) prime; no range recorded |
| <a id="a067599"></a>[A067599](problems/A067599/README.md) n equal to its own factorization string | No fixed point for 2 ≤ n ≤ 10^9 | n < 3·10^6 (OEIS) |
| <a id="a109905"></a>[A109905](problems/A109905/README.md) no prime k(n−k)+1 | No new n for 10^9 < n ≤ 1.26·10^9 | 10^9 (OEIS) |
| <a id="a108301"></a>[A108301](problems/A108301/README.md) digit sum of Fermat numbers | a(28) to a(32) computed, none prime | data to n = 27 (OEIS) |

## Re-checks

<a id="re-checks"></a>Two results already claimed by others were confirmed with independent code: [A251758 and A092243](problems/rechecks/README.md). A third check, of the claimed constant [0.406325 for Frankl's union-closed sets conjecture](problems/rechecks/Frankl-0.406325/README.md), found no error.

## License

MIT, see [LICENSE](LICENSE).
