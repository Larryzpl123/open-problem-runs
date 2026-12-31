# Dale's law without self-connections

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** A linear network x' = Hx obeys Dale's law if every neuron is purely excitatory (its column of H is positive) or purely inhibitory (negative). Suppose also that no neuron acts on itself, so H has zero diagonal, and that all other connections are present. Which real matrices A can be turned into such an H by a change of coordinates? Trace zero is necessary. This is our own question, not a listed open problem.

**Known before.** If self-connections are allowed, every spectrum is possible (McDonald, Olesky, Tsatsomeros and van den Driessche, *On the spectra of striped sign patterns*, Linear and Multilinear Algebra, 2003). Pereira (*Nilpotent matrices and spectrally arbitrary sign patterns*, Electron. J. Linear Algebra 16, 2007) allows some zeros on the diagonal, at most n − 2. Reducing the problem to one nilpotent matrix is the standard method of that field. No treatment of the fully zero diagonal with both kinds of columns was found.

**Results.** Let k of the n neurons be excitatory, with 1 ≤ k ≤ n − 1. Let g be the largest geometric multiplicity of an eigenvalue of A, and d the degree of its minimal polynomial. Exchanging the two types replaces H by −H, so k = n − 1 and n − 2 follow from k = 1 and 2.

| case | A (trace zero) is realizable |
|---|---|
| n ≥ 4, any k | always when g = 1. So every self-conjugate spectrum with sum 0 occurs |
| n = 3 | exactly when g = 1 and det A < 0 (two excitatory) or det A > 0 (two inhibitory) |
| 3 ≤ k ≤ n − 3 | exactly when g ≤ n − 3 |
| k = 2, n ≥ 5 | g ≥ n − 1: never. g = n − 2: exactly when that eigenvalue is positive. g ≤ n − 3 and d ≥ 3: always. g ≤ n − 3 and d = 2: exactly when A has two real eigenvalues and the positive one has the larger multiplicity |
| k = 1, n ≥ 4 | d = 2: never. d = 3: only if the roots of the minimal polynomial have negative sum, and always then if g = n − 2. d ≥ 4 and g ≤ n − 3: always |

(The case n = 4, k = 2 is in `proof.md`.)

**Open.** One case: k = 1, d = 3 and g ≤ n − 3. We conjecture that negative root sum is enough. All 13 spectra searched with n = 5 were found.

**Idea.**
- A small multiple of A can be moved by a change of coordinates close to a nilpotent matrix. If one suitable nilpotent H exists, everything near it is realizable, so A is.
- For 3 ≤ k ≤ n − 3 that H is a ring network. Place the excitatory neurons evenly on a circle and the inhibitory neurons evenly on the same circle, and let neuron j act on neuron i with strength ±(1 − cos(θᵢ − θⱼ)), divided by the number of neurons of its type. Then H² = 0 and H has rank 3.
- With two excitatory neurons and only two eigenvalues, H is fixed by a projection with constant diagonal. It is built from a nearly flat arrangement of points in the plane, with all extra neurons placed at infinity.
- The obstructions come from convex geometry: H − cI of rank r describes n vectors in r dimensions, and Dale's law forces most of them to be corners of one cone. A planar cone has only two corners.

**Limits.** A change of coordinates mixes neurons, so this says which modes and time courses a network can have, not that individual neurons behave as in A. The size of the weights is not controlled.

**What was checked.** `verify.py` checks in exact arithmetic the four nilpotent base cases, two small rational certificates (`certificates.json`), and the two-eigenvalue construction for ten pairs of multiplicities. It checks the other explicit families and eight examples with repeated eigenvalues in floating point. `search.py` is the numerical search that led to these statements; its output, and that of `verify.py`, is in `results.txt`. The proofs in `proof.md` have not been checked by a human mathematician.

```
cd problems/Dale-hollow-spectra
pip install numpy scipy sympy
python3 verify.py
python3 search.py 6
```
