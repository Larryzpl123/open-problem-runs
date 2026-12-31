# Union-closed sets: an independent check of the claimed constant 0.40633

[← All problems](../../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**What this is.** A check of someone else's result, not a new result. The union-closed sets conjecture says that in every finite union-closed family other than {∅}, some element lies in at least half of the sets. The note and data at [Puniru01/frankl-406325](https://github.com/Puniru01/frankl-406325) (30 December 2026) claim that some element always lies in at least 12531063/30839980 ≈ 0.406325 of them.

**Outcome.** No error was found. No mathematician has checked this verification, and it is not a formal proof.

**How it was done.**
- Every derivation in sections 2 to 12 of the note was redone by hand. These derivations are not written up here.
- Every data table was recomputed with the programs in this folder. They read the author's data files as numbers. None of the author's programs was run.
- Inequalities over continuous ranges (sections 7 to 10 and 12) were proved for all points with interval arithmetic, except where the table says otherwise.
- The finite tables of sections 5, 6 and 11 were recomputed in double precision. Their smallest margins are at least a thousand times the rounding error.

| part of the note | what was recomputed | result |
|---|---|---|
| 4, pairing inequalities | about 140,000 small union-closed families, as a test | no violation; 1,213 control families that are not union-closed violate them often |
| 5, comparison (5.1) | all 22,980,230 cases on the certificate's grid | all pass; margin 3·10⁻⁷ left after the reserve |
| 6, core comparison (O) | 4,497,076 corner checks; the ten-symbol inequality by numerical minimization | smallest corner value 1.256·10⁻⁶, needed 10⁻⁶ |
| 8, kernel tables | 1,440 references, 93 marked and 42 signed tables, 391,919 mixed entries, 93 polygonal lines | all proved; smallest margin about 6·10⁻¹⁴ |
| 9, inequality (9.1) | the whole triangle for 347 combinations, 187,553 boxes | all proved |
| 10, refund tables | 70 tables and 27,924 tangents | all proved; smallest tangent margin 2·10⁻¹⁰ |
| 10, label test | 275 strips, 40,620,235 pairs of triangles | all proved; smallest margin 5·10⁻¹² |
| 11, comparison (7.5) | 488 boxes, 2,339,570 node pairs | all pass; smallest gap 2.2·10⁻⁹ |
| 12, small end | (12.2) and the scalar steps of (12.3) | all proved |

Two controls show that the programs can fail. Lowering the label prices by 2% makes strips of the label test fail. Multiplying two constants in (9.1) by 0.999 makes 212 of the 347 combinations fail.

**What it relies on.** IEEE double arithmetic, and exp and log accurate to 4 units in the last place, for `coverI.cpp` and `cov91.cpp`. The two-point log-Sobolev constant and the (reverse) hypercontractive inequalities are quoted, not proved.

**Run it.** Download `certificate.zip` from the author's repository, unpack it, and link the unpacked folder here as `cert`. Python 3 with numpy, scipy and python-flint, and g++, are needed.

```
ln -s /path/to/unpacked cert
sh run_all.sh
```

Results go to `out/`. With the parts started side by side on 4 cores, a full run took about 15 minutes.

How to read the output: programs print `bad 0`, `not proven 0`, `failures 0` or `proved` when everything passes. Margins of about −10⁻¹⁵ are rounding error at points of equality. In `out/kern.txt` the line for the 93 polygonal lines shows −1.4·10⁻⁷. That first pass uses only the listed reference points; `rig3.py` then proves the 93 lines with references chosen freely.

A separate AI session ran all programs again on the author's files (commit dd9fb3e) and got the results in the table. It did not redo the derivations by hand.

| programs | sections |
|---|---|
| `pair.py` | 4 |
| `kfull.py`, `kfull.cpp`, `kfloat.py` | 5 |
| `osec.py`, `ten2.py` | 6 |
| `rig4.py`, `rig5.py`, `rig6.py`, `sec12.py` | 7, 8 and 12, one-variable and small-end inequalities |
| `kern.py`, `gramlow.py`, `rig1.py`, `rig3.py`, `eq81.py` | 8 |
| `tail1.py`, `rig7.py`, `cov91.cpp` | 9 (`tail1.py` also covers 7 and 8 numerically) |
| `books.py`, `table.py`, `tailP.py`, `rig2.py`, `avg10.py`, `coverI.cpp` | 10 |
| `pairs.py`, `sites_part.py` | 11 |
