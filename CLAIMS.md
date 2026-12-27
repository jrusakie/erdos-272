# Claims

One row for each claim, with its support and its limits. Numbers without a source refer to [paper/272.pdf](paper/272.pdf), "O'K" to
version 1 of [O'Keefe's article](https://doi.org/10.5281/zenodo.25211062).

**Classes.** *Lean*: proved in Lean 4 in this package, without hypotheses unless they are named. *Paper*: proved in the text.
*Computed*: a finite computation, with its reduction proved on paper. *Cited*: proved by others and not repeated here.
*Pending*: not done.

All paper proofs and all correspondences between text and programs have one limit in common: **no human mathematician has reviewed them.**

## 1. The question

| # | Claim | Class | Support | Limits |
|---|---|---|---|---|
| 1 | t(n) is defined as in Formal Conjectures, commit `5f2098d5`. | Lean | [Problem.lean](lean/Solution/Problem.lean); `checks/statement/cross.sh` compares the elaborated definitions | The wording of the problem page lists sets with indices. They are understood to be different (Section 1.1) |
| 2 | B(n) = C(n,2) + ⌈n/4⌉ = 1 + C(n,2) + ⌊(n−1)/4⌋. | Paper | Section 1.1, one line | |

## 2. Without hypotheses

| # | Claim | Class | Support | Limits |
|---|---|---|---|---|
| 3 | t(n) ≥ B(n) for every n ≥ 1 (Szabó 1999). | Lean | `lower_bound`; Theorem 3.1 | |
| 4 | A family with a common element has at most B(n) sets (Yang 2026). | Lean | `centered_upper`; Theorem 3.3 | |
| 5 | A family with two different sets of two elements has at most B(n) sets (Davis's project 2026). | Lean | `two_members_upper`; Lemma 4.3 | |
| 6 | t(n) = B(n) for 1 ≤ n ≤ 12. | Lean | `Summary.small`; also exhaustive search for n ≤ 9, `checks/small.py` | |
| 7 | t(n) = B(n) for n ≥ 8000. | Lean | `exact_8000` | Earlier results: see row 10 |

## 3. Every order

| # | Claim | Class | Support | Limits |
|---|---|---|---|---|
| 8 | **t(n) = B(n) for every n ≥ 1.** | Theorem of O'Keefe: Paper and Computed | O'K; replay of all 13 stages, [logs/replay.log](logs/replay.log) | Not formalised for 21 ≤ n ≤ 299 |
| 9 | If the equality holds for n ≤ 20 and n ≥ 300 and the 18 premises hold, it holds for every n ≥ 1. | Lean, with these hypotheses | `Summary.reduction`; Theorem 2.1 | |
| 10 | The equality holds for n ≤ 20 and n ≥ 300. | Cited | S. Jain, version 3.7.2, Lean, audited by Erdős Problem a Day on 16 December 2026. Also O'K | Not run by us, not redistributed |
| 11 | **For 21 ≤ n ≤ 299 the 18 premises imply t(n) = B(n): no case is missing.** | Lean, from the premises | `Plano.cierre`; Theorem 4.4; [COVERAGE.md](COVERAGE.md) | Says nothing about the premises |
| 12 | The checker visits every position of the premises. | Computed | `coverage/positions.py`, `coverage/order.py`; Section 8.2 | Some ranges were entered by hand. COVERAGE.md names them. At 21–27 by reading only |

## 4. The 18 premises

Each premise is a statement of O'Keefe's article (Table 2). *His proof* and *his checker* support all of them. The proof was read again for
this work and the checker replayed. The last two columns say what more was done and what was not.

| # | Lean field | Orders | O'K | Stage | Recomputed by programs written from the text | Without a second program |
|---|---|---|---|---|---|---|
| 13 | `puentes` | 21–299 | Lemma 9.1 | bridge | all thresholds for 15–299 | |
| 14 | `estrellas` | 21–299 | Lemma 11.1 | star | all of 32–239 | 240–299 rests on a formula |
| 15 | `veinte` | 21–27 | Sections 9, 14–19, 21 | several | all certificates of `twenties` and `five/rows20`–`27`; two of the steps by the other computation of Section 7 | about 21,000 graph questions of `twenties/cover.py` |
| 16 | `u_vacio` | 28–43 | Section 14.4 | pairs | all | |
| 17 | `u_uno` | 28–51 | Section 14.6 | pairs | all 5,191,512 positions, same totals as in the log | |
| 18 | `u_dos` | 28–299 | Section 14.5 | pairs | all, same totals as in the log | from 80 on, the derivation of the closed inequality for least sizes ≥ 9 |
| 19 | `centro_corto` | 28–51 | Lemma 19.2 | three | all for 44–51 | 28–43 |
| 20 | `centro_largo` | 52–299 | Lemma 19.2 | three | all, one order at a time | |
| 21 | `t_vacio` | 28–73 | Section 19.3 | three | all: the same number of positions as in the log at each of the 46 orders | |
| 22 | `t_ancho` | 28–299 | Section 19.4, Lemma 19.9 | three | every threshold for 52 and 54–299; first threshold 4 for 36–71 | first threshold 5 or more for 28–51 and 53; 4 for 28–35 |
| 23 | `seis` | 37–79 | Lemmas 20.1, 20.8, 20.9, Proposition 20.5 | six | the catalogues; the function U_d, eight sums of debits, the margins of Proposition 20.5 for 50–79 | part of Lemmas 20.8 and 20.9 |
| 24 | `filas28`, `filas37` | ≤ 28, ≤ 37 | Lemma 17.3 | five | the certificates `rows28` to `rows38` |  |
| 25 | `l_cuatro` | 28–79 | Proposition 21.1 | four | at 28, 50 and 79 the list of remaining cases; at 50 all colourings | the other orders |
| 26 | `l_cinco` | 28–36 | Proposition 17.1 (1) | five | the certificates of `five:six` and the 68 of the quintuples at n = 28 | `prices29`–`prices33`, distinguished and retained cases |
| 27 | `l_cinco_medio` | 37–79 | Proposition 17.1 (2) | five, six | r = s = 7 for 50–79 | distinguished and retained cases |
| 28 | `l_seis` | 39–79 | Proposition 20.10 | six | the catalogues and debits of Section 20 | the programs `coverage`, `narrow` and `area` |
| 29 | `l_grande` | 80–299 | Proposition 22.1 | large | all certificates, 302,919 combinations | four functions of Section 8 that enter them (Table 5) |

Table 5 gives more detail. Programs: [recheck/](recheck/README.md) and [short/](short/README.md).

## 5. The checker and its protocol

| # | Claim | Class | Support | Limits |
|---|---|---|---|---|
| 30 | `checker/` is the published version 1 except for the difference in `protocol/protocol.diff`. | Computed | `protocol/compare_original.py` | |
| 31 | A reply that is empty, cut short or altered is refused where version 1 would have accepted some of them. | Computed | `protocol/test_gates.py`, 41 altered replies | A test of 41 cases, and reading of the reader programs. Not a proof about the programs |
| 32 | All 13 stages pass for every order, with nothing taken from earlier runs. | Computed | [logs/replay.log](logs/replay.log), repeated in [logs/replay-2.log](logs/replay-2.log) and on Linux in [logs/linux/replay.log](logs/linux/replay.log) with the same lines | One computer, arm64, with macOS and with Ubuntu in a virtual machine. The published version was replayed on other computers by others |
| 33 | The 26 catalogues of exceptional rows are complete. | Computed | Three separate programs give the same rows, `protocol/catalogue.log` and `recheck/catalogues` | |
| 34 | Two steps at 13 ≤ n ≤ 27 hold by another computation. | Paper and Computed | Theorem 7.1, Appendices A and B, [short/](short/README.md) | Earlier versions of this computation had two errors, described in Section 7.2 |

## 6. Not claimed, or not done

| # | Item | State |
|---|---|---|
| 35 | A formal proof of the upper bound for 21 ≤ n ≤ 299 | Not done. The 18 premises are hypotheses |
| 36 | O'Keefe's Section 23, on the structure of extremal families | Not examined. The question does not need it |
| 37 | Discovery of the theorem or of its proof | Not claimed. They are O'Keefe's |
| 38 | Review by a human mathematician | Pending |
| 39 | Run of the workflow on GitHub, Linux x86-64 | Not a support of any claim above, because this table was closed before the first run. Result on the [Actions page](https://github.com/jrusakie/erdos-272/actions). The same commands were run on Linux arm64, see [REPRODUCIBILITY.md](REPRODUCIBILITY.md) |
