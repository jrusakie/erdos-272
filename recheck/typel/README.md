# Sections 17, 20 and 21: minimum sizes four, five and six up to n = 79

Programs written from the text by a reader who also read the programs of the checker for these sections. Which came first was not recorded,
so do not take them as written before the author's code was seen.

```sh
python3 -B recheck/typel/check.py                  # 2 minutes of processor time
python3 -B recheck/typel/check.py --all            # everything, 26 minutes
python3 -B recheck/typel/check.py five pricing     # chosen steps; --jobs N sets how many commands run at once (default 2)
```

A C++ compiler and `rustc` are needed: some imported modules of the author start his Rust programs. The times are processor time on an Apple M-series computer.
Each program can also be run by itself, for example `python3 -B recheck/typel/closing.py A 0 24`.

| Step | Command | Time | What is recomputed | Orders |
|---|---|---|---|---|
| `five` | `occupancy.py six` | 5 s | the bounds U of `five:six`, from the certificates `rows<n>.xz` | 28–38 and 49 |
| | `occupancy.py quintuples` | 10 s | the 68 certificates for the quintuples; rows, gains, hulls and inequalities are generated here | 28 |
| | `simple` (from `simple.cpp`, started by `check.py`) | 1 s | the finite data in the proof of `five:105` | board of 36 sites |
| `pricing` | `pricing.py gains` | 1 s | U_d of `six:pitch`: 360 cases against all downsets, 160 against `pitch.rs` | |
| | `pricing.py families` | 13 s | `six:pitch` on 6,000 random legal families, **a sample** | 20–33 |
| | `pricing.py debits` | 37 s | 3 of the 26 catalogues of sets with small f, eight debits E, and the sum 292 of `six:gain6` | 49–79 |
| | `pricing.py prefix` | 6 s | the three lines of `six:prefix`, with the debits 915, 1129 and 1860 | 50–79 |
| `seven` | `seven.py FIRST LAST` | 50–55: 8 s | Section 17, minimum size five with r = s = 7 | 50–55; with `--all`, 50–79 |
| `boxes` | `geometry.py` | 2 s | counts of positions of Section 21, by brute force: 1,500 positions, 12 tables of weights, 6,000 random families, 14 values of the bound E | up to 37 |
| | `boxes.py N` | 28: 3 s; 50: 20 s; 79: 45 s | Section 21, steps 1 and 2: the boxes (P, G′) that remain | 28 and 50; with `--all`, 79 |
| `closing` | `closing.py LETTERS FIRST LAST` | A: 28 s; F and D: 2.5 min; V: 19 min | Section 21, steps 3 and 4: every remaining box is excluded by colourings at each pivot and residue modulo 6 | **50 only**: case A; with `--all`, also F, D and V |

## What is taken from the author

- `pricing.py`, `seven.py`, `boxes.py`, `geometry.py` and `closing.py` import modules from `../../checker/check` and do not change them. The header of each program
  lists them. The most important are the bound on J (`labels.upper`), the bounds for large ordinary counts (`large.pivot`), those for triples (`large.triples`),
  `five.marks`, `five.native` and `lem:blocks` (`common.blocks`). These bounds are not tested here; `../common` tests some of them.
- `seven.py` reads the author's catalogues for size 7 and more. One of them, (79, 7, 21), is computed again by `pricing.py debits`.
- `occupancy.py quintuples` takes `five:105` as a hypothesis. `simple.cpp` checks only its finite data; the rest of the proof was read.

## Not recomputed

- Section 21: the colourings at every order except 50, and the boxes at every order except 28, 50 and 79.
- Section 17: the distinguished and retained cases for 34–79, and the certificates `prices29` to `prices33`.
- Section 20: the cases of `coverage`, `narrow` and `area`. (Only 3 of the 26 catalogues are computed here. `../catalogues` has all of them.)
- The table of Section 7. A random search up to size 20 found no violation, but it proves nothing and it is not included.

## Expected output

Every command prints `ok` before its name, and the last line is `PASS typel: 20 commands, 0 not as expected` (29 with `--all`), with exit code 0.
Otherwise the line has `WRONG`, the last line starts with `FAIL`, and the exit code is 1. The times go to the standard error. The main numbers are:

- `occupancy.py`: least margins 21, 1 and 18 for the simple, fixed and maximal certificates.
- `simple`: 1,653 multisets and 5,379 pairs of disjoint edges, none with both completions.
- `pricing.py`: no difference in 360 + 160 values; margins 1532, 8235 and 950 for `six:prefix`.
- `boxes.py`: n = 28 leaves 269 and 237 boxes for sizes 4 and 5; n = 50 leaves 228 and 192; n = 79 leaves none. The author's program gives the same number in every case.
- `closing.py`: every pivot is closed, with 55 colourings for A, 118 for F and D, 183 for V with sizes 5 to 8 and 436 for V with sizes 9 to 13.

## Controls

The commands with `control` must end with `FAIL`, and `check.py` requires it.

| Command | Change | Result |
|---|---|---|
| `occupancy.py control` | n = 28, first bound U lowered by one | not proved |
| `simple control` | thresholds lowered by one | other numbers |
| `pricing.py control` | price raised by one | a legal family violates it |
| `seven.py 50 50 control` | target lowered by 60 | a range of P stays open |
| `geometry.py control` | deduction raised by one | a family violates it |
| `boxes.py 79 control` (`--all`) | target lowered by 40 | 10 boxes stay open |
| `closing.py A 24 24 control` | without the colourings | a box stays open |

`closing.py` has no control with a lower target. Case A still closes with the target lowered by 40 at pivot 24 and by 80 at pivot 12, and the first
amount that leaves a box open was not found, because the colourings become very slow. The control above only shows that the colourings are needed.
