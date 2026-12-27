# Sections 14.2 and 14.4, and some finite steps for n = 21 to 27

Programs written from the text by a reader who also read the programs of the checker that are named below. Which came first was
not recorded, so do not take them as written before the author's code was seen.

```sh
python3 -B recheck/typeu/check.py                  # all, 2 minutes
python3 -B recheck/typeu/check.py empty sums       # chosen steps
```

A C++ compiler is needed, and `rustc` for the step `labels`. The times are processor time on an Apple M-series computer.

| Step | Program | Time | What is recomputed | Orders | What is not |
|---|---|---|---|---|---|
| `empty` | `empty.cpp` | 5 s | Section 14.4: no site common to the rows of size at most three. Progressions are explicit sets, and numbers of slots are direct counts. Compared with `empty.rs` and `direct.rs` through the log | 28–57 | `eq:pcontacts` and `lem:support` are taken from the text |
| `sums` | `sums.py` | < 1 s | the closed inequalities of Section 14.4 and `eq:nine`, in exact arithmetic (the checker uses `long.py`) | 58–299 and 80–299 | the lemmas behind the two formulas |
| `witnesses` | `witnesses.cpp` | 45 s | Section 14.2, second line of the table: a pair {a,b} and triples {a,c,x}, {b,c,y} (the checker uses `early.py`) | 13–27 | the other lines of the table; `lem:sparse` and `lem:support` |
| `double` | `double.cpp` | 30 s | another reader of the certificates `double21` to `double23` of `checker/check/twenties/data`. The gains are computed again as sums over all subsets | 21–23 | the rules of the text on which each inequality rests |
| `labels` | `labels.cpp`, `cells.py` | 50 s | the test "Common labels" of `twenties/centre.tex`, with its own rows, ranks and colouring | 415 cells at n = 25 (TF) and n = 27 (DF) | the cells and their limits: `cells.py` takes them from `cover.py` of the checker. About 21,000 other requests of `cover.py` are not repeated |

Sections 14.1 and 14.3 have no program here. `../endpoints` treats Sections 14.5 and 14.6.

## Expected output

The last line is `PASS typeu: empty sums witnesses double labels`, and the exit code is 0. A step that fails prints `FAILED`, the last
line starts with `FAIL`, and the exit code is 1. The times go to the standard error. The main numbers are:

- `empty`: 458,955 placements, 617 that need witnesses, 14,028,186 choices of witnesses, 29,986 that need the last refinement;
  each of the 30 orders equals `logs/replay.log`.
- `sums`: largest bound − B(n) is −1 at n = 61, and −79 at n = 81, as in the log.
- `witnesses`: no survivor; the numbers of placements equal the formulas of the text.
- `double`: 917, 1,040 and 1,248 pairs; largest values 212, 233 and 255, which are exactly B(n) − 4. At n = 23 there are 1,250 records
  for the 1,248 pairs.
- `labels`: no cell is open; the least margin is 17.

## Controls

Each step also runs with something left out, and `check.py` requires that this fails.

| Step | Change | Result |
|---|---|---|
| `empty` | without the last refinement | orders 28–33 are above B(n), by up to 16 |
| `sums` | smaller orders | the inequalities fail at 28 orders up to 57, and at 13 orders up to 41 |
| `witnesses` | n = 21 without supports and colouring | 78,879 positions remain |
| `double` | n = 21, constant of the objective raised by one | 224 of 917 records fail |
| `labels` | one position with one common label instead of 15 | its cells stay open |

**Where there is no slack.** Section 14.4 closes with margin exactly 0 at n = 28 to 33, and the certificates `double` reach their target
exactly. An error of one unit in these places would matter.
