# Programs written from the text

These programs compute again parts of O'Keefe's proof for 21 ≤ n ≤ 299. Readers wrote them from his article
(`checker/article/`) or from our paper, and not from the code of the checker, except where the tables say
otherwise. None of them replaces the checker. The last section lists what was only read.

```sh
python3 -B recheck/run.py                   # the short steps, about 3 minutes
python3 -B recheck/run.py --full            # everything, about 3.5 hours of processor time
python3 -B recheck/run.py --list            # the steps with their times
python3 -B recheck/run.py --only links      # one theme; or one step, for example --only star/finite
```

`run.py` compiles the programs in a temporary folder and compares each output with `expected/<theme>-<step>.txt`.
It ends with `RECHECK PASS <k> programs` and exit code 0, or with exit code 1 if an output is missing, empty or
different. It needs Python 3.10 or later and a C++17 compiler (`CXX`, by default `c++`). `--jobs N` sets the number of
steps at the same time, 2 by default. The steps marked R start programs of the checker and need Rust 1.84 or later.

In the tables, F marks the steps that need `--full`. The time is processor time on an Apple M-series computer. To
repeat a row, run `python3 -B recheck/run.py --full --only THEME/STEP`. A *control* removes something that the
proof needs. It shows whether the test can fail.

The folders with their own README are separate, and `run.py` does not start them. `bash verify.sh recheck` runs the short part of
everything, and `bash verify.sh recheck-full` all of it.

| Folder | Checks | Command | Time |
|---|---|---|---|
| [common](common/README.md) | the common tools, Sections 2 to 8.4 | `python3 -B recheck/common/check.py` | 4 min |
| [endpoints](endpoints/README.md) | Section 14.5 for 28–299 and Section 14.6 for 28–51 | `python3 -B recheck/endpoints/check.py` | 4 min; with `--full`, 16 min |
| [typeu](typeu/README.md) | Section 14.4 for 28–299, the second line of the table of Section 14.2 for 13–27, the certificates `double21` to `double23`, the common labels at 25 and 27 | `python3 -B recheck/typeu/check.py` | 2 min |
| [typet](typet/README.md) | Section 19 without a common pair: no common site for 28–73, one common site for 44–299 | `python3 -B recheck/typet/check.py` | 9 min; every order, with `--all centre`, 11 min |
| [commonpair](commonpair/README.md) | Section 19 with triples that share at least two sites: every threshold for 52 and 54–299, first threshold 4 also for 36–71 | `python3 -B recheck/commonpair/check.py` | 9 min; with `--all`, 48 min |
| [typel](typel/README.md) | parts of Sections 17, 20 and 21; the colourings of Section 21 at n = 50 only | `python3 -B recheck/typel/check.py` | 2 min; with `--all`, 26 min |
| [replies](replies/README.md) | the three numbers of the colour program in the stage `six`, and cut replies | `python3 -B recheck/replies/check_color.py` | 5 s |

## star: Section 11

| Step | Checks | Range | Result | Time |
|---|---|---|---|---|
| `finite` | `lem:star` (`star.tex`), the comparison at orders 32–239 | all orders, 63,213 groups | the largest value is 84/100, at n = 42, as in the article | 7 s |
| `finite-control` | the same with the thresholds lowered by one | 32–239 | 18 orders fail | 7 s |

## reserved: Sections 14.5, 14.6 and 19.1

The search looks for a legal family that breaks a counting step. **It is weak evidence.** The boards have 6 to 15
sites, so it can refute a step but does not confirm the computations at 28 ≤ n ≤ 299.

| Step | Checks | Range | Result | Time |
|---|---|---|---|---|
| `search` | `three:one`, `three:two`, `three:shift`, `three:missing`, `three:marks` (`three/links.tex`), `three:radial` (`three/thresholds.tex`), `pairs:gap` (`pairs.tex`), `lem:enclosure` (`roots.tex`) | 186 searches, n = 6–15 | no violation; the margin 0 is reached in each test | 40 s |
| `search-control` | the same with one term removed | | violations for `two`, `missing`, `assigned`, `marks`, `radial 1` and `radial 2`. **None** for `nested`, `nested-units` and `radial 3`: the search does not test those terms | 40 s |
| `strips` | the count of strips in `pairs:gap` (`pairs.tex`) | right arm up to 13, all 13,183 cases | no failure | 1 s |
| `common_rows` | "Paying for the common rows" (`pairs.tex`) | gaps up to 78, 235 cases | least margin 0 | 1 s |

`three:marks` was tested without its term H(d), which these small boards never needed.

## pairs: one pair common to all triples

Case U with both common endpoints: Appendix A of the paper for n ≤ 27, and `pairs:both` (`pairs.tex`) for n = 28.

| Step | Checks | Range | Result | Time |
|---|---|---|---|---|
| `positions-13-22`, `positions-23` F to `positions-27` F | the positions that survive, against `short/evidence/geometry/P<n>.pos` | 13–27, every position | 510 groups, equal line by line | 37 s and 6 min |
| `positions-28` F | the first order of Section 14.5, without grouping the sizes, with the saving on common rows | n = 28, 4,032 placements | no survivor | 200 s |
| `colour` | the colouring of all surviving positions | 21–27, 109 questions | all excluded, with at least 45 colours to spare; the same number of candidate rows as in the logs | 9 s |

## twenties: Sections 15 to 18

| Step | Checks | Range | Result | Time |
|---|---|---|---|---|
| `certificates` | the certificates `price` and `supports` of `twenties/data`: `twenties:light` (`twenties/links.tex`), `twenties:b`, `twenties:root` (`twenties/supports.tex`) | price 20–22, supports 21–27 | all accepted, with the bounds of the article | 17 s |
| `occupancy` | the certificates `five/rows<n>.xz` for `five:quartet` and `five:pair` | 20–27 | 425, 476, 519, 563, 1480, 1610, 1738 (1560 without quartets), 1764, as in the article | 1 s |
| `moments` | the final arithmetic of `five:quartet` and `five:pair` (`five/moments.tex`) | 20–27 | all inequalities hold | 1 s |
| `three_triples-part`, `three_triples-21` F to `three_triples-27` F | `teen:centre` (`teen.tex`): three triples without a common site | 21–27, all 68,902,984 placements | at most 216, 234, 253, 273, 297, 317, 343 colours, never more than B(n) | 10 s and 19 min |
| `words` | `repeat:words` (`repeat.tex`) | five pairs | at most 10 rows. The list of patterns does not grow after width 16, which is a check and not a proof | 1 s |
| `projection` | `repeat:projection` (`repeat.tex`) | all degree lists | least value 912/12 | 1 s |
| `small_linear` | `repeat:smalllinear` (`repeat.tex`) | 90 sets | excess at most 5 | 1 s |
| `labels` | `twenties:labels` (`twenties/supports.tex`), d = 2 | 27 sites | 238, and 257 is enough | 1 s |

`certificates` and `occupancy` read the data files of the checker. They generate the rows and the costs themselves.

## links: one site common to all triples

Appendix B of the paper, against `short/evidence/geometry/L<n>.pos` and `L<n>.log`. The first version of
`positions.cpp` shared an error with our appendix, a condition that is false when the pivot is the common site. Another
reader found it. The program, the appendix and the evidence have the corrected condition.

| Step | Checks | Range | Result | Time |
|---|---|---|---|---|
| `positions-13-21`, `positions-22` F to `positions-27` F | the positions that survive and their bounds | 13–27, every position | 8,586 survivors, equal line by line | 2 s and 30 s |
| `colour-corrected` | the five questions that the correction added | n = 23 and 27 | 228 colours (259 needed); 322, 323, 323, 322 (358 needed) | 14 s |
| `colour-21`, `colour-22` F to `colour-27` F | other questions of the logs | **a sample**: one in 20 for n = 21, one in 40 for 22–27 | all excluded; the same number of candidate rows | 1 s and 7 min |

## catalogues: rows with few intrinsic triples

| Step | Checks | Range | Result | Time |
|---|---|---|---|---|
| `prefixes`, `prefixes-slow` F | the 26 catalogues of `checker/check/common/receipts.json` (`six:catalogue`, `six.tex`), by another method: prefixes and not a longest AP | n up to 120 | the same rows and SHA-256 | 65 s and 140 s |
| `prefixes-unpruned`, `prefixes-unpruned-slow` F | six of them again without the pruning bound | | the same | 20 s and 56 s |
| `census` | the tables of rows for the orders 20–27, from the definition | 14 tables | the counts and SHA-256 in `expected/` | 2 s |
| `census-checker` F R | the same tables against `checker/check/twenties/census.rs`, which uses subset sums | 14 tables | equal byte by byte | 5 s |

## large: Sections 22, 8.5 and 9

`certificates` runs the checker on one part of `checker/check/large`, records each value that enters an
inequality, computes it again with `values.cpp` and `two.py`, and walks the tree with the rules in `walk.py`. The
coefficients are tested for every size and not by classes.

| Step | Checks | Range | Result | Time |
|---|---|---|---|---|
| `certificates-80`, `-88`, `-96` F R | Section 22, all certificates of `lower.xz` | 80–102 | 65,379 combinations and 120 pivots accepted; all values equal, except some losses of `large:centers`, where the checker uses a weaker bound | 7 min |
| `certificates-103-117` F R and the other steps named after their orders | the same, all certificates of `inner.xz`, `nearby.xz`, `middle.xz` and of `center.xz` up to 299 | 103–299 | 237,540 combinations and 55 pivots accepted; values as above | 2.7 h |
| `corners` F R | `large:corners` (`labelsplus.tex`, Section 8.5) | 870 random cases with n = 12–17 by definition; 3,100 random families of intervals, n ≤ 30 | no difference, no violation, many equalities | 46 s |
| `families` F R | the prices of Section 22 on 100 random legal families | n = 28–44, **a sample** | no violation. Keys 16, 19, 20, 21, 25 and 26 never applied | 37 s |
| `weights` | the weights at the removed sites (`large:pivot`) and the list of shapes (`large:two`) | small and random rows; cores of 5–9 sites, step up to 6 | least weight 2, no shape outside the list | 19 s |
| `thresholds-15-90`, `thresholds-91-110` F to `thresholds-152-299` F | the table of `lem:bridge` (`bridge.tex`, Section 9) | 15–299, every order | all thresholds hold. For 15–151 the counts are those of the article: 219 checks, 510 ranges, 22,977 pivots | 7 s and 8 min |
| `bridge` | the inequalities of Section 9 on 3,000 random legal families | n = 15–24, **a sample** | no violation | 24 s |

## Not recomputed

These parts were read, and the checker computes them. No other program covers them.

| Section | Part |
|---|---|
| 8 | the sum of several excesses in Section 8.4: only its value. For n ≥ 80 the comparison of Sections 8.1–8.4 is a sample |
| 11 | n ≥ 240, a proof by formula |
| 14 | Section 14.2 except two lines of its table, Section 14.3; the derivation of the closed inequality `eq:nine` |
| 15–18 | about 21,000 of the requests of `cover.py`; the programs in `checker/check/teen`, which concern n ≤ 19 |
| 17 | the distinguished and retained cases for 34–79, the certificates `prices29` to `prices33`, most of `five:105` |
| 19 | one common site at 28–43; triples sharing at least two sites with first threshold 5 or more at 28–51 and 53, and 4 at 28–35 |
| 20 | the cases of `coverage`, `narrow` and `area` |
| 21 | the boxes at every order except 28, 50 and 79, the colourings at every order except 50 |
| 22 | the values of `labels.upper`, `profiles.cheap_label`, `marks.profile` and `prices.extra`, and the chain of prices of `six/prices.py` (keys 4, 19, 20 and 21). They are taken from the checker |
| 7.1 of our paper, links | the colourings outside the sample. Another program checked their answers (`short/check_mixed.py`), but did not compute them again |

The join of the cases is checked in [COVERAGE.md](../COVERAGE.md).
