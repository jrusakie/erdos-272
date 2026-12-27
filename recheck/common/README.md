# Common tools, Sections 2 to 8.4

Programs written from the text. They contain no code of O'Keefe. The comparisons import his modules from `checker/check`.
The reader had seen two notes of the first reading (`review/05-prices.md`, `review/08-labels.md`) before finishing.

```sh
python3 -B recheck/common/check.py          # 20 seconds for each random test, about 4 minutes
python3 -B recheck/common/check.py 8 4      # shorter, four at a time, 40 seconds
```

The last line begins with `PASS`. Three of the 23 runs use a bound that was altered by one unit on purpose. They must end with `FAIL`, and `check.py` requires it.

| Program | What it does |
|---|---|
| `labels_compare.py`, `labels_values.cpp`, `labels_text.hpp` | all bounds of Sections 8.1–8.4, computed from the text, against `four/labels.py`, for random and extreme arguments |
| `labels_search.cpp` | looks for a legal family that breaks a bound of Sections 8.1–8.4. Arguments: n, m, K, seconds, seed, mode 0–14, amount by which the bounds are lowered |
| `grids_compare.py` | corrections of Section 4 and block bounds of Section 5, n ≤ 299 |
| `blocks_search.py` | real positions and intervals against the function F and the saving of Section 5 |
| `twocharges.cpp` | the lemma "Two charges" for every row of 5 to 8 sites in a window of 14 to 16 sites, and for random rows |
| `local39_search.cpp` | the corollary for n ≤ 39 |
| `basics_compare.py` | finite facts of Section 2, first contacts, interval counts |

The random tests run for a fixed time, so the counts differ between machines. The numbers in the paper (46,101 arguments, about 250 million families for 21 ≤ n ≤ 80) are from longer runs on 27 December 2026.

**Limits.** A search that finds nothing is not a proof. For orders from 80 on the comparison of Section 8 is a sample of about 1,550 arguments. The search does not come near the total bound of Section 8.4, where several excesses are added. That step rests on reading and on the recomputed value.
