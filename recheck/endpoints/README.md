# Sections 14.5 and 14.6

A row is a pair {h, x}, and the rows of size at most three share both of these sites (14.5) or exactly one of them (14.6).
The programs were written from the text and share no code with the checker. `one_endpoint` had passed on its whole range, and
`both_endpoints` for 28 ≤ n ≤ 34, before `checker/check/pairs` was opened. Counters, the mode `grouped` and one early exit
that the text describes were added later.

```sh
python3 -B recheck/endpoints/check.py            # about 4 minutes of processor time, two runs at the same time
python3 -B recheck/endpoints/check.py --full     # also Section 14.5 for 61 to 79, 16 minutes of processor time
```

| Program | What it computes | Orders | Result |
|---|---|---|---|
| `one_endpoint.cpp` | all 5,191,512 positions of Section 14.6, with one pair and with several | 28–51 | nothing remains open |
| `both_endpoints.cpp` | Section 14.5. Up to 79 every pair (a, b) of least sizes by itself, without the class "nine or more". From 80 on every a ≤ 8, and the closed inequality `eq:nine` for a ≥ 9 | 28–299 | nothing remains open |
| `reserved_union.cpp` | the saving ⌊x/d⌋ + ⌊y/d⌋ for d = 2, 3 | gaps up to 78 | 235 cases, least margin 0 |

`check.py` compares the totals with [logs/replay.log](../../logs/replay.log): three numbers for each of the 24 orders of Section 14.6,
and six numbers at each of the nine places of the log up to n = 299 for Section 14.5 (four places without `--full`).

**The tests can fail.** With the target lowered by one, 6 positions remain open at n = 28 in Section 14.6, all with several pairs, and 4 and 7 at
n = 28 and 29 in Section 14.5. The inequality `eq:nine` still holds at n = 81 with the target lowered by 79 and fails with 80. `check.py` requires this.

**Limits.** The inequalities of the article are taken as given: the programs check the comparison and not the lemmas. For n ≥ 80 and a ≥ 9 there is no
enumeration. Several pairs without a nonunit omitter are treated in the article by `star:common`, which is not recomputed here.
