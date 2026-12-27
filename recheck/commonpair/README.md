# Section 19: triples sharing at least two sites

Two programs for the branch of Sections 19.4 to 19.6 (`three:broad`, premise `t_ancho`), in both cases: one triple, or several
triples through a common pair. `r <= s` are the two thresholds. They share no code with the checker.

```sh
python3 -B recheck/commonpair/check.py          # 9 minutes of processor time
python3 -B recheck/commonpair/check.py --all    # 48 minutes
```

| Program | Written | Uses | Orders and thresholds | Result |
|---|---|---|---|---|
| `positions.cpp` | from the text, but **after** its author had seen the programs of the checker for this branch | bounds for each position only | every `r >= 4` and every `s` below the cutoff, 54 and 56–299 | no position reaches the target |
| the same | | | the same, 46–53 and 55 | 61,878 positions stay open, of which 13,304 have `r >= 5` |
| `paircase.cpp` | from the text, before the programs of the checker were opened | the bounds, then all rows that are possible at the position, and a colouring | `r = 4` and every `s`, 36–71 | no position reaches the target |

Together they cover **every threshold for n = 52 and 54–299**, and the threshold `r = 4` for 36–71.

## Not covered

- `r >= 5` for 28–51 and 53, and `r = 4` for 28–35. There the evidence is the checker and the reading of the text.
- An open position is not a counterexample. It means that the bounds do not finish the case. The article does not finish 28–57 with such
  bounds either: it goes on to test single rows and colourings.
- The lemmas that give the bounds are taken from the article. The programs test their numerical consequences, not their proofs.

## How the positions are treated

`P`, `G` and `Z` are the numbers of ordinary rows, of other genuine rows and of crooked rows, without the triples. Every root `h`, every pivot
`c >= h` and every `P` is treated up to n = 105. From 106 on it is every offset `w = c - h`, with ranges of `P` that are halved down to single
values where needed. Orders are never grouped, while the checker groups them. `positions.cpp` differs from the article in two more points: vacant
corners are bounded with an exact budget and not with fees, and up to n = 105 the least number of covered triples is computed exactly at each pivot.

## Expected output

The last line starts with `PASS common pair`, and the exit code is 0. `paircase.txt` has the number of positions for each order.

## Controls

The target is lowered until a position is left.

| Program | Order | Last reduction that passes | First that leaves a position |
|---|---:|---:|---:|
| `positions` | 58 | 15 | 16 |
| `positions` | 80 | 140 | 141 |
| `positions` | 106 | 27 | 28 |
| `positions` | 299 | 3760 | 3761 |
| `paircase`, one position (`c = 18`, `h = 0`, `P = 330`) | 36 | 101 | 102 |

`check.py` repeats those at 36, 106 and 299. The margin of `paircase` is wide, so it would not notice an error of a few units in a bound.
