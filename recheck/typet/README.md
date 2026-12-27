# Section 19: rows of size at most three, without the case of a common pair

`empty.cpp` was written from the text before `empty.rs` of the checker was opened; its mode `log` was added later. The other
programs were written after `links.rs` had been read, so they are less independent.

```sh
python3 -B recheck/typet/check.py                      # all steps, 9 minutes of processor time
python3 -B recheck/typet/check.py --all centre         # every order 44 to 299, 11 minutes
python3 -B recheck/typet/check.py functions families   # 50 seconds
```

A C++ compiler is needed, and `rustc` for `functions` and `families`. The times are processor time on an Apple M-series computer.

| Step | Program | Time | What is recomputed | Orders | What is not |
|---|---|---|---|---|---|
| `empty` | `empty.cpp` | 3.5 min | Section 19.3: no site common to all rows of size at most three, and no pair. Every placement up to reflection. It runs twice: with all tests, and in the mode `log`, whose counts are compared with `logs/replay.log` | 28–73 | the list of the three configurations and the cost of a class are taken from the text |
| `centre` | `centre.cpp` | 4.5 min; 11 min with `--all` | `three:center`: exactly one common site. The numbers o and y are tried one by one, and each order is treated by itself, also from 240 on, where the checker uses 87 groups | 44–47 and every fourth order up to 299; with `--all`, every order 44–299 | **28–43**, see below. The lemmas of `three/links.tex` listed in the header of the program |
| `functions` | `functions.rs` | 5 s | functions of `checker/check/three/links.rs` against lists made by brute force: about a million comparisons on random boards | random, small boards | `joint`, `weighed` and `path` |
| `families` | `families.rs` | 45 s | every bound of `links.rs` on random legal families: 2,068 cases, none may be rejected | n = 13–26, **a sample** | |

`functions` and `families` test the author's program and not the article. `check.py` includes an unmodified copy of the functions of
`links.rs`; for `families` only `target(n)` is replaced, so that the target can be the size of the family.

## Limits

- **`centre` does not close the orders 28 to 43.** The author's program uses bounds that are not reproduced here. Orders that were tried,
  with the number of groups left open: 29 (254), 30 (135), 36 (10), 40 (2), 41 (21), 43 (7). An open group is not a counterexample: it only
  means that the bounds of `centre.cpp` are too weak there. For 28–43 this reader has only read `links.rs`.
- The largest size of a shortest row that misses the common site is below the threshold of `lem:star`. Up to 239 `check.py` takes this
  threshold from `checker/check/star/thresholds.py`; from 240 on it is ⌈7(n − 1)/50⌉ as in the text. This table is not tested here (see `../star`).
- Triples that share at least two sites (`marked.rs`, `positions.rs`, `geometry.rs`, `prefix.py`, `ranges.py`) are in [../commonpair](../commonpair/README.md).

## Expected output

The last line is `PASS typet: empty centre functions families`, and the exit code is 0. A step that fails prints `FAILED`, the last line starts
with `FAIL`, and the exit code is 1. The times go to the standard error. The main numbers are:

- `empty`: 0 survivors at each of the 46 orders, and the same placements and pivots as the log.
- `centre`: each line ends with `open 0`; `67 orders closed`, or `256 orders closed` with `--all`.
- `functions`: 0 differences.
- `families`: `[198, 1185, 358]` and `[40, 243, 44]` cases, none rejected.

## Controls

| Step | Change | Result |
|---|---|---|
| `empty` | n = 28, target lowered by 3 | 1 survivor (203 if it is lowered by 15) |
| `centre` | n = 97, target lowered by 5 | 1 open group (16 if it is lowered by 40) |
| `functions` | one formula raised by one | noticed |
| `families` | target raised by 90 | 62 of 327 cases rejected. Raised by 40, none: this test does not discriminate much |
