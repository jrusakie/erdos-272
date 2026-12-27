# Why the cases are exhaustive

**Claim.** For every n ≥ 1, a family F of subsets ("rows") of [n] in which any two distinct rows meet in a nonempty arithmetic progression (AP) has at most B(n) = C(n,2) + ⌈n/4⌉ rows.
This note argues only that the cases below leave nothing out. That each case is *impossible* is proved in O'Keefe's article (labels such as `four:bound`) with the named checker stage.

**The split.** Suppose |F| > B(n) and keep exactly B(n)+1 rows. A family with a site common to all rows has at most B(n) rows (`lem:common`), so no site is common and no row is a singleton. Let m be the smallest row size. Exactly one case holds:

- **U**: some pair of sites meets every row. (A row of size two is such a pair.)
- **T**: no such pair, and m = 3.
- **L**: no such pair, and m ≥ 4.

Let H_j be the intersection of all rows of size at most j (the whole board if there are none). H_j shrinks as j grows and is empty at j = n, so r = min{j : |H_j| ≤ 1} and s = min{j : H_j = ∅} exist, and m ≤ r ≤ s ≤ n.

- U: after adjoining the pair if absent, H_3 lies inside it, so |H_3| is 0, 1 or 2.
- T: |H_3| is 0, 1, or at least 2.
- L: the integers (m, r, s) with 4 ≤ m ≤ r ≤ s.

Large s is excluded separately. If every row missing some site x (at least one exists) has size at least a threshold, then |F| ≤ B(n): `lem:star` in general, `lem:bridge` for m ≥ 4. Only s below the threshold remains, a finite list for each n.

**Table.** For every n ≥ 1, each case, with its subcase where one is listed, falls in exactly one row.

| Case | n | Closed by | Checker stage | Lean statement that the split has no gap |
|---|---|---|---|---|
| all | 1–12 | `initial:bound` | initial | none needed; also (a) |
| U | 13–27 | `pairs:bound` (several pairs; triangle; \|H_3\| = 1 by `three:shortpair`; \|H_3\| = 2) | pairs, three | `Veinte.u_corto` (21–27) |
| U, \|H_3\| = 0 | 28–999 | `pairs:bound`, §pairs:empty | pairs | `tramo` (28–299) |
| U, \|H_3\| = 1 | 28–51 | `pairs:bound`, §pairs:one | pairs | `tramo` |
| U, \|H_3\| = 1 | 52–999 | `three:center` | three | `tramo` |
| U, \|H_3\| = 2 | 28–999 | `pairs:bound`, §pairs:both | pairs | `tramo` |
| T and L | 13–19 | `teen:bound` | teen | (a) |
| T | 20–27 | `twenties:bound` | twenties, three, four | `Veinte.t_corto` (21–27) |
| L | 20–27 | `twenties:bound`, with `five:bound`(1) for m ≥ 5 | twenties, four, five | `Veinte.l_corto` (21–27) |
| T, \|H_3\| = 1 | 28–999 | `three:center` | three | `tramo` |
| T, \|H_3\| = 0 | 28–999 | §three:empty | three | `tramo` |
| T, \|H_3\| ≥ 2 | 28–999 | §three:broad and following | three | `tramo` |
| L, m = 4 | 28–79 | `four:bound` | four, six, five | `Pendiente.hojas` |
| L, m ≥ 5 | 28–36 | `five:bound`(1) | five | `Pendiente.hojas` |
| L, m = 5 | 37–79 | `five:bound`(2) | five, six | `Pendiente.hojas` |
| L, m ≥ 6 | 37–79 | `six:bound` | six | `Pendiente.seis_hoja` |
| L | 80–999 | `large:bound` | large | `Pendiente.hojas` (80–299) |
| U, T, L | ≥ 1000 | `prop:infinite`, `pairs:bound`, `three:bound` | infinite, star, pairs | (a) |

(a) For n ≤ 20 and n ≥ 300 the formula is also proved in Lean by S. Jain (`outer_value_20_300`), through a public build audited by the site. So **21 ≤ n ≤ 299 is the range that rests on this table.**

The Lean names are in `Erdos272.Plano`. `upper_of_cases` proves the reduction to U, T and L. `tramo` proves that fifteen case statements cover 21–299. `Pendiente.hojas` derives those fifteen from eighteen premises with smaller parameter ranges, and `cierre` concludes the exact value from the eighteen. **The premises themselves are hypotheses of these theorems.** They are supplied by the article and the checker, not by Lean. The local build log lists only `propext`, `Classical.choice` and `Quot.sound` for `cierre`.

**No circular use.** At a fixed n the order is U, then T, then L. Two places need care.

- *13–27.* Families with two or more pairs are excluded first. The case |H_3| = 1 of U uses only that. The matching statement in T (`three:shortlinks`) is used after U is complete.
- *|H_3| = 1 from 28.* At 28–51, U has its own argument, which takes from §three only `three:reserved`, a lemma that does not assume U. `three:center` is then proved from U and used in T. From 52 on, `three:center` does not use U and serves both cases.

The results used from later sections (`four:lower`, `five:bound`(1), `six:gain6`, `six:prefix`) do not use the conclusions of T, `four:bound`, `six:bound` or `large:bound`.

**What was recomputed.** `coverage/positions.py` checks the list of positions, not the inequalities at each position.

- *Case L, 28–79.* All 12,904 quadruples (n, m, r, s) below the `lem:bridge` threshold were compared with the cases emitted by the checker's own generators, plus the range lemmas (`gain6`, `prefix`, and the size-six prices), whose ranges were entered by hand. When the article splits a case into alternatives, all of them were required. None is missing. Deleting any one rule at one n leaves a gap in 1,109 of 1,112 trials; the other three are covered twice.
- *Thresholds, 21–299.* The checker's thresholds for s reach at least as far as those in the Lean premises.
- *Case T, |H_3| ≥ 2, 28–299.* No (n, r, s) is missing, using loop bounds transcribed from the source.
- *Counts.* The numbers of positions computed from the definitions equal those in `logs/replay.log` for: U with |H_3| = 1 at 28–51 (5,191,512), U with |H_3| = 2 at 28–999 (1,649,294,702 parameter boxes), five smaller enumerations, and the 3,183 cases of `four` at 28–79.
- *Order of use.* `coverage/order.py` sorts 33 results and 78 uses without a cycle. The uses were entered by hand, each with a line of `checker/article`. The program checks that the line contains the reference; it cannot check that no use was forgotten.

At 21–27 the ranges of the stage `twenties` were compared with the article by reading only.

Both programs need only Python, and take less than a second: `python3 -B coverage/positions.py` and `python3 -B coverage/order.py`. The first one imports the generators from `checker/check`.
