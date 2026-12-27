# Notes of the first reading

These are working notes on O'Keefe's article, version 1, section by section. They were written by OpenAI Codex on 24 and
25 December 2026, with his text and his programs side by side. "I" is that system. They say which inferences were checked, how a step was
completed where the article is brief, and which program tests which inequality. They were not edited afterwards, except for this page.

They are a reading and not a proof. The paper refers to them once, in Appendix B.2, for a step that
`short/smallgrid.py` also checks by enumeration. The readers of the second reading, which belong to another
family of models, first formed their own view and then compared it with these notes. Its result is Section 8 of [the paper](../paper/272.pdf), and its
programs are in [recheck/](../recheck/README.md).

"O" is the article and "O §8" its Section 8. Programs named `four/labels.py` and the like are in [checker/check](../checker/check).
The "hardened" checker is the one with the changed protocol. `pairproof.cpp` is in [short/](../short).
`pair-alternative.md` and `link-alternative.md` are earlier versions of Appendices A and B of the paper. `Solution` is part of the [Lean project](../lean/README.md).

| Note | Subject | Used for 21 ≤ n ≤ 299 |
|---|---|---|
| [00-scope](00-scope.md) | first reductions, order of the cases, §§2–3 | yes |
| [04-grids](04-grids.md) | counting rows on a grid, §4 | yes |
| [05-prices](05-prices.md) | first contacts and two lists, §5 | yes |
| [06-roots](06-roots.md) | incidences at a root, §6 | yes |
| [07-tariff](07-tariff.md) | intrinsic triples of a row, §7 | yes |
| [intrinsic](intrinsic.md) | the bound for rows with six elements, used in 07 | yes |
| [08-labels](08-labels.md) | rows that miss one site of an AP, §8 | yes |
| [09-bridge](09-bridge.md) | *bridge*, §9 | yes |
| [10-infinite](10-infinite.md) | estimates for all large n, §10 | no |
| [11-star](11-star.md) | *star*, §11 | yes |
| [12-certificates](12-certificates.md) | certificates and first orders, §§12–13 | in part |
| [14-pairs](14-pairs.md) | type U, §14 | yes |
| [15-teen](15-teen.md) | orders 13–19, §15 | in part |
| [16-repeat](16-repeat.md) | repeated triples, §16 | 21–27 |
| [17-five](17-five.md) | at least five elements, §17 | yes |
| [18-twenties](18-twenties.md) | orders 20–27, §18 | 21–27 |
| [19-links](19-links.md) | one common site, §19.1 | yes |
| [19-triples](19-triples.md) | the rest of type T, §§19.2–19.6 | yes |
| [20-six](20-six.md) | prefixes and at least six elements, §20 | 37–79 |
| [21-four](21-four.md) | at least four elements, §21 | 21–79 |
| [22-large](22-large.md) | orders from 80, §22 | 80–299 |
