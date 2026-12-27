# Orders 13 to 27: two steps by another computation

Evidence for Theorem 7.1 of the paper, with proofs in its Appendices A and B. The two steps are those where the
checker of O'Keefe reads lists of positions. This computation uses none of his programs, no list of positions and
no grouping of cases.

| File | Content |
|---|---|
| `pairproof.cpp`, `linkproof.cpp` | positions for part P (Appendix A) and part L (Appendix B) that survive the counting inequalities |
| `geometry.py` | runs through all positions, keeps the strongest questions, sends them to `mixed` |
| `mixed.cpp` | lists the rows still possible at a position and distributes them into classes |
| `check_mixed.py` | checks every reply of `mixed`: the leaves of the tree must add up to 2^n |
| `run.py` | builds the programs and computes everything from nothing |
| `verify_geometry.py` | reads all evidence again without a solver, with its own loops, and damages a copy in 38 ways |
| `evidence/geometry/*.pos`, `*.log` | every surviving position, and every question with its answer |
| `summary.txt` | the output of `verify_geometry.py`, from which Table 4 of the paper is made |
| `smallgrid.py` | the small table of step lengths used in Appendix A |

```sh
cd short && python3 -B verify_geometry.py   # seconds; ends without an error if the total hash values agree
bash verify.sh short                        # from the root: everything again in a new directory, about 20 minutes
```

An earlier version of this computation had two errors, described in Section 7.2 of the paper. The evidence here was
computed from nothing with the corrected programs.
