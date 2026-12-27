# Erdős problem 272: a verification of O'Keefe's theorem

**Juan Rusakiewicz Serna** · Independent Researcher, Spain · ORCID [0009-0005-3830-8689](https://orcid.org/0009-0005-3830-8689) · [juan@rusakiewicz.com](mailto:juan@rusakiewicz.com)

*Edition 1.0, 27 December 2026. For review. No human mathematician has reviewed this verification.*

Problem 272 asks for the largest number t(n) of different subsets of {1, …, n} such that any two of them meet in a nonempty arithmetic progression. In December 2026 **Devin O'Keefe** gave a computer-assisted proof ([doi:10.5281/zenodo.25211062](https://doi.org/10.5281/zenodo.25211062)) that for every n ≥ 1

> **t(n) = B(n) = n(n−1)/2 + ⌈n/4⌉.**

**The theorem and its proof are his.** This repository is an independent verification. It concentrates on 21 ≤ n ≤ 299, the only orders where the upper bound has no formal proof.

## What this adds

[Erdős Problem a Day](https://erdosproblemaday.com/problem/272) says in its [review of S. Jain's work](https://erdosproblemaday.com/submission/nqtzk4) what would settle these orders: a completed and logged replay that others can repeat, with a short written argument why its cases are exhaustive, or a Lean proof. This repository gives the first, for O'Keefe's proof.

| Asked for | Here |
|---|---|
| Completed, logged replay | [logs/replay.log](logs/replay.log): all 13 stages, all n, every input hashed before and after. [Repeated](logs/replay-2.log) two days later, and [on Linux](logs/linux/replay.log), with the same output. Command: `bash verify.sh replay` |
| No worker reply lost | The review of Plasma AI (22 December 2026) left one point open: at two places a reply cut short would not have been noticed. [protocol/](protocol/README.md) closes both, and 41 damaged replies are refused |
| Why the cases are exhaustive | [COVERAGE.md](COVERAGE.md), one page. The case split is also a **Lean theorem**: `Erdos272.Plano.cierre` derives all of 21 ≤ n ≤ 299 from 18 explicit statements |
| Independent reproduction of the bounds | [short/](short/README.md): another computation for the two steps at 13 ≤ n ≤ 27 affected by that point. [recheck/](recheck/README.md): programs written from the text, not from the code |

**What is not claimed.** The upper bound for 21 ≤ n ≤ 299 is *not* formalised. The 18 statements are hypotheses of the Lean theorem. Their evidence is O'Keefe's written proof, the replay, a second reading and partial recomputation. [CLAIMS.md](CLAIMS.md) says for each claim what supports it.

## Five minutes

1. **The question.** Page 1 of [paper/272.pdf](paper/272.pdf), then [lean/checks/Challenge.lean](lean/checks/Challenge.lean): the four definitions and three theorems without hypotheses, in fifty lines.
2. **Which argument covers which n.** Table 1 of the paper.
3. **Why no case is missing.** [COVERAGE.md](COVERAGE.md), or Theorem 4.4 of the paper with its proof.
4. **What has to be believed.** Table 2 of the paper: the 18 statements, with the place of each proof in O'Keefe's article. In Lean: `structure Pendiente` in [PlanoArbol.lean](lean/Explora/PlanoArbol.lean).
5. **A check by hand.** For n = 5 Section 3.1 lists 12 sets. `python3 checks/small.py` finds by exhaustive search that 12 is the maximum, and does the same for all n ≤ 9.

## Commands

```sh
bash verify.sh quick     # about 3 minutes: all stored evidence read again, 41 damaged replies refused
bash verify.sh recheck   # about 20 minutes: the short part of the programs written from the text
bash verify.sh replay    # about 1.5 hours with four processors: the complete checker from nothing
bash lean/verify.sh all  # about 3 hours: every Lean module compiled from source, two kernels, controls
```

Python 3.10 or later without packages. Rust for the first three, a C++ compiler for the second, Lean 4.36.0 for the last. [REPRODUCIBILITY.md](REPRODUCIBILITY.md) lists versions, times, hash values and what was run.

## Contents

| Path | Content |
|---|---|
| [paper/272.pdf](paper/272.pdf) | the paper, with sources |
| [COVERAGE.md](COVERAGE.md), [coverage/](coverage/) | the case list and the programs that compare it with the loops of the checker |
| [checker/](checker/README.md) | O'Keefe's supplement, version 1, with six files changed and two added |
| [protocol/](protocol/README.md) | the exact difference, the reasons and the tests |
| [short/](short/README.md) | the other computation for 13 ≤ n ≤ 27, with all evidence |
| [recheck/](recheck/README.md) | recomputation from the text |
| [review/](review/README.md) | notes of the first reading, section by section |
| [lean/](lean/README.md) | the Lean 4 project, 726 modules |
| [logs/](logs/README.md) | the logs of all runs, on macOS and on Linux |
| [statement/](statement/) | the unchanged statement of Formal Conjectures |

## Earlier results used

| Range | Author | What | How it is used |
|---|---|---|---|
| all n, lower bound | T. Szabó, 1999 | the construction with B(n) sets | proved again in Lean |
| families with a common point | Z. Yang, 2026 | at most B(n) sets | proved again in Lean |
| n ≤ 20 and n ≥ 300 | S. Jain, December 2026 | a Lean proof, audited by Erdős Problem a Day on 16 December | cited, not redistributed (no licence). It is an explicit hypothesis of `Summary.reduction` |
| all n | D. O'Keefe, December 2026 | the theorem | the subject of this verification |
| n large | Li Xiang; P. Wu (n ≥ 4000); J. Bie (n ≥ 820) | other proofs for large n | cited only |

## Authorship and AI

The proof and the original checker are by Devin O'Keefe, who states that AI systems took part. What is new here was made by OpenAI Codex and by Claude (Anthropic) at the request and under the direction of Juan Rusakiewicz Serna. Section 11 of the paper says who did what. The readers of the second reading belong to one family of models, which is a limitation.

Licences: [LICENSE](LICENSE), [NOTICE](NOTICE). Citation: [CITATION.cff](CITATION.cff). Please cite O'Keefe for the theorem.
