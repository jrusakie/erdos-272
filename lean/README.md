# The Lean part

Lean 4.36.0 and Mathlib `v4.36.0`. 726 modules of this package. The only axioms are `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry`, no `native_decide` and no added axiom.

**Not formalised:** the upper bound for 21 ≤ n ≤ 299. For these n the project proves that the bound
follows from 18 explicit statements of O'Keefe's article. The statements themselves are hypotheses.

## What to read

| File | Content |
|---|---|
| [checks/Challenge.lean](checks/Challenge.lean) | the question and the three main results without hypotheses, in 50 lines. A separate program compares it with the package |
| [Solution/Problem.lean](Solution/Problem.lean) | the definitions of Formal Conjectures and the value B(n) |
| [Explora/PlanoEnunciados.lean](Explora/PlanoEnunciados.lean) | the vocabulary of the case distinction: strict family, types U, T, L, thresholds r and s, tables |
| [Explora/PlanoArbol.lean](Explora/PlanoArbol.lean) | `structure Pendiente`, the 18 premises, and the theorem `cierre` that derives 21 ≤ n ≤ 299 from them |
| [Explora/Conclusion.lean](Explora/Conclusion.lean) | the summary theorems. It imports every module |
| [checks/Show.expected](checks/Show.expected) | types and axioms of the main declarations as Lean prints them |

## Main declarations

All names are in the namespace `Erdos272`.

| Declaration | Content | Hypotheses |
|---|---|---|
| `lower_bound` | t(n) ≥ B(n) for n ≥ 1 | none |
| `Summary.small` | t(n) = B(n) for 1 ≤ n ≤ 12 | none |
| `exact_8000` | t(n) = B(n) for n ≥ 8000 | none |
| `centered_upper` | at most B(n) sets if one element is common to all | none |
| `two_members_upper` | at most B(n) sets if two of them have two elements | none |
| `Plano.cierre` | t(n) = B(n) for 21 ≤ n ≤ 299 | the 18 premises |
| `Summary.reduction` | t(n) = B(n) for all n ≥ 1 | the 18 premises, and the equality for n ≤ 20 and n ≥ 300, which S. Jain has proved in Lean |

Table 6 of the paper lists further lemmas of the article that are proved here.

## Names

Part of the project has Spanish names. In file names and namespaces: *Plano* plan of the cases, *Cert*
certificates, *Enlace* links, *Raiz* root inequality, *Reja* grid, *Reserva* reserve. The fields of
`Pendiente` are translated in Table 2 of the paper. Docstrings are in English or Spanish.

## Checking

```sh
bash lean/verify.sh            # list of the phases
bash lean/verify.sh offline    # hashes and text search, seconds, needs only Python
bash lean/verify.sh all        # everything, from a copy without compiled files
```

| Phase | What it shows |
|---|---|
| `clean`, `sources`, `scan` | no compiled file is present; the 726 sources have the recorded hash; no unfinished proof or trust shortcut in the text |
| `prepare`, `build` | the dependencies are at the pinned commits. Mathlib comes compiled from its official cache. Every module of this package is compiled from source: 726 built, 0 replayed |
| `axioms` | statements and axioms of the main theorems, and the axioms of every theorem of the package. Only `Plano.cierre`, `Plano.tramo_exacto` and `Summary.reduction` use the premises |
| `comparator` | `lake comparator`: the package proves exactly the statements of `Challenge.lean`. Lean's kernel and Nanoda accept the proofs. A changed statement and a changed definition are rejected |
| `kernel` | the closure of all theorems again, in Lean's kernel at trust level 0, from an empty environment |
| `nanoda` | the same closure in Nanoda, a kernel written by others in Rust |
| `controls` | altered copies: removed theorem, weaker statement, missing premises, unfinished proof, added axiom, ill-typed term, changed source, empty and cut logs. Each must fail for the expected reason |
| `fresh` | `leanchecker -v --fresh Explora.Conclusion`, one process, everything including Mathlib from an empty environment |

Each phase writes its log, time and memory to `lean/reports`. `all` ends with `REPORT.md` and `report.json`.
The statement is compared with the original file of Formal Conjectures by
[checks/statement/cross.sh](../checks/statement/cross.sh). The results are in `REPRODUCIBILITY.md` of the complete package.

These checks are about the Lean theorems with their hypotheses. They say nothing about the truth of the 18 premises.

## Licence

`Solution/AP.lean`, `Solution/Problem.lean` and `checks/Challenge.lean` contain definitions of Formal
Conjectures, Apache 2.0, [LICENSE-FC](LICENSE-FC). For the rest see [NOTICE](../NOTICE).
