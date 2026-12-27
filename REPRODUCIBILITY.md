# Reproducibility

What was run, with which versions, and how to run it again. Edition 1.0, 27 December 2026.

## Three commands

From a new copy of the package:

```sh
python3 checks/integrity.py .   # every file against SHA256SUMS, one second
bash verify.sh replay           # the complete checker from nothing, four stages at a time, 1.4 hours (JOBS=1: 3.5 hours)
bash lean/verify.sh all         # every Lean module from source and all checks, about 3 hours
```

The parts of the second and third step can be run alone. `bash verify.sh` and `bash lean/verify.sh` list them. Nothing in the
package is changed. Logs go to `reports/` and `lean/reports/`.

| Needed | For | Tested with |
|---|---|---|
| Python 3.10 or later, no packages | everything | 3.12.16, 3.12.3 |
| `rustc` | the checker, `quick`, `recheck`, `replay` | 1.100.1 |
| a C++20 compiler | `short`, `recheck` | Apple clang 21.0.0, g++ 13.3.0 |
| `elan`, or Lean 4.36.0 in the path, and the network | `lean/` | 4.36.0 |
| about 12 GB of disk and 8 GB of memory | `lean/` | Mathlib cache and exports included |

## Runs

| Run | System | Content | Result | Time |
|---|---|---|---|---|
| Complete replay, 25 December 2026, [logs/replay.log](logs/replay.log) | macOS, arm64 | all 13 stages, one at a time, input files hashed before and after | passed | 12,494 s |
| Complete replay, 27 December 2026, from this package, [logs/replay-2.log](logs/replay-2.log) | the same machine | all 13 stages, two at a time. Without times and messages of the linker the log is the same as the first, line by line within each stage (`checks/same_replay.py`) | passed | 9,388 s |
| Complete replay, 27 December 2026, [logs/linux/replay.log](logs/linux/replay.log) | Ubuntu 24.04, arm64, virtual machine with 4 processors and 8 GB | all 13 stages, four at a time. The same comparison with the first log finds the same lines in every stage | passed | 4,914 s |
| Lean, all eleven phases of `lean/verify.sh`, 27 December 2026, [logs/lean/REPORT.md](logs/lean/REPORT.md) | macOS, arm64, a copy without compiled files | `Built=726, Replayed=0`, both kernels, comparator, altered inputs | passed | 11,136 s in all; some phases ran side by side |
| Lean, the same, 27 December 2026, [logs/linux/lean/REPORT.md](logs/linux/lean/REPORT.md) | the same virtual machine | the same. The 728 compiled files have the same hash value as on macOS | passed | 9,858 s in all, 2 hours with Nanoda beside the others |
| `verify.sh quick`, `short` and `recheck`, 27 December 2026, [logs/linux](logs/README.md) | the same virtual machine, g++ 13.3.0 | the evidence of `short` came out byte for byte the same | passed, see the note | 86 s, 19 min, 35 min |
| Workflow [verify.yml](.github/workflows/verify.yml) on GitHub | Ubuntu 24.04, x86-64 | all of the above | started after this text was closed; the result is on the [Actions page](https://github.com/jrusakie/erdos-272/actions) | |

Note on Linux. Three errors of ours showed up only there, and all are corrected. A program of `recheck/typel` stopped because Ubuntu has a Python module
with the same name as a folder of the checker. A program of `recheck/commonpair` lacked a header that g++ needs. The first build of the Lean modules ran out of
memory, because the allocator of glibc did not reuse the memory of large integers; `lean/verify.sh` now sets `MALLOC_ARENA_MAX=1`. The parts of
`recheck` were therefore run in several pieces: each passed after the last change to its programs.

The folder `checker/` is byte for byte the one of the replay of 25 December. Its inventory has the SHA-256 value
`3f29f3d8aef21b076dbe670ca5efa36014289d0b3d437c7185227f2546e9d24d`, which is the second line of the log and the hash of `checker/SHA256SUMS`.

## Lean

The checks are kept apart because they show different things. Times are in [logs/lean/REPORT.md](logs/lean/REPORT.md).

| Level | Check | Shows | Does not show |
|---|---|---|---|
| 1 | build from source, axioms of every theorem, replay of the closure at trust level 0 | the 726 modules compile, the kernel accepts all declarations they use, only the three usual axioms occur | nothing about a second kernel |
| 2 | `leanchecker -v --fresh Explora.Conclusion` | the official kernel accepts everything including Mathlib, from an empty environment | that another implementation agrees |
| 3 | Nanoda on the export, `lake comparator`, comparison with Formal Conjectures, altered copies | a second kernel agrees, the statements are those of a file one can read, and the checks do notice errors | that the statements answer the question. That needs a reader |

**Caches.** Mathlib and its dependencies come compiled from the official Mathlib cache (`lake exe cache get`). No module of this package comes
from a cache: the build is refused if `lean/.lake/build` exists, and the log is read to see that all 726 modules were built and none
replayed. The workflow neither restores nor saves a GitHub cache. `leanchecker --fresh` and the export to Nanoda check the parts of Mathlib that are used again.

**Pinned versions** ([lake-manifest.json](lean/lake-manifest.json)), compared with the revision of each checkout by the phases `prepare` and `build`:

| Package | Commit |
|---|---|
| Lean 4.36.0 | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib v4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| batteries | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| aesop | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| Qq | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| plausible | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| LeanSearchClient | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| importGraph | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| ProofWidgets | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| Cli | `50810f72af7618bee62fe9800dc26e806c188703` |
| Formal Conjectures, `statement/upstream` | `5f2098d5aa4410777edbbc2d49b5b8671eec7835` |
| Formal Conjectures, library compiled for `cross.sh` | `e67fd72ee1f47cc0f1056536be90f642ba124d55`, an ancestor. See [logs/statement.log](logs/statement.log) |

## Hash values

| What | SHA-256 |
|---|---|
| Lean sources, 726 modules, in the form of `lean/checks/inventory.py` | `ac22cd2bfe3f81d8af4940f706efff5701cc08c1e91bdec48ac554dad88fcf62` |
| `checker/SHA256SUMS` | `3f29f3d8aef21b076dbe670ca5efa36014289d0b3d437c7185227f2546e9d24d` |
| `Erdos272-verification-v1.zip`, the published supplement | `abb74537b0e17b90f908a68cc26530ef8621917a0dea516f93a1ab4abf3c0f1d` |
| `statement/upstream/272.lean` | `0cb0ce577a44238bf48789de396bba72ce5ffedef6a3572a4a233561a3596418` |
| `paper/272.pdf` | `ca3e0fb08cb77256f19e7cb16b064f35f98a908e29b089eba87a00e7640ff3ea` |

`SHA256SUMS` lists every file of the package except itself.

## Altered inputs

A check that accepts everything is worthless. Each of the following must be refused, and for the expected reason.

| Where | Altered inputs |
|---|---|
| `lean/verify.sh controls`, `comparator` | removed theorem, weaker statement, reduction without its premises, changed definition, unfinished proof, added axiom, ill-typed term of P → Q in both kernels, changed source file, empty log, cut log |
| `protocol/test_gates.py` | 41 replies of the worker programs: empty, cut, with a line missing, repeated or changed, with a shorter range |
| `short/verify_geometry.py` | 38 records with a changed position, question, count or answer |
| `checks/integrity.py` | wrong hash, missing file, additional file |

## What was not run

- The workflow on GitHub, before this text was closed. Its runs are on the [Actions page](https://github.com/jrusakie/erdos-272/actions). It starts only by hand. With an empty `target_ref` it checks the commit it is started on, otherwise the commit given there.
- Anything of ours on x86-64, except in that workflow.
- The Lean package of S. Jain for n ≤ 20 and n ≥ 300. It is cited with the audit of Erdős Problem a Day.
