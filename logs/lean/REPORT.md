# Lean checks

System: Darwin arm64

| Phase | Result | Seconds | Peak MiB | UTC start |
|---|---|---:|---:|---|
| clean | passed | 0 | 3 | 2026-12-27T04:18:37Z |
| sources | passed | 0 | 22 | 2026-12-27T04:18:37Z |
| scan | passed | 2 | 48 | 2026-12-27T04:18:37Z |
| prepare | passed | 82 | 715 | 2026-12-27T04:18:39Z |
| build | passed | 1077 | 3449 | 2026-12-27T04:20:01Z |
| axioms | passed | 47 | 3302 | 2026-12-27T04:37:59Z |
| comparator | passed | 811 | 3023 | 2026-12-27T04:38:46Z |
| kernel | passed | 843 | 2999 | 2026-12-27T04:52:17Z |
| nanoda | passed | 6752 | 3305 | 2026-12-27T05:09:19Z |
| controls | passed | 179 | 4122 | 2026-12-27T05:06:20Z |
| fresh | passed | 1342 | 2796 | 2026-12-27T04:38:46Z |

Every phase ran and passed.

```text
NO COMPILED FILES before anything is installed
LEAN SOURCES OK 726 ac22cd2bfe3f81d8af4940f706efff5701cc08c1e91bdec48ac554dad88fcf62
SCAN PASS 726 files, 188121 lines, 10 words excluded everywhere, 22 excluded outside comments with 6 exceptions, 32 planted words found
Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
MATHLIB CACHE files present before the download: 0
MATHLIB CACHE files after the download: 9117
PACKAGES PASS 9 revisions, 9135 compiled dependency modules
LEAN SOURCES OK 726 ac22cd2bfe3f81d8af4940f706efff5701cc08c1e91bdec48ac554dad88fcf62
Build completed successfully (7841 jobs).
COMPILED PASS 726 of 726 modules of this package, 728 object files, 0c8ed895024f7e9a45e7c0c8923e83f7836ebe70260c3ad1b63ace6ae7819fcb
Built=726, Replayed=0; dependencies compiled outside the Mathlib cache: 0
PACKAGES PASS 9 revisions, 9135 compiled dependency modules
STATEMENTS PASS equal to checks/Show.expected
INVENTORY 726 modules 19191 declarations 26 expected 47 excluded
THEOREMS 16098 of this package; 336 other declarations are used by none of them
CLOSURE Erdos272.Summary.small 28199 declarations, 9926 of this package, without premises
CLOSURE Erdos272.Summary.reduction 30906 declarations, 12078 of this package, WITH PREMISES
AXIOMS Erdos272.Summary.small Classical.choice,Quot.sound,propext
AXIOMS Erdos272.Summary.reduction Classical.choice,Quot.sound,propext
AXIOM AUDIT PASS 26 expected, 18855 of the package, 38715 in the closure, 1405043 references
COMPARATOR PASS 3 theorems, 2 altered statements rejected
INVENTORY 726 modules 19191 declarations 26 expected 47 excluded
THEOREMS 16098 of this package; 336 other declarations are used by none of them
REGENERATED 38715 TRUST 0 IMPORTS 0
REPLAY PASS 26 19191 38715
NANODA PASS 38715 declarations, 2 altered inputs rejected
LEAN SOURCES OK 726 ac22cd2bfe3f81d8af4940f706efff5701cc08c1e91bdec48ac554dad88fcf62
CONTROLS PASS 3 correct inputs accepted, 10 altered inputs rejected for the expected reason
FRESH PASS Explora.Conclusion
```

| Pinned package | Revision |
|---|---|
| mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| plausible | `054b228ce0ac61d767c6e71ba73a24728f191b72` |
| LeanSearchClient | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` |
| importGraph | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` |
| proofwidgets | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` |
| aesop | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` |
| Qq | `ff055a2fcc835935e0ae607339b455a5f5896b4b` |
| batteries | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` |
| Cli | `50810f72af7618bee62fe9800dc26e806c188703` |

```text
local run from a new copy of the package, no commit
system Darwin 27.2.0 arm64, processors 15, memory 24 GiB, other work running
UTC 2026-12-27T04:19:12Z
GitHub cache: not used
```
