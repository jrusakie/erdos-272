# The changed protocol of the checker

`checker/` is the computational supplement of D. O'Keefe, version 1 (Zenodo 25211062, archive
`Erdos272-verification-v1.zip`), with six files changed and two added. The mathematics is his. The
change concerns only how the Python programs read the replies of the Rust programs. It closes the
point that the review of Plasma AI (22 December 2026) left open: a reply cut short with a successful
exit status could have passed unnoticed at two places.

| File here | Content |
|---|---|
| `protocol.diff` | the complete difference from version 1 |
| `SHA256SUMS.v1` | the inventory inside the published archive |
| `compare_original.py` | undoes the difference in memory and compares every file with that inventory |
| `prepare.py` | applies the change to the published archive, after checking its SHA-256 value |
| `gates.py`, `receipts.json` | the two added files, also in `checker/check/common/` |
| `test_gates.py`, `mutations.log` | runs the real workers, damages their replies in 41 ways and requires 41 refusals |
| `catalogue.cpp`, `audit_catalogue.py`, `domains.py`, `catalogue.log` | a separate enumeration of the catalogues, from which `receipts.json` comes |

## Commands

From the root of the package. Python 3.10 or later without packages. The first needs nothing else, the
second needs `rustc`.

```sh
python3 -B protocol/compare_original.py
python3 -B protocol/test_gates.py checker "$(mktemp -d)"
```

The first takes about a second. It ends with a line that begins `PASS` and says how many files of
version 1 are identical. In four of the changed files the original line ends are CRLF and ours are LF;
the program says which. The second takes about a minute and ends with
`PASS actual positive and adversarial worker checks`.

`audit_catalogue.py` needs the published archive, which is not included here because `checker/` already
contains all its files. It is on Zenodo under the DOI above.
