# Small checks

| File | Purpose |
|---|---|
| `small.py` | exhaustive search for the maximum for n ≤ 9, and the construction with B(n) sets for n ≤ 25 |
| `integrity.py` | compares every file of the package with `SHA256SUMS` |
| `same_replay.py` | compares two logs of the complete replay stage by stage, without times and messages of the linker |
| `links.py` | every relative link of the documents leads to a file |
| `statement/cross.sh`, `statement/Dump.lean` | compile the unchanged file of Formal Conjectures with its own library and compare its definitions and statement with ours as elaborated terms |

`cross.sh` needs a compiled checkout of Formal Conjectures and the compiled project `lean/`. The files in
`statement/upstream` are those of commit `5f2098d5aa4410777edbbc2d49b5b8671eec7835`. The recorded run, [logs/statement.log](../logs/statement.log),
used the library compiled at the earlier commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`; the log says what differs.

```sh
FC=path/to/formal-conjectures
bash checks/statement/cross.sh "$(cd "$FC" && lake env printenv LEAN_PATH)" "$(cd lean && lake env printenv LEAN_PATH)"
```
