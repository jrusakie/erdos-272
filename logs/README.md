# Logs

| File | Run |
|---|---|
| `replay.log` | complete replay of the checker, 25 December 2026, macOS on arm64. The numbers of Section 6 of the paper come from it |
| `replay-2.log` | the same again from this package, 27 December 2026. `checks/same_replay.py` compares both |
| `lean/` | all phases of `lean/verify.sh`, 27 December 2026, macOS on arm64. The numbers of Section 9.3 of the paper come from it |
| `linux/replay.log` | complete replay of the checker on Ubuntu 24.04, arm64, in a virtual machine, 27 December 2026. `checks/same_replay.py` finds the same lines as in `replay.log` |
| `linux/lean/` | the phases of `lean/` on the same system, from a copy without compiled files |
| `linux/quick.log`, `linux/short.log` | `verify.sh quick` and `verify.sh short` on the same system |
| `linux/recheck-1.log`, `linux/recheck-2.log` | `verify.sh recheck` on the same system. The first run stopped at `commonpair`, where a header was missing. The second log has the three parts from there on after the correction |
| `statement.log` | comparison of the formal statement with Formal Conjectures |

Folder names of the virtual machine are shortened to `~`. REPRODUCIBILITY.md lists the runs with their times.
