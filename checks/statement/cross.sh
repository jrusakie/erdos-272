#!/bin/bash
# Compare the definitions of the problem in Formal Conjectures with those of this package, as elaborated terms.
#
# usage: bash checks/statement/cross.sh FC_LEAN_PATH OUR_LEAN_PATH
#   FC_LEAN_PATH   LEAN_PATH of a compiled Formal Conjectures (`lake env printenv LEAN_PATH` in its directory)
#   OUR_LEAN_PATH  LEAN_PATH of the compiled project lean/ of this package
# The two unchanged upstream files in statement/upstream are compiled here from source.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; root="$here/../.."; work="$(mktemp -d)"
finish() { [ "$1" = 0 ] || { echo "FAIL exit $1. Output of Lean:"; grep -h -A 3 -i error "$work"/*.txt "$work"/fc/note.txt || true; } >&2; rm -rf "${work:?}"; }
trap 'finish $?' EXIT
LEAN="${LEAN:-lean}"; cd "$work"; mkdir fc ap our
cp "$here/Dump.lean" fc/; cp "$here/Dump.lean" ap/; cp "$here/Dump.lean" our/
cp "$root/statement/upstream/272.lean" fc/Official.lean
cp "$root/statement/upstream/AP-Basic.lean" ap/ApBasic.lean
AP='`Set.IsAPOfLengthWith, `Set.IsAPOfLength'; FAM='`Erdos272.IsArithInterSet, `Erdos272.maxArithInterCard'
printf 'import Dump\nimport Official\nrun_cmd Lean.Elab.Command.liftCoreM <| dump [%s, %s]\nrun_cmd Lean.Elab.Command.liftCoreM <| dump [`Erdos272.erdos_272]\n' "$AP" "$FAM" > fc/Show.lean
printf 'import Dump\nimport ApBasic\nrun_cmd Lean.Elab.Command.liftCoreM <| dump [%s]\n' "$AP" > ap/Show.lean
cat > our/Show.lean <<'LEAN'
import Dump
import Explora.Conclusion
/-- The statement of the upstream theorem, with `answer` as defined in this package. -/
def Target : Prop := ∀ N ≥ 1, Erdos272.maxArithInterCard N = Erdos272.erdos_272.answer N
/-- `Summary.reduction` proves it from its two hypotheses. -/
theorem reduction_proves_target
    (outer : ∀ n, 1 ≤ n ∧ n ≤ 20 ∨ 300 ≤ n → Erdos272.maxArithInterCard n = Erdos272.erdos_272.answer n)
    (P : Erdos272.Plano.Pendiente) : Target := Erdos272.Summary.reduction outer P
LEAN
printf 'run_cmd Lean.Elab.Command.liftCoreM <| dump [%s, %s]\nrun_cmd Lean.Elab.Command.liftCoreM <| dump [`Target]\n' "$AP" "$FAM" >> our/Show.lean
(cd fc;  export LEAN_PATH="$work/fc:$1";  "$LEAN" -o Dump.olean Dump.lean; "$LEAN" -o Official.olean Official.lean > note.txt 2>&1; "$LEAN" Show.lean > "$work/fc.txt")
(cd ap;  export LEAN_PATH="$work/ap:$2";  "$LEAN" -o Dump.olean Dump.lean; "$LEAN" -o ApBasic.olean ApBasic.lean; "$LEAN" Show.lean > "$work/ap.txt")
(cd our; export LEAN_PATH="$work/our:$2"; "$LEAN" -o Dump.olean Dump.lean; "$LEAN" Show.lean > "$work/our.txt")
if grep -q ERROR "$work"/*.txt; then echo "open term"; exit 1; fi
defs() { grep -E '^(Set|Erdos272)\.[A-Za-z]+ ' "$1"; }
defs fc.txt > a; defs our.txt > b; head -4 a > c; cp ap.txt d
[ "$(wc -l < a)" -eq 8 ]; cmp a b; cmp c d
# the type of the upstream theorem is the value of Target
sed -n 's/^Erdos272.erdos_272 \[\] : //p' fc.txt > t1; sed -n 's/^Target := //p' our.txt > t2; [ -s t1 ]; cmp t1 t2
shasum -a 256 a t1 | sed 's/ a$/ definitions/; s/ t1$/ statement/'
echo "PASS the four definitions and the statement agree as elaborated terms"
