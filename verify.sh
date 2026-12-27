#!/usr/bin/env bash
# Check this package. Run from any directory:
#
#   bash verify.sh STEP
#
#   integrity  every file agrees with SHA256SUMS (seconds)
#   quick      integrity, checker/ against the published version 1, exhaustive search for n <= 9,
#              all evidence of the short computation read again, the case list, the 41 damaged
#              replies, the figures of the paper against the logs, the two logs of the complete
#              replay against each other (about 3 minutes; needs rustc)
#   short      the short computation for n = 13..27 again from nothing, in a new directory
#              (about 20 minutes with 4 processes; needs a C++20 compiler)
#   recheck    the short part of recheck/, programs written from the text of the article (about 20
#              minutes; needs a C++17 compiler and rustc)
#   recheck-full  all of recheck/ (about 5 hours of processor time)
#   replay     the complete checker for every n, from nothing (about 3.5 hours; needs rustc)
#   lean       bash lean/verify.sh all (needs elan or Lean 4.36.0, and the network for Mathlib)
#
# Only the Python standard library is used, version 3.10 or later. Logs go to REPORTS
# (default ./reports). Nothing in the package is changed.
set -euo pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
REPORTS=${REPORTS:-$HERE/reports}
PYTHON=${PYTHON:-python3}
JOBS=${JOBS:-4}
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE PYTHONPATH
cd "$HERE"

integrity() { "$PYTHON" -B checks/integrity.py "$HERE"; }

quick() {
  local work
  work=$(mktemp -d)
  integrity
  "$PYTHON" -B checks/links.py "$HERE"
  "$PYTHON" -B protocol/compare_original.py
  "$PYTHON" -B checks/small.py
  (cd short && "$PYTHON" -B verify_geometry.py >"$work/summary.txt" 2>"$work/refused.txt")
  cmp "$work/summary.txt" short/summary.txt
  echo "PASS short evidence read again, $(grep -c REJECT "$work/refused.txt") damaged records refused"
  "$PYTHON" -B coverage/positions.py
  "$PYTHON" -B coverage/order.py
  "$PYTHON" -B paper/make_numbers.py --check
  "$PYTHON" -B checks/same_replay.py logs/replay.log logs/replay-2.log
  mkdir "$work/gates"
  "$PYTHON" -B protocol/test_gates.py checker "$work/gates" >"$work/gates.txt"
  tail -n 1 "$work/gates.txt"
  echo "QUICK PASS"
}

short() {
  local work
  work=$(mktemp -d)
  cp short/*.py short/*.cpp "$work/"
  "$PYTHON" -B "$work/run.py" --jobs "$JOBS"
  (cd "$work" && "$PYTHON" -B verify_geometry.py >summary.txt 2>refused.txt)
  cmp "$work/summary.txt" short/summary.txt
  echo "SHORT PASS the same positions, questions and answers, byte for byte"
}

recheck_part() {
  local folder last
  last=$(mktemp)
  "$PYTHON" -B recheck/run.py --jobs "$JOBS" ${1:+--full}
  for folder in "common/check.py" "endpoints/check.py${1:+ --full}" "typeu/check.py" "typet/check.py" "commonpair/check.py${1:+ --all}" "typel/check.py${1:+ --all}" \
    "replies/check_color.py" ${1:+"typet/check.py --all centre"}; do
    echo "== recheck/$folder"
    # shellcheck disable=SC2086
    "$PYTHON" -B recheck/$folder | tee "$last"
    tail -n 1 "$last" | grep -q '^PASS '
  done
  echo "RECHECK STEP PASS"
}

recheck() { recheck_part ""; }

recheck-full() { recheck_part full; }

replay() {
  local work
  work=$(mktemp -d)
  cp -R checker "$work/"
  (cd "$work/checker" && "$PYTHON" -I -B -S verify.py --jobs "$JOBS")
}

step=${1:-}
case "$step" in
integrity | quick | short | recheck | recheck-full | replay)
  mkdir -p "$REPORTS"
  { date -u +%Y-%m-%dT%H:%M:%SZ; uname -srm; "$PYTHON" --version; } >"$REPORTS/$step.log"
  start=$SECONDS
  "$step" 2>&1 | tee -a "$REPORTS/$step.log"
  echo "STEP $step passed in $((SECONDS - start)) s" | tee -a "$REPORTS/$step.log"
  ;;
lean) exec bash lean/verify.sh all ;;
*)
  sed -n '2,/^set -euo/p' "$HERE/verify.sh" | sed '$d; s/^# \{0,1\}//'
  exit 2
  ;;
esac
