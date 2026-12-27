#!/usr/bin/env bash
# Check the Lean part of this package. Run from any directory:
#
#   bash lean/verify.sh PHASE
#
# Phases, in order. Each may be run alone once the earlier ones it needs have passed.
#
#   clean        no compiled file is present
#   sources      hashes of the sources: LEAN SOURCES OK <modules> <sha256>
#   scan         search for unfinished proofs and trust shortcuts
#   prepare      Lean version, pinned dependencies, official Mathlib cache
#   build        lake build, with every module of the package really compiled
#   axioms       types of the main theorems, axioms of every theorem, use of the premises
#   comparator   `lake comparator` between checks/Challenge.lean and the package (two kernels)
#   kernel       replay of the closure of every theorem at trust level 0, with altered copies
#   nanoda       export of the same closure and check with Nanoda, with altered inputs
#   controls     altered copies of the package that the checks above must reject
#   fresh        leanchecker --fresh on Explora.Conclusion, which imports every module
#   summary      table of the phases run, in REPORTS/REPORT.md
#
#   offline      clean, sources, scan
#   all          every phase, stopping at the first failure
#
# Logs go to LEAN_REPORTS (default lean/reports) and large temporary files to LEAN_SCRATCH
# (default lean/scratch). The script never deletes a build. It refuses to start from one.
# The lean, lake, leanchecker, leanexport and nanoda_bin of the pinned toolchain are used.
set -euo pipefail

HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
REPORTS=${LEAN_REPORTS:-$HERE/reports}
SCRATCH=${LEAN_SCRATCH:-$HERE/scratch}
PYTHON=${PYTHON:-python3}
LEAN_VERSION=4.36.0
LEAN_COMMIT=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
ROOT=Explora.Conclusion
LIB=$HERE/.lake/build/lib/lean
PACKAGES=$HERE/.lake/packages

# Nothing inherited may redirect Lean, Lake, Git or the caches.
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_CC ELAN_TOOLCHAIN LAKE_HOME LAKE_PKG_URL_MAP LAKE_CONFIG \
  LAKE_CACHE_SERVICE LAKE_CACHE_KEY LAKE_CACHE_ARTIFACT_ENDPOINT LAKE_CACHE_REVISION_ENDPOINT \
  MATHLIB_CACHE_GET_URL MATHLIB_CACHE_BASE_URL MATHLIB_CACHE_FROM MATHLIB_CACHE_REPO_SCOPE \
  GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE
export LEAN_ABORT_ON_PANIC=1 LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}" MATHLIB_NO_CACHE_ON_UPDATE=1 \
  LAKE_NO_CACHE=true LAKE_ARTIFACT_CACHE=false GIT_TERMINAL_PROMPT=0 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C.UTF-8
if [ "$(uname -s)" = Darwin ]; then export LC_ALL=en_US.UTF-8; fi
# With several arenas the allocator of Linux (glibc) does not reuse the memory of large integers. One module
# (Explora/CertB38x2) then needs more than 7 GB instead of 0.7. Without effect on macOS.
export MALLOC_ARENA_MAX=1

die() {
  echo "FAIL $*" >&2
  exit 1
}

sha() { "$PYTHON" -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$1"; }

# must_fail CODE TEXT COMMAND...  The command must end with CODE and print TEXT.
must_fail() {
  local code=$1 text=$2 status=0 output
  shift 2
  output=$("$@" 2>&1) || status=$?
  if [ "$status" != "$code" ] || [[ "$output" != *"$text"* ]]; then
    printf '%s\n' "$output" | tail -n 20 >&2
    die "expected exit $code and '$text', got exit $status from: $*"
  fi
  echo "REJECTED as expected, exit $status: $text"
}

# Make an empty directory in SCRATCH. Only directories made by this script are replaced.
new_dir() {
  if [ -e "$SCRATCH/$1" ]; then rm -rf -- "${SCRATCH:?}/${1:?}"; fi
  mkdir -p "$SCRATCH/$1"
}

need_build() {
  [ -f "$LIB/Explora/Conclusion.olean" ] || die "run the phases prepare and build first"
  cd "$HERE"
}

# LEAN_PATH of the package without its own library, so that a copy can be used instead.
dependency_path() {
  local all entry out=''
  all=$(cd "$HERE" && lake env printenv LEAN_PATH)
  while IFS= read -r entry; do
    case "$entry" in
    "$LIB" | ./.lake/build/lib/lean | .lake/build/lib/lean | '') ;;
    /*) out=${out:+$out:}$entry ;;
    *) out=${out:+$out:}$HERE/${entry#./} ;;
    esac
  done <<<"${all//:/$'\n'}"
  [[ "$out" == *mathlib* ]] || die "no Mathlib in LEAN_PATH"
  echo "$out"
}

phase_clean() {
  local found
  found=$(find "$HERE" \( -path "$REPORTS" -o -path "$SCRATCH" \) -prune -o \
    \( -name .lake -o -name build -o -name '*.olean*' -o -name '*.ilean' -o -name '*.ir' -o -name '*.ir.sig' \
    -o -name '*.trace' -o -name '*.o' -o -name '*.a' -o -name '*.so' -o -name '*.dylib' \) -print -prune)
  if [ -n "$found" ]; then
    printf '%s\n' "$found" >&2
    die "compiled files are present. Use a new copy of the package. This script does not delete them"
  fi
  echo "NO COMPILED FILES before anything is installed"
}

phase_sources() { "$PYTHON" -B "$HERE/checks/inventory.py" "$HERE"; }

phase_scan() { "$PYTHON" -B "$HERE/checks/scan.py" "$HERE"; }

phase_prepare() {
  cd "$HERE"
  [ ! -e "$HERE/.lake/build" ] || die "the package is already compiled. This phase needs a new copy"
  local version prefix tool cache
  version=$(lean --version)
  echo "$version"
  lake --version
  [[ "$version" == *"version $LEAN_VERSION,"* && "$version" == *"$LEAN_COMMIT"* ]] || die "another Lean version"
  prefix=$(lean --print-prefix)
  for tool in lean lake leanchecker leanexport nanoda_bin; do
    [ -x "$prefix/bin/$tool" ] || die "the toolchain has no $tool"
    echo "TOOL $tool $(sha "$prefix/bin/$tool")"
  done
  cache=${MATHLIB_CACHE_DIR:-$SCRATCH/mathlib-cache}
  mkdir -p "$cache"
  export MATHLIB_CACHE_DIR=$cache
  echo "MATHLIB CACHE files present before the download: $(find "$cache" -name '*.ltar' | wc -l | tr -d ' ')"
  lake exe cache get
  echo "MATHLIB CACHE files after the download: $(find "$cache" -name '*.ltar' | wc -l | tr -d ' ')"
  # The files are unpacked. The archives of this run are not needed again.
  if [ "$cache" = "$SCRATCH/mathlib-cache" ]; then new_dir mathlib-cache; fi
  "$PYTHON" -B checks/packages.py .
  "$PYTHON" -B checks/inventory.py .
  [ ! -e "$HERE/.lake/build" ] || die "the package is already compiled"
  echo "PREPARE PASS"
}

phase_build() {
  cd "$HERE"
  [ -d "$PACKAGES/mathlib/.lake/build" ] || die "run the phase prepare first"
  [ ! -e "$HERE/.lake/build" ] || die "the package is already compiled. This phase needs a new copy"
  LEAN_NUM_THREADS=${BUILD_THREADS:-$LEAN_NUM_THREADS} lake --no-ansi build 2>&1 | tee "$SCRATCH/build.txt"
  "$PYTHON" -B checks/packages.py . --built "$SCRATCH/build.txt"
  # Nothing is left to compile.
  lake --no-ansi --no-build build >"$SCRATCH/closed.txt" 2>&1 || die "lake build is not complete"
  tail -n 1 "$SCRATCH/closed.txt"
  "$PYTHON" -B checks/packages.py .
  echo "BUILD PASS"
}

phase_axioms() {
  need_build
  local work=$SCRATCH/graph
  new_dir graph
  lake env lean checks/Show.lean | tee "$work/Show.txt"
  diff checks/Show.expected "$work/Show.txt" || die "the printed statements or axioms changed"
  echo "STATEMENTS PASS equal to checks/Show.expected"
  lake env lean --run checks/Audit.lean graph checks "$work"
  "$PYTHON" -B checks/audit.py graph checks "$work" "$REPORTS"
}

# lean_file DIR LEAN_PATH FILE  Compile DIR/src/FILE outside the package.
lean_file() {
  local dir=$1 path=$2 file=$3
  mkdir -p "$dir/lib/$(dirname "$file")"
  (cd "$dir/src" && LEAN_PATH=$path lean -j1 -DautoImplicit=false -o "$dir/lib/${file%.lean}.olean" "$file")
}

# The constants that `lake comparator` of Lean 4.36.0 reads from each export.
comparator_targets() {
  "$PYTHON" -c 'import json, sys
c = json.load(open(sys.argv[1], encoding="utf-8"))
nat = "add sub mul pow gcd div mod beq ble land lor xor shiftLeft shiftRight"
names = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] + c["theorem_names"] + c["permitted_axioms"]
names += ["Nat." + n for n in nat.split()]
names += "String.ofList Char.ofNat List eagerReduce Nat String String.mk Char".split()
names += "optParam autoParam semiOutParam outParam".split()
print("\n".join(names + c["definition_names"]))' "$HERE/checks/comparator.json"
}

phase_comparator() {
  need_build
  local work=$SCRATCH/comparator deps names targets=() name change message dir
  new_dir comparator
  deps=$(dependency_path)
  names=$(comparator_targets)
  while IFS= read -r name; do targets+=("$name"); done <<<"$names"
  mkdir -p "$work/src"
  cp checks/Challenge.lean "$work/src/"
  lean_file "$work" "$deps" Challenge.lean
  LEAN_PATH=$work/lib:$deps leanexport Challenge -- "${targets[@]}" >"$work/challenge.ndjson"
  lake env leanexport "$ROOT" -- "${targets[@]}" >"$work/solution.ndjson"
  # The pinned exporter has just written both files here, so no foreign build has to be
  # confined. The sandbox of this command needs Linux and bubblewrap.
  lake comparator --config checks/comparator.json --inadvisably-no-sandbox \
    --challenge-from-export "$work/challenge.ndjson" --solution-from-export "$work/solution.ndjson" 2>&1 |
    tee "$work/verdict.txt"
  for message in 'nanoda kernel accepts the solution' 'Lean default kernel accepts the solution' \
    'Your solution is okay!'; do
    grep -qxF "$message" "$work/verdict.txt" || die "expected verdict: $message"
  done
  for change in statement definition; do
    dir=$work/$change
    mkdir -p "$dir/src"
    cp checks/Challenge.lean "$dir/src/"
    "$PYTHON" -B checks/alter.py "$change" "$dir/src/Challenge.lean"
    lean_file "$dir" "$deps" Challenge.lean >"$dir/compile.log" 2>&1 || { cat "$dir/compile.log"; die "$change"; }
    LEAN_PATH=$dir/lib:$deps leanexport Challenge -- "${targets[@]}" >"$dir/challenge.ndjson"
    case $change in
    statement) message="Challenge and solution theorem statement do not match: 'Erdos272.Summary.small'" ;;
    definition) message="Const does not match between challenge and target 'Erdos272.IsArithInterSet'" ;;
    esac
    must_fail 1 "$message" lake comparator --config checks/comparator.json --inadvisably-no-sandbox \
      --challenge-from-export "$dir/challenge.ndjson" --solution-from-export "$work/solution.ndjson"
  done
  new_dir comparator
  echo "COMPARATOR PASS 3 theorems, 2 altered statements rejected"
}

phase_kernel() {
  need_build
  lake env lean --run checks/Audit.lean replay checks "$SCRATCH"
}

phase_nanoda() {
  need_build
  local work=$SCRATCH/graph
  [ -f "$work/nodes.tsv" ] || die "run the phase axioms first"
  lake env "$PYTHON" -B checks/audit.py export checks "$work" "$(command -v leanexport)"
  "$PYTHON" -B checks/audit.py nanoda checks "$work" "$REPORTS" "$(command -v nanoda_bin)"
  : >"$work/main.ndjson"
}

# altered_package DIR LEAN_PATH CHANGE  A copy of the compiled package in which
# Explora/Conclusion.lean is altered and compiled again. Compiled files are linked, not copied.
altered_package() {
  local dir=$1 deps=$2 file
  mkdir -p "$dir/src/Explora" "$dir/lib/Explora"
  ln -s "$LIB/Solution" "$dir/lib/Solution"
  for file in "$LIB"/Explora/*; do
    case "$file" in */Conclusion.*) ;; *) ln -s "$file" "$dir/lib/Explora/" ;; esac
  done
  cp Explora/Conclusion.lean "$dir/src/Explora/"
  "$PYTHON" -B checks/alter.py "$3" "$dir/src/Explora/Conclusion.lean"
  lean_file "$dir" "$dir/lib:$deps" Explora/Conclusion.lean >"$dir/compile.log" 2>&1
}

phase_controls() {
  need_build
  local work=$SCRATCH/controls deps dir name message
  new_dir controls
  deps=$(dependency_path)

  echo "CONTROL unchanged copy, which the audit must accept"
  dir=$work/none
  altered_package "$dir" "$deps" none
  LEAN_PATH=$dir/lib:$deps lean checks/Show.lean >"$dir/Show.txt"
  cmp checks/Show.expected "$dir/Show.txt"
  LEAN_PATH=$dir/lib:$deps lean --run checks/Audit.lean graph checks "$dir" >"$dir/audit.txt"
  grep '^GRAPH PASS ' "$dir/audit.txt"

  echo "CONTROL the reduction without its premises, which must not compile"
  dir=$work/unconditional
  if altered_package "$dir" "$deps" unconditional; then die "the reduction compiled without the premises"; fi
  for message in 'unsolved goals' '⊢ Plano.Pendiente'; do
    grep -qF "$message" "$dir/compile.log" || { cat "$dir/compile.log"; die "expected: $message"; }
  done
  echo "REJECTED as expected: unsolved goal ⊢ Plano.Pendiente"

  echo "CONTROL Erdos272.Summary.small removed from the source"
  dir=$work/removed
  altered_package "$dir" "$deps" removed
  must_fail 1 'missing declaration Erdos272.Summary.small' \
    env LEAN_PATH="$dir/lib:$deps" lean --run checks/Audit.lean graph checks "$dir"
  must_fail 1 'Unknown constant `Erdos272.Summary.small`' env LEAN_PATH="$dir/lib:$deps" lean checks/Show.lean

  echo "CONTROL the same name with a weaker statement"
  dir=$work/weakened
  altered_package "$dir" "$deps" weakened
  must_fail 1 'Type mismatch' env LEAN_PATH="$dir/lib:$deps" lean checks/Show.lean

  echo "CONTROL unfinished proof"
  dir=$work/unfinished
  altered_package "$dir" "$deps" unfinished
  must_fail 1 'disallowed axiom sorryAx' \
    env LEAN_PATH="$dir/lib:$deps" lean --run checks/Audit.lean graph checks "$dir"

  echo "CONTROL proof by an added axiom"
  dir=$work/assumed
  altered_package "$dir" "$deps" assumed
  must_fail 1 'local axiom Erdos272.Summary.shortcut' \
    env LEAN_PATH="$dir/lib:$deps" lean --run checks/Audit.lean graph checks "$dir"

  echo "CONTROL ill-typed proof of P → Q stored without a kernel check, beside a correct proof of P → P"
  dir=$work/kernels
  mkdir -p "$dir/src"
  printf '%s\n' 'theorem good (P : Prop) : P → P := fun h => h' >"$dir/src/Good.lean"
  cp checks/Bad.lean "$dir/src/"
  printf '%s\n' '{"use_stdin":true,"num_threads":1,"permitted_axioms":[],"unpermitted_axiom_hard_error":true,' \
    '"nat_extension":true,"string_extension":true,"print_success_message":true}' >"$dir/nanoda.json"
  for name in Good Bad; do
    lean_file "$dir" '' "$name.lean"
    LEAN_PATH=$dir/lib leanexport "$name" -- "$(echo "$name" | tr GB gb)" >"$dir/$name.ndjson"
  done
  LEAN_PATH=$dir/lib leanchecker -v --fresh Good
  nanoda_bin "$dir/nanoda.json" <"$dir/Good.ndjson" | grep -o 'Checked 1 declarations with no typechecker errors'
  must_fail 1 "while replaying declaration 'bad'" env LEAN_PATH="$dir/lib" leanchecker -v --fresh Bad
  must_fail 101 'assertion failed: self.def_eq(u, v)' \
    bash -c 'nanoda_bin "$1" <"$2"' _ "$dir/nanoda.json" "$dir/Bad.ndjson"

  echo "CONTROL changed source and wrong digest"
  dir=$work/digest
  mkdir -p "$dir"
  cp -R Solution Explora checks lakefile.toml lake-manifest.json lean-toolchain LICENSE-FC verify.sh "$dir/"
  "$PYTHON" -B "$dir/checks/inventory.py" "$dir" | head -n 1
  printf '\n' >>"$dir/Solution/Problem.lean"
  must_fail 1 'LEAN SOURCES FAIL' "$PYTHON" -B "$dir/checks/inventory.py" "$dir"

  echo "CONTROL empty and truncated build logs"
  dir=$work/logs
  mkdir -p "$dir"
  : >"$dir/empty.txt"
  head -n 200 "$SCRATCH/build.txt" >"$dir/truncated.txt"
  must_fail 1 'the build did not finish' "$PYTHON" -B checks/packages.py . --built "$dir/empty.txt"
  must_fail 1 'the build did not finish' "$PYTHON" -B checks/packages.py . --built "$dir/truncated.txt"

  new_dir controls
  echo "CONTROLS PASS 3 correct inputs accepted, 10 altered inputs rejected for the expected reason"
}

phase_fresh() {
  need_build
  "$PYTHON" -B checks/reach.py "$ROOT"
  echo "COMMAND lake env leanchecker -v --fresh $ROOT"
  lake env leanchecker -v --fresh "$ROOT"
  echo "FRESH PASS $ROOT"
}

run() { "$PYTHON" -B "$HERE/checks/measure.py" "$REPORTS" "$1" bash "$HERE/verify.sh" --inner "$1"; }

case "${1:-}" in
clean | sources | scan | prepare | build | axioms | comparator | kernel | nanoda | controls | fresh)
  run "$1"
  ;;
summary)
  "$PYTHON" -B "$HERE/checks/summary.py" "$REPORTS"
  ;;
offline)
  for phase in clean sources scan; do run "$phase"; done
  ;;
all)
  for phase in clean sources scan prepare build axioms comparator kernel nanoda controls fresh; do run "$phase"; done
  "$PYTHON" -B "$HERE/checks/summary.py" "$REPORTS"
  ;;
--inner)
  mkdir -p "$SCRATCH"
  case "$2" in
  clean | sources | scan) ;; # these do not need Lean
  *)
    PATH=$(cd "$HERE" && lean --print-prefix)/bin:$PATH
    export PATH
    ;;
  esac
  "phase_$2"
  ;;
*)
  sed -n '2,/^set -euo/p' "$HERE/verify.sh" | sed '$d; s/^# \{0,1\}//'
  exit 2
  ;;
esac
