"""Run the programs of this directory and compare them with logs/replay.log. See README.md.

usage: check.py [--all] [STEP ...]        steps: empty centre functions families (default: all)

Without --all, "centre" treats 44 to 47 and then every fourth order up to 299. Each step has a control in
which the target is lowered, or a formula or target raised; the control must fail. The times go to the
standard error. The last line starts with PASS or FAIL. functions and families need rustc.
"""
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parents[1]
CHECK = PACKAGE / 'checker' / 'check'
STEPS = ('empty', 'centre', 'functions', 'families')


def numbers(line):
    return [int(v) for v in re.findall(r'-?\d+', line)]


def run(command, fails=False, show=None):
    """Run and return the output, of which the last `show` lines are printed. With `fails` the program
    must report a failure."""
    result = subprocess.run(list(map(str, command)), stdout=subprocess.PIPE, stderr=subprocess.PIPE if fails else None)
    lines = result.stdout.decode().splitlines()
    for line in lines[-show:] if show else lines:
        print(('  control: ' if fails else '  ') + line, flush=True)
    assert (result.returncode != 0) == fails, (command[0], 'exit code', result.returncode)
    return lines


def build(work, name):
    program = work / name
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O2', HERE / f'{name}.cpp', '-o', program], check=True)
    return program


def replace(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def build_rust(work, name, free_target=False):
    """Compile name.rs with a copy of the author's links.rs, whose main is renamed so that it can be
    included. Only with `free_target` is a function changed: target(n) returns a number that is set."""
    text = (CHECK / 'three' / 'links.rs').read_text().replace('//!', '//')
    text = replace(text, 'fn main()', '#[allow(dead_code)]\nfn author_main()')
    if free_target:
        text = replace(text, 'fn target(n: I) -> I {\n    c(n) + 1 + (n - 1) / 4\n}',
                       'static TARGET: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);\n'
                       'fn target(_: I) -> I {\n    TARGET.load(std::sync::atomic::Ordering::Relaxed)\n}')
    links, program = work / f'{name}_links.rs', work / name
    links.write_text(text)
    subprocess.run(['rustc', '--edition=2021', '-O', '-C', 'overflow-checks=yes', '-o', program, HERE / f'{name}.rs'],
                   check=True, env={**os.environ, 'LINKS': str(links)})
    return program


def empty(work, everything):
    program = build(work, 'empty')
    own = [numbers(line) for line in run([program, 28, 73])]
    as_log = [numbers(line) for line in run([program, 28, 73, 'log'], show=1)]
    log = (PACKAGE / 'logs' / 'replay.log').read_text()
    stored = [numbers(' '.join(v)) for v in
              re.findall(r'^\[three\] empty (\d+), trials \[(.*?)\], pivots \[(.*?)\]', log, re.M)]
    assert len(stored) == 46 and [line[:4] for line in own] == [line[:4] for line in stored]
    assert [line[:4] + line[7:10] for line in as_log] == stored
    print('  the same placements and, with "log", the same pivots as in the log at 46 orders')
    assert numbers(run([program, 28, 28, 'control', 3], fails=True, show=1)[-1])[-1] == 1


def centre(work, everything):
    program = build(work, 'centre')
    # The size of a shortest row missing the common site is below the author's threshold (lem:star).
    sys.path.insert(0, str(CHECK / 'star'))
    from thresholds import threshold

    def largest(n):
        return (threshold(n) if n < 240 else -(-7 * (n - 1) // 50)) - 1

    orders = range(44, 300) if everything else [44, 45, 46, *range(47, 300, 4)]
    for n in orders:
        line = run([program, n, largest(n)], show=1)[-1]
        assert line.endswith(' open 0')
    print(f'  {len(orders)} orders closed')
    assert numbers(run([program, 97, largest(97), 5], fails=True)[-1])[-1] == 1


def functions(work, everything):
    program = build_rust(work, 'functions')
    run([program])
    run([program, 'control'], fails=True)
    print('  control: a formula that is raised by one is noticed')


def families(work, everything):
    program = build_rust(work, 'families', free_target=True)
    run([program, 2, 16000])
    run([program, 3, 3000])
    assert numbers(run([program, 3, 3000, 90], fails=True)[-1])[-1] == 62


def main(words):
    chosen = [w for w in words if w != '--all'] or STEPS
    unknown = set(chosen) - set(STEPS)
    if unknown:
        raise SystemExit(f'unknown step: {", ".join(sorted(unknown))}\n{__doc__}')
    failed = []
    with tempfile.TemporaryDirectory() as work:
        for step in chosen:
            start = time.time()
            print(step, flush=True)
            try:
                globals()[step](Path(work), '--all' in words)
            except (AssertionError, OSError, subprocess.CalledProcessError, ValueError, IndexError) as error:
                print('  FAILED:', type(error).__name__, error)
                failed.append(step)
            print(f'{step}: {time.time() - start:.0f} s', file=sys.stderr, flush=True)
    print('FAIL typet:' if failed else 'PASS typet:', *(failed or chosen))
    return 1 if failed else 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
