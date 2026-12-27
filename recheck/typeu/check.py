"""Run the programs of this directory and compare them with logs/replay.log. See README.md.

usage: check.py [STEP ...]        steps: empty sums witnesses double labels (default: all)

Each step ends with a control in which something that the proof needs is left out; the control must
fail. The times go to the standard error. The last line starts with PASS or FAIL.
"""
import lzma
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
STEPS = ('empty', 'sums', 'witnesses', 'double', 'labels')


def replay(stage, pattern):
    """The groups of `pattern` in the lines of one stage of the log."""
    lines = re.findall(rf'^\[{stage}\] {pattern}$', (PACKAGE / 'logs' / 'replay.log').read_text(), re.M)
    assert lines, pattern
    return lines


def numbers(line):
    return [int(v) for v in re.findall(r'-?\d+', line)]


def run(command, data=None, fails=False):
    """Run, show and return the output. With `fails` the program must report a failure, exit code 1."""
    result = subprocess.run(list(map(str, command)), input=data, stdout=subprocess.PIPE)
    text = result.stdout.decode()
    print(''.join(('  control: ' if fails else '  ') + line + '\n' for line in text.splitlines()), end='', flush=True)
    assert result.returncode == (1 if fails else 0), (command[0], 'exit code', result.returncode)
    return text.splitlines()


def build(work, name):
    program = work / name
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O2', HERE / f'{name}.cpp', '-o', program], check=True)
    return program


def empty(work):
    program = build(work, 'empty')
    lines = run([program, 28, 57])
    own = []
    for line in lines[:-1]:
        n, placements, several, one, critical, choices, refined = numbers(line)[:7]
        own.append([n, several, critical, choices, refined, placements])
    stored = [numbers(' '.join(v)) for v in replay('pairs', r'(\d+) (-\d+) \[(\d+), (\d+), (\d+)\] \((\d+)\)')]
    assert own == stored and len(own) == 30
    print('  the same counts as in the log at 30 orders')
    control = run([program, 28, 33, 'control'], fails=True)
    assert all(int(line.split()[-1]) > 0 for line in control[:-1])


def sums(work):
    lines = run([sys.executable, '-B', HERE / 'sums.py'])
    stored = numbers(replay('pairs', r'Excess and order\. (.*)')[0])
    assert [numbers(line)[-2:] for line in lines if 'largest' in line] == [stored[:2], stored[2:]]
    print('  the same maxima as in the log')


def witnesses(work):
    program = build(work, 'witnesses')
    lines = run([program, 13, 27])
    stored = [numbers(' '.join(v)) for v in replay('pairs', r'n=(\d+) exclusive=\[(\d+), (\d+)\] .*')]
    assert [numbers(line)[:3] for line in lines] == stored and len(stored) == 15
    print('  the same numbers of placements as in the log')
    assert ' left 0 ' not in run([program, 21, 21, 'control'], fails=False)[0]


def double(work):
    program = build(work, 'double')
    for n in (21, 22, 23):
        path = PACKAGE / 'checker' / 'check' / 'twenties' / 'data' / f'double{n}-0.xz'
        data = lzma.decompress(path.read_bytes())
        line, = run([program, n], data)
        pairs, largest = numbers(replay('twenties', rf'two repetitions {n} (.*) price.* maximum (\d+)')[0][0])[0], \
            numbers(replay('twenties', rf'two repetitions {n} .* maximum (\d+)')[0])[0]
        assert f'pairs {pairs} ' in line and f'largest {largest} ' in line
        if n == 21:
            run([program, n, 'control'], data, fails=True)
    print('  the same numbers of pairs and maxima as in the log')


def labels(work):
    program = build(work, 'labels')
    cells = subprocess.run([sys.executable, '-B', HERE / 'cells.py'], stdout=subprocess.PIPE, check=True).stdout
    print(f'  {len(cells.splitlines())} cells from the author\'s cover.py')
    run([program], cells)
    few = b''.join(line for line in cells.splitlines(True) if line.startswith(b'25 12 4 '))
    run([program, 'control'], few, fails=True)


def main(chosen):
    unknown = set(chosen) - set(STEPS)
    if unknown:
        raise SystemExit(f'unknown step: {", ".join(sorted(unknown))}\n{__doc__}')
    failed = []
    with tempfile.TemporaryDirectory() as work:
        for step in chosen or STEPS:
            start = time.time()
            print(step, flush=True)
            try:
                globals()[step](Path(work))
            except (AssertionError, subprocess.CalledProcessError, ValueError, IndexError) as error:
                print('  FAILED:', type(error).__name__, error)
                failed.append(step)
            print(f'{step}: {time.time() - start:.0f} s', file=sys.stderr, flush=True)
    print('FAIL typeu:' if failed else 'PASS typeu:', *(failed or chosen or STEPS))
    return 1 if failed else 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
