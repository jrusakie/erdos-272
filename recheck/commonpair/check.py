"""Run the two programs of this directory and compare with the recorded results. See README.md.

usage: check.py [--all] [JOBS]

Without --all: positions for 54 and 56 to 299, paircase for 52 and 55, and the controls. With --all also
the counts of open positions for 46 to 53 and 55, and paircase for all orders 36 to 71. JOBS runs at the same
time, 4 by default. The last line starts with PASS or FAIL.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
CLOSED = [(54, 54), (56, 57), (58, 62), (63, 68), (69, 74), (75, 80), (81, 105), (106, 299)]
# order: open positions with r = 4 and with r >= 5
OPEN = {46: (18704, 5915), 47: (14137, 2370), 48: (5462, 11), 49: (6828, 4215), 50: (1607, 327),
        51: (1142, 449), 52: (270, 0), 53: (189, 17), 55: (235, 0)}
# order, reduction of the target, open positions
CONTROLS = [(106, 27, 0), (106, 28, 3), (299, 3760, 0), (299, 3761, 3)]
PAIR_CONTROLS = [('36 101 18 18 0 330', 0), ('36 102 18 18 0 330', 70)]


def main(words):
    everything = '--all' in words
    jobs = int(next((w for w in words if w != '--all'), 4))
    recorded = {int(re.search(r'n=(\d+)', line)[1]): line for line in (HERE / 'paircase.txt').read_text().splitlines()}
    assert sorted(recorded) == list(range(36, 72))
    with tempfile.TemporaryDirectory() as work:
        for name in ('positions', 'paircase'):
            subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', HERE / f'{name}.cpp', '-o', f'{work}/{name}'],
                           check=True)

        def run(name, *arguments):
            r = subprocess.run([f'{work}/{name}', *map(str, arguments)], capture_output=True, text=True)
            return r.returncode, r.stdout.splitlines()

        def closed(first, last):
            code, lines = run('positions', first, last)
            orders = [int(m[1]) for line in lines if (m := re.match(r'n (\d+) open 0 ', line))]
            good = code == 0 and orders == list(range(first, last + 1)) and \
                lines[-1] == f'PASS n={first}..{last}, target lowered by 0: 0 open positions'
            return good, f'positions {first}-{last}: 0 open at {len(orders)} orders'

        def open_(n):
            code, lines = run('positions', n, n)
            m = re.match(rf'n {n} open (\d+) \(r=4: (\d+), r>=5: (\d+)\)', lines[0])
            found = tuple(map(int, m.groups()[1:]))
            return code == 1 and found == OPEN[n], f'positions {n}: {found[0]} open with r = 4, {found[1]} with r >= 5'

        def control(n, reduction, wanted):
            code, lines = run('positions', n, n, reduction)
            good = code == (wanted > 0) and lines[-1].endswith(f': {wanted} open positions')
            return good, f'control: {n} with the target lowered by {reduction}: {lines[-1].split(": ")[-1]}'

        def pair(n):
            code, lines = run('paircase', n)
            wanted = recorded[n].split(': ')
            good = code == 0 and lines[-1].startswith(wanted[0]) and lines[-1].endswith(wanted[1])
            return good, f'paircase {n}: {lines[-1].split(": ")[-1]}'

        def pair_control(arguments, wanted):
            code, lines = run('paircase', *arguments.split())
            return code == (wanted > 0) and lines[-1].endswith(f' {wanted} left'), f'control: paircase {arguments}: {lines[-1]}'

        tasks = [(closed, *v) for v in reversed(CLOSED)] + [(control, *v) for v in CONTROLS] + \
            [(pair_control, *v) for v in PAIR_CONTROLS]
        if everything:
            tasks += [(open_, n) for n in OPEN]
        tasks += [(pair, n) for n in (recorded if everything else (n for n in OPEN if OPEN[n][1] == 0))]
        wrong = 0
        with ThreadPoolExecutor(jobs) as pool:
            for good, text in pool.map(lambda task: task[0](*task[1:]), tasks):
                wrong += not good
                print('ok   ' if good else 'WRONG', text, flush=True)
    print('FAIL' if wrong else 'PASS', f'common pair, {len(tasks)} runs, {wrong} not as expected')
    return wrong > 0


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
