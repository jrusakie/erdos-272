"""Run the programs for Sections 14.5 and 14.6, compare their totals with logs/replay.log and test altered targets.

usage: python3 -B recheck/endpoints/check.py [--full] [JOBS]     --full adds the orders 61 to 79 of Section 14.5
"""
import os
import re
import subprocess
import sys
import tempfile
from ast import literal_eval
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOG = (HERE.parents[1] / 'logs' / 'replay.log').read_text()
CXX = os.environ.get('CXX', 'c++')


def main():
    full = '--full' in sys.argv
    jobs = int(next((w for w in sys.argv[1:] if w.isdigit()), '2'))
    # program, arguments, open positions that must be found (0 means PASS)
    runs = [('one_endpoint', '28 40', 0), ('one_endpoint', '41 46', 0), ('one_endpoint', '47 51', 0),
            ('both_endpoints', '28 45', 0), ('both_endpoints', '46 60', 0), ('both_endpoints', '80 299', 0),
            ('both_endpoints', '28 60 0 grouped', 0), ('reserved_union', '', 0),
            ('one_endpoint', '28 28 1', 6), ('both_endpoints', '28 28 1', 4), ('both_endpoints', '29 29 1', 7),
            ('both_endpoints', '81 81 79', 0), ('both_endpoints', '81 81 80', None), ('reserved_union', '1', None)]
    if full:
        runs += [('both_endpoints', '61 70', 0), ('both_endpoints', '71 79', 0), ('both_endpoints', '61 79 0 grouped', 0)]
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(jobs) as pool:
        for name in ('one_endpoint', 'both_endpoints', 'reserved_union'):
            subprocess.run([CXX, '-O3', '-std=c++17', '-o', f'{folder}/{name}', str(HERE / f'{name}.cpp')], check=True)

        def run(job):
            name, words, found = job
            r = subprocess.run([f'{folder}/{name}', *words.split()], capture_output=True, text=True)
            last = (r.stdout.strip().splitlines() or ['no output'])[-1]
            good = last.startswith('PASS') and r.returncode == 0 if found == 0 else last.startswith('FAIL') and r.returncode == 1
            if found and good:
                good = f' open={found} ' in r.stdout.splitlines()[-2] + ' '
            print('ok   ' if good else 'WRONG', name, words, '->', last, '' if found == 0 else '(altered target, must fail)', flush=True)
            return good, r.stdout

        results = dict(zip(runs, pool.map(run, runs)))
    wrong = sum(not good for good, _ in results.values())
    one, both = {}, {}
    for (name, words, found), (_, text) in results.items():
        if found != 0 or words == '81 81 79':
            continue
        if name == 'one_endpoint':
            for m in re.finditer(r'^n=(\d+) .*tuples=(\d+) .*states=(\d+) lengths=(\d+)', text, re.M):
                one[int(m[1])] = [int(v) for v in m.groups()[1:]]
        if 'grouped' in words or words == '80 299':
            for m in re.finditer(r'^n=(\d+) .*survivors=(\[.*?\])', text, re.M):
                both[int(m[1])] = literal_eval(m[2])
    compared = 0
    total, theirs = [0] * 3, {int(a): literal_eval(b) for a, b in re.findall(r'One common site through (\d+): (\[.*?\])', LOG)}
    for n in range(28, 52):
        total = [a + b for a, b in zip(total, one[n])]
        wrong += total != [theirs[n][i] for i in (0, 2, 3)]
        compared += 1
    total, theirs = [0] * 6, {int(a): literal_eval(b) for a, b in re.findall(r'\[pairs\] Through order (\d+) (\[.*?\])', LOG)}
    for n in range(28, 300 if full else 61):
        total = [a + b for a, b in zip(total, both[n])]
        if n in theirs:
            wrong += total != theirs[n][:6]
            compared += 1
    print(f'{"FAIL" if wrong else "PASS"} Sections 14.5 and 14.6, {len(runs)} runs, {compared} totals compared with the log, {wrong} differences')
    sys.exit(wrong > 0)


if __name__ == '__main__':
    main()
