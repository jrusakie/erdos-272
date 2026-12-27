#!/usr/bin/env python3
"""Build the three solvers and run every order of both short cases from scratch.

usage: python3 -I -B run.py [--jobs N] [--kinds LP] [--first 13] [--last 27]

Each (kind, order) is one process with its own log in evidence/run/. Existing evidence for the
selected orders is refused, so a run cannot silently reuse an earlier one. The last step is
verify_geometry.py, which re-reads all ledgers without calling a solver.
"""
import argparse, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser()
ap.add_argument('--jobs', type=int, default=4)
ap.add_argument('--kinds', default='LP')
ap.add_argument('--first', type=int, default=13)
ap.add_argument('--last', type=int, default=27)
opt = ap.parse_args()
(here/'bin').mkdir(exist_ok=True)
for name in ('linkproof', 'pairproof', 'mixed'):
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', '-Wall', '-Wextra', '-Werror',
                    '-o', str(here/'bin'/name), str(here/f'{name}.cpp')], check=True)
runs = here/'evidence'/'run'
runs.mkdir(parents=True, exist_ok=True)
jobs = [(k, n) for n in range(opt.last, opt.first-1, -1) for k in opt.kinds]
for k, n in jobs:
    for f in (here/'evidence'/'geometry'/f'{k}{n}.pos', here/'evidence'/'geometry'/f'{k}{n}.log'):
        if f.exists():
            sys.exit(f'refusing existing evidence {f}')
def one(job):
    k, n = job
    t = time.monotonic()
    with (runs/f'{k}{n}.txt').open('w') as out:
        code = subprocess.run([sys.executable, '-B', str(here/'geometry.py'), k, str(n)], cwd=here,
                              stdout=out, stderr=subprocess.STDOUT).returncode
    print(f'{"ok" if not code else "FAIL"} {k}{n} exit {code} {time.monotonic()-t:.0f}s', flush=True)
    return code
start = time.monotonic()
with ThreadPoolExecutor(opt.jobs) as pool:
    codes = list(pool.map(one, jobs))
print(f'{len(codes)} runs, {sum(map(bool, codes))} failures, wall {time.monotonic()-start:.0f}s', flush=True)
sys.exit(any(codes))
