"""Compile and run every program of this folder. True bounds must pass, bounds altered on purpose must fail.

usage: python3 -B recheck/common/check.py [SECONDS [JOBS]]     time for each random test, 20; tests at the same time, 1
"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECK = str(HERE.parents[1] / 'checker' / 'check')
CXX = os.environ.get('CXX', 'c++')


def main():
    t = sys.argv[1] if len(sys.argv) > 1 else '20'
    jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    with tempfile.TemporaryDirectory() as folder:
        def exe(name):
            return str(Path(folder) / name)

        for name in ('labels_values', 'labels_search', 'twocharges', 'local39_search'):
            subprocess.run([CXX, '-O2', '-std=c++17', '-o', exe(name), str(HERE / (name + '.cpp'))], check=True)
        python = [sys.executable, '-B', '-S']
        tests = [('PASS', [*python, 'basics_compare.py', CHECK]),
                 ('PASS', [*python, 'labels_compare.py', CHECK, exe('labels_values'), t, '101', '21', '79']),
                 ('PASS', [*python, 'labels_compare.py', CHECK, exe('labels_values'), t, '102', '80', '299']),
                 ('PASS', [*python, 'grids_compare.py', CHECK, t, '9', 'grids']),
                 ('PASS', [*python, 'grids_compare.py', CHECK, t, '7', 'blocks']),
                 ('PASS', [*python, 'blocks_search.py', CHECK, t, '1']),
                 ('FAIL', [*python, 'blocks_search.py', CHECK, '8', '1', '1'])]
        for n, m, k in ((25, 4, 4), (40, 5, 5), (60, 6, 6), (80, 8, 8)):
            tests.append(('PASS', [exe('labels_search'), str(n), str(m), str(k), '10', '1', '3']))
        tests.append(('FAIL', [exe('labels_search'), '25', '4', '4', '3', '50', '0', '1']))
        for case in ('5 16 3', '6 15 3', '7 14 3', '8 15 4', '8 15 5', '10 0 5 0 6 10'):
            tests.append(('PASS', [exe('twocharges'), *case.split()]))
        tests.append(('FAIL', [exe('twocharges'), '8', '14', '5', '1']))
        for mode in '0123':
            tests.append(('PASS', [exe('local39_search'), '39', mode, '6', '2', '6']))

        def run(test):
            expected, command = test
            r = subprocess.run(command, cwd=HERE, capture_output=True, text=True)
            lines = r.stdout.strip().splitlines() or ['(no output) ' + r.stderr[-300:]]
            good = lines[-1].startswith(expected) and (r.returncode == 0) == (expected == 'PASS')
            shown = [Path(w).name if '/' in w else w for w in command if w not in (sys.executable, '-B', '-S')]
            print('ok   ' if good else 'WRONG', ' '.join(shown), '->', lines[-1][:150] + ',', 'exit', r.returncode,
                  '(altered bound, must fail)' if expected == 'FAIL' else '', flush=True)
            return not good

        with ThreadPoolExecutor(jobs) as pool:
            wrong = sum(pool.map(run, tests))
    print(f'{"FAIL" if wrong else "PASS"} common tools, {len(tests)} runs, {wrong} not as expected')
    sys.exit(wrong > 0)


if __name__ == '__main__':
    main()
