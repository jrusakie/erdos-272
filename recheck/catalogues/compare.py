"""Compare prefixes.cpp and census.cpp with the checker.

usage: compare.py prefixes BINARY [slow]    the rows and digests in checker/check/common/receipts.json
       compare.py unpruned BINARY [slow]    the same for six catalogues, without the pruning bound
       compare.py census BINARY [AUTHOR]    fourteen tables; AUTHOR is the compiled census.rs
"""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

RECEIPTS = Path(__file__).resolve().parents[2] / 'checker' / 'check' / 'common' / 'receipts.json'
SLOW = {'79 11 67', '120 9 42', '110 9 42', '79 10 54'}
UNPRUNED = ('49 7 21', '79 8 33', '90 7 21', '120 8 33', '79 9 42', '79 10 54')
SLOW_UNPRUNED = {'79 9 42', '79 10 54'}
TABLES = ([('all', n, 15) for n in (20, 21, 22)] + [('all', n, 14) for n in range(21, 28)]
          + [('anchor', n, 10) for n in range(20, 24)])


def run(command):
    return subprocess.run([str(word) for word in command], capture_output=True, check=True).stdout


def catalogues(binary, names, extra=()):
    receipts, wrong = json.loads(RECEIPTS.read_text()), 0
    for name in sorted(names, key=lambda q: tuple(map(int, q.split()))):
        data = run([binary, *name.split(), *extra])
        found = [data.count(b'\n'), hashlib.sha256(data).hexdigest()]
        wrong += found != receipts[name]
        print(f'n k p = {name}: {found[0]} rows', 'equal' if found == receipts[name] else 'DIFFERENT')
    return wrong


def census(binary, author=None):
    wrong = 0
    for kind, n, limit in TABLES:
        data = run([binary, kind, n, limit])
        print(kind, n, limit, len(data) // 4, 'words', hashlib.sha256(data).hexdigest(), end='')
        if author:
            equal = data == run([author, n, kind, limit])
            wrong += not equal
            print(' equal' if equal else ' DIFFERENT', end='')
        print()
    return wrong


if __name__ == '__main__':
    kind, program, *rest = sys.argv[1:]
    if kind == 'census':
        failed = census(program, *rest)
    else:
        names, slow = ((UNPRUNED, SLOW_UNPRUNED) if kind == 'unpruned'
                       else (json.loads(RECEIPTS.read_text()), SLOW))
        names = [q for q in names if (q in slow) == (rest == ['slow'])]
        failed = catalogues(program, names, ['all'] if kind == 'unpruned' else [])
    print('different', failed)
    sys.exit(1 if failed else 0)
