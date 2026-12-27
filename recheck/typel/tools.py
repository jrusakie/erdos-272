"""Common functions of the programs of this directory.

The C++ programs are compiled in a temporary folder, or taken from the folder PROGRAMS if check.py has
set it. The folder ../../checker/check goes on the path, because some programs import bounds of the
author. Nothing is written there.
"""
import atexit
import os
import subprocess
import sys
import tempfile
from functools import cache
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parents[1]
CHECK = PACKAGE / 'checker' / 'check'
sys.path.insert(1, str(CHECK))  # before the installed packages: some systems have a module `six`


def build(name, folder):
    path = Path(folder) / name
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O2', HERE / f'{name}.cpp', '-o', path], check=True)
    return path


@cache
def program(name):
    if 'PROGRAMS' in os.environ:
        return Path(os.environ['PROGRAMS']) / name
    folder = tempfile.TemporaryDirectory()
    atexit.register(folder.cleanup)
    return build(name, folder.name)


def run(name, *args, data=''):
    return subprocess.run([program(name), *map(str, args)], input=data, stdout=subprocess.PIPE, text=True,
                          check=True).stdout


class Server:
    """A program that answers each line of integers with one line."""
    def __init__(self, name):
        self.process = subprocess.Popen([program(name)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def ask(self, *words):
        print(*words, file=self.process.stdin, flush=True)
        return tuple(map(int, self.process.stdout.readline().split()))

    def close(self):
        self.process.stdin.close()
        rest = self.process.stdout.read()
        assert self.process.wait() == 0 and not rest


def stock(m, k):
    """S(m,k): intervals of at least k of m sites through a middle site."""
    return sum(max(0, min(i, m + 1 - i)) for i in range(k, m + 1))


def target(n):
    """M = B(n) + 1, the size of the family that is excluded."""
    return 2 + comb(n, 2) + (n - 1) // 4


def crooked_triples(n):
    """D: triples of the board that are not APs."""
    return comb(n, 3) - (n - 1)**2 // 4


def sites(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def pitch(mask):
    """The step of an AP, -1 for one site, 0 if the set is empty or not an AP."""
    x = sites(mask)
    if len(x) < 2:
        return -len(x)
    return x[1] - x[0] if all(b - a == x[1] - x[0] for a, b in zip(x, x[1:])) else 0


@cache
def is_ap(mask):
    return pitch(mask) != 0


def shapes(n, k, p):
    """(R, f(R)) for the sets R with least site 0, at least k sites and f(R) < p that fit in n sites."""
    for line in run('rows', n, k, p).splitlines():
        high, low, f = map(int, line.split())
        yield high << 64 | low, f


def rows(n, k, p):
    """The same with all translates."""
    for shape, f in shapes(n, k, p):
        for j in range(n - shape.bit_length() + 1):
            yield shape << j, f


def gains(queries, *mode):
    """U_d(u) of six:pitch for each query (terms, k, u, d): the values for 1, ..., `terms` terms."""
    data = ''.join('%d %d %d %d\n' % q for q in queries)
    return [tuple(map(int, line.split())) for line in run('gains', *mode, data=data).splitlines()]


def bill(rows, n, p, q):
    """The debit E(n,k,p,q): rows (R, f, distance to an AP) at price q for distance one, else p."""
    priced = [((q if distance == 1 else p) - f, shape) for shape, f, distance in rows if shape.bit_length() <= n]
    data = ''.join(f'{gain} {shape >> 64} {shape & (1 << 64) - 1}\n' for gain, shape in priced if gain > 0)
    return int(run('bill', n, data=data).split()[0])


def verdict(code):
    """The last line of every program here. After an exception there is no such line."""
    print('FAIL' if code else 'PASS', flush=True)
    return code
