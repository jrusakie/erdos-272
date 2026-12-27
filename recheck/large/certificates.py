"""Check certificates of section 22 with the values of values.cpp and the rules of walk.py.

usage: certificates.py BINARY NAME FIRST LAST
NAME is a file of checker/check/large; the ranges that start in FIRST..LAST are used.
"""
import sys

from compare import compare
from record import ranges, record
from walk import Walk

if __name__ == '__main__':
    binary, name, first, last = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    chosen = ranges(name, first, last)
    assert chosen
    values = record(chosen)
    stronger = compare(binary, values)
    walk = Walk(binary, values)
    count = walk.run(chosen)
    print(f'orders {chosen[0][0]}-{chosen[-1][1]}:', ', '.join(f'{v} {k}' for k, v in sorted(count.items())))
    print('values stronger in the checker', stronger)
    sys.exit(1 if stronger else 0)
