"""Compare two logs of the complete replay, stage by stage, without times and messages of the linker.

usage: python3 -B checks/same_replay.py LOG LOG
"""
import re
import sys

NOISE = re.compile(r"warning: linker stderr|DVTDeveloperPaths|DVTFilePathFSEvents|^\s*\|\s*$|^\s*= note|warning: 1 warning emitted|^\s*$")
TIME = re.compile(r'(elapsed(?: seconds)?|in|seconds?)[ :]*\d+(\.\d+)?( ?s(econds)?)?|\d+(\.\d+)? s(econds)?\b')


def read(path):
    stages = {}
    for line in open(path, encoding='utf-8', errors='replace'):
        m = re.match(r'\[(\w+)\] (.*)', line.rstrip('\n'))
        if m and not NOISE.search(m[2]):
            stages.setdefault(m[1], []).append(TIME.sub('TIME', m[2]))
    return stages


def main():
    a, b = map(read, sys.argv[1:3])
    wrong = 0
    for stage in sorted(a.keys() | b.keys()):
        x, y = sorted(a.get(stage, [])), sorted(b.get(stage, []))
        same = x == y and x != []
        wrong += not same
        print(stage, len(x), 'lines', 'equal' if same else 'DIFFERENT')
        if not same:
            print('  first:', [v for v in x if v not in y][:3], [v for v in y if v not in x][:3])
    print('PASS' if not wrong and len(a) == 13 else 'FAIL', len(a), 'stages compared')
    return wrong > 0 or len(a) != 13


if __name__ == '__main__':
    sys.exit(main())
