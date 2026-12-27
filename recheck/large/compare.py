"""Compare the values recorded from the checker with those of values.cpp."""
import subprocess
from collections import Counter, defaultdict

from two import two_refund

NAMES = {
    'profiles.ordinary_max': 'ordinary_max', 'profiles.nonunit_max': 'nonunit_max', 'profiles.stock': 'stock',
    'profiles.genuine': 'genuine', 'profiles.through': 'through', 'profiles.vertex': 'vertex',
    'profiles.easy': 'easy', 'profiles.total': 'total', 'profiles.common': 'common', 'profiles.lists': 'lists',
    'profiles.overlap': 'overlap', 'tight.distinguished': 'distinguished', 'near.cap': 'near',
    'root.bounds': 'root', 'sites.bound': 'site', 'centers.losses': 'losses', 'vacant.raw': 'vacant',
    'pivot.cap': 'pivot', 'triples.affine': 'affine', 'triples.refund': 'refund', 'two.refund': 'two',
    'ceiling_t': 'ceilings'}
LOWER_BOUNDS = {'losses', 'vacant'}  # for the others the checker uses an upper bound


def flat(x):
    return [z for y in x for z in flat(y)] if isinstance(x, (tuple, list)) else [int(x)]


def own_values(binary, f, calls):
    if f == 'two':
        return [[two_refund(*args)] for args in calls]
    text = ''.join(f'{f} {len(args)} {" ".join(map(str, args))}\n' for args in calls)
    reply = subprocess.run([binary], input=text, capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(reply) == len(calls)
    return [[int(x) for x in line.split()] for line in reply]


def compare(binary, values):
    """Print the counts for each function; return the number of values stronger in the checker."""
    calls, skipped, stronger = defaultdict(list), Counter(), 0
    for (name, args), result in values.items():
        f = NAMES.get(name)
        if f is None or f == 'ceilings' and args[5]:
            skipped[name] += 1
            continue
        if f == 'ceilings':
            args = args[:5]
        if f == 'losses':
            args += (1, 0)[len(args) - 7:]  # the default level and credit
        calls[f].append((flat(args), flat((result,))))
    for f in sorted(calls):
        count = Counter()
        for (args, theirs), own in zip(calls[f], own_values(binary, f, [args for args, _ in calls[f]])):
            assert len(own) == len(theirs), (f, args)
            slack = [y - x if f in LOWER_BOUNDS else x - y for x, y in zip(theirs, own)]
            kind = 'equal' if not any(slack) else 'weaker in the checker' if min(slack) >= 0 else 'STRONGER IN THE CHECKER'
            count[kind] += 1
            if min(slack) < 0 and count[kind] < 4:
                print('  ', f, args, theirs, own)
        stronger += count['STRONGER IN THE CHECKER']
        print(f'{f}: {len(calls[f])} values,', ', '.join(f'{v} {k}' for k, v in sorted(count.items())))
    for name, count in sorted(skipped.items()):
        print(f'{name}: {count} values not recomputed')
    return stronger
