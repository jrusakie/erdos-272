"""Compare positions.cpp and colour.cpp with the stored evidence of the short computation.

usage: compare.py positions BINARY FIRST LAST    every surviving position in P<n>.pos
       compare.py colours BINARY FIRST LAST      every question in P<n>.log
"""
import subprocess
import sys
from pathlib import Path

EVIDENCE = Path(__file__).resolve().parents[2] / 'short' / 'evidence' / 'geometry'


def run(command, text=None):
    return subprocess.run(command, input=text, capture_output=True, text=True, check=True).stdout


def positions(binary, first, last):
    found, totals = {}, {}
    for line in run([binary, str(first), str(last)]).splitlines():
        words = line.split()
        if words[0] == 'order':
            totals[int(words[1])] = line
        else:
            n, x, g, w, *least, _ = map(int, words)
            found.setdefault((n, x, g, w), []).append(tuple(least))
    different = 0
    for n in range(first, last + 1):
        stored, placements = {}, 0
        for line in (EVIDENCE / f'P{n}.pos').read_text().splitlines():
            if line.startswith('end'):
                continue
            row = [int(v) for v in line.split()[1:]]
            assert row[4] == (n - 3) * (n - 4) // 2     # pairs of least sizes a <= b
            placements += 1
            groups = [tuple(row[i:i + 3]) for i in (5, 8) if row[i] >= 0]
            if groups:
                stored[tuple(row[:4])] = sorted(groups)
        own = {k: sorted(v) for k, v in found.items() if k[0] == n}
        wrong = [k for k in sorted(stored.keys() | own.keys()) if stored.get(k) != own.get(k)]
        different += len(wrong)
        print(totals[n], '| stored placements', placements,
              'groups', sum(map(len, stored.values())), 'different', len(wrong), *wrong[:3])
        different += placements != int(totals[n].split()[3])
    return different


def questions(n):
    """The questions of P<n>.log with the number of candidate rows in the stored answer."""
    question = None
    for line in (EVIDENCE / f'P{n}.log').read_text().splitlines():
        words = line.split()
        if line.startswith('P.'):
            x, g, w = map(int, words[0].split('.')[2:5])
            pair = 1 << x | 1 << x + g
            target = 1 + n * (n - 1) // 2 + (n - 1) // 4
            assert [int(v) for v in words[1:7]] == [n, x + w, 3, 4, pair, pair]
            assert int(words[10]) == target
            question = (n, x, g, w, *map(int, words[7:10]))
        elif words[0] == 'test':
            assert words[4] == '1' and words[12] == '1'     # no residue pattern was needed
            yield question, int(words[10]), int(words[3]) - int(words[11])


def colours(binary, first, last):
    different, least = 0, 10 ** 9
    for n in range(first, last + 1):
        stored = list(questions(n))
        answers = run([binary], ''.join(' '.join(map(str, q)) + '\n' for q, _, _ in stored))
        answers = [line.split() for line in answers.splitlines()]
        assert [tuple(map(int, a[:7])) for a in answers] == [q for q, _, _ in stored]
        excluded = same = 0
        for words, (_, candidates, _) in zip(answers, stored):
            excluded += words[-1] == 'excluded'
            same += int(words[8]) == candidates
            least = min(least, int(words[12]) - int(words[10]))
        different += 2 * len(stored) - excluded - same
        print(f'order {n} questions {len(stored)} excluded {excluded} same candidates {same}')
    print('least margin', least, 'colours')
    return different


if __name__ == '__main__':
    kind, program, low, high = sys.argv[1:5]
    failed = {'positions': positions, 'colours': colours}[kind](program, int(low), int(high))
    print('different', failed)
    sys.exit(1 if failed else 0)
