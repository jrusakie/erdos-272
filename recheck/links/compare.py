"""Compare positions.cpp and colour.cpp with the stored evidence of the short computation.

usage: compare.py positions BINARY FIRST LAST     every surviving position in L<n>.pos
       compare.py corrected BINARY                the five questions changed by the correction
       compare.py colours BINARY N PART PARTS     every PARTS-th question L.* in L<n>.log
"""
import subprocess
import sys
from pathlib import Path

EVIDENCE = Path(__file__).resolve().parents[2] / 'short' / 'evidence' / 'geometry'
CORRECTED = ('L.23.9.11.0.2', 'L.27.8.13.0.2', 'L.27.9.13.0.2', 'L.27.10.13.0.2', 'L.27.11.13.0.2')


def run(command, text=None):
    return subprocess.run(command, input=text, capture_output=True, text=True, check=True).stdout


def positions(binary, first, last):
    found, totals = {}, {}
    for line in run([binary, first, last]).splitlines():
        words = line.split()
        if words[0] == 'order':
            totals[int(words[1])] = line
        else:
            n, h, w, s, rho, *least, _ = map(int, words)
            found[n, s, h, w, rho] = least
    different = 0
    for n, line in totals.items():
        stored, count = {}, 0
        for row in (EVIDENCE / f'L{n}.pos').read_text().splitlines():
            if row.startswith('end'):
                continue
            values = [int(v) for v in row.split()[1:]]
            count += 1
            if values[-1] >= 0:
                stored[tuple(values[:5])] = values[-3:]
        own = {k: v for k, v in found.items() if k[0] == n}
        wrong = [k for k in sorted(stored.keys() | own.keys()) if stored.get(k) != own.get(k)]
        different += len(wrong) + (count != int(line.split()[3]))
        print(line, '| stored positions', count, 'survivors', len(stored), 'different', len(wrong), *wrong[:3])
    return different


def questions(n):
    """(id, line, test) for every question without a further condition; test is the stored answer."""
    lines = (EVIDENCE / f'L{n}.log').read_text().splitlines()
    first = {}
    for line in lines:
        words = line.split()
        if words[0] == 'test' and words[4] == '1':
            first[words[1]] = words
    return [(w[0], line, first[w[0]]) for line in lines if (w := line.split())[0].startswith('L.')]


def answer(binary, chosen):
    """Colour the questions. Where the stored answer needed no residues, compare the counts too."""
    different = same = 0
    replies = run([binary], ''.join(line + '\n' for _, line, _ in chosen)).splitlines()
    assert len(replies) == len(chosen)
    for (name, _, test), reply in zip(chosen, replies):
        words = reply.split()
        assert words[0] == name
        excluded = words[-1] == 'excluded'
        equal = test[-1] != '1' or (words[2], words[4]) == (test[6], test[10])
        different += not excluded or not equal
        same += equal
        if len(chosen) < 10 or not excluded or not equal:
            print(reply, '| stored candidates', test[10], 'colours', test[11])
    print(f'{len(chosen)} questions, {sum(r.endswith("excluded") for r in replies)} excluded, '
          f'{sum(" pattern " in r for r in replies)} with residue patterns, {same} with the stored counts')
    return different


if __name__ == '__main__':
    kind, program, *rest = sys.argv[1:]
    if kind == 'positions':
        failed = positions(program, *rest)
    elif kind == 'corrected':
        failed = answer(program, [q for n in (23, 27) for q in questions(n) if q[0] in CORRECTED])
    else:
        order, part, parts = map(int, rest)
        failed = answer(program, questions(order)[part::parts])
    print('different', failed)
    sys.exit(1 if failed else 0)
