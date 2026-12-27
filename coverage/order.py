"""The order in which the results of the article are used, checked for cycles.

GRAPH was entered by hand: for every result and range of n, the results it uses and the place
in checker/article where it uses them. The program checks that

  1. every cited line exists and contains the expected reference or phrase;
  2. the graph has no cycle, and prints one order of proof;
  3. the test can fail: two wrong uses, added on purpose, are each reported as a cycle.

It does not check that the hand-made list of uses is complete. With --references it also prints
every other reference to one of these results, for a reader who wants to do so.
"""
import re
import sys
from pathlib import Path

ARTICLE = Path(__file__).resolve().parents[1] / 'checker' / 'article'

# The text that a citation must show: the label of the result, unless a citation gives another.
LABEL = {
    'common': 'lem:common', 'bridge': 'lem:bridge', 'star': 'lem:star', 'initial': 'initial:bound',
    'reserved': 'three:reserved', 'palette': 'five:palette', 'gain6': 'six:gain6',
    'prefix': 'six:prefix', 'pair': 'five:pair', 'centre3': 'teen:centre',
    'multi': 'pairs:multiple', 'shortpair': 'three:shortpair', 'U': 'pairs:bound',
    'center': 'three:center', 'lower': 'four:lower', 'five(1)': 'five:bound',
    'five(2)': 'five:bound', 'reserve': 'twenties:reserve', 'commonpair': 'twenties:commonpair',
    'shortlinks': 'three:shortlinks', 'shortstar': 'three:shortstar', 'four': 'four:bound',
    'six': 'six:bound', 'large': 'large:bound',
}

# result: [(used result, file:line[, text on that line])]
GRAPH = {
    'common': [], 'bridge': [], 'reserved': [], 'palette': [], 'gain6': [], 'prefix': [],
    'pair': [], 'reserve 20-23': [],
    'initial 1-12': [('common', 'initial.tex:82')],
    'star 15+': [('common', 'star.tex:47'), ('bridge', 'star.tex:51')],
    'centre3': [('U 13-27', 'teen.tex:8')],
    'multi 13-27': [('common', 'pairs.tex:10', 'no common point')],
    'shortpair 13-27': [('multi 13-27', 'three/links.tex:626'), ('common', 'three/links.tex:629')],
    'U 13-27': [
        ('initial 1-12', 'pairs.tex:7'), ('multi 13-27', 'pairs.tex:177'),
        ('shortpair 13-27', 'pairs.tex:180')],
    'U 28-51': [('star 15+', 'pairs.tex:692'), ('reserved', 'pairs.tex:873')],
    'center 52+': [('star 15+', 'three/links.tex:72'), ('reserved', 'three/links.tex:223')],
    'U 52+': [('center 52+', 'pairs.tex:677'), ('star 15+', 'pairs.tex:931', 'star:root')],
    'center 28-51': [
        ('U 28-51', 'three/links.tex:375'), ('star 15+', 'three/links.tex:72'),
        ('reserved', 'three/links.tex:223')],
    'T 13-19': [('U 13-27', 'teen.tex:8'), ('centre3', 'teen.tex:15')],
    'lower 24-27': [('common', 'four.tex:31')],
    'five(1) 20-36': [
        ('common', 'five/final.tex:117', 'a strict family'), ('bridge', 'five/final.tex:69')],
    'commonpair 24-27': [('pair', 'twenties/centre.tex:19')],
    'L 20-27': [
        ('five(1) 20-36', 'twenties/centre.tex:129'), ('reserve 20-23', 'twenties/centre.tex:129'),
        ('pair', 'twenties/centre.tex:121'), ('lower 24-27', 'twenties/centre.tex:122'),
        ('commonpair 24-27', 'twenties/centre.tex:126')],
    'shortlinks 20-27': [('U 13-27', 'three/links.tex:627'), ('common', 'three/links.tex:629')],
    'shortstar 20-27': [
        ('common', 'three/positions.tex:428'), ('bridge', 'three/positions.tex:430')],
    'T 20-27': [
        ('U 13-27', 'twenties.tex:14'), ('reserve 20-23', 'twenties/centre.tex:135'),
        ('bridge', 'twenties/centre.tex:139', 'bridge:triple'),
        ('lower 24-27', 'twenties/centre.tex:144'), ('commonpair 24-27', 'twenties/centre.tex:145'),
        ('centre3', 'twenties/centre.tex:154'), ('shortlinks 20-27', 'twenties/links.tex:40'),
        ('shortstar 20-27', 'twenties/links.tex:44')],
    'T 28-51': [
        ('U 28-51', 'three.tex:51'), ('center 28-51', 'three.tex:55'),
        ('bridge', 'three/thresholds.tex:26')],
    'T 52+': [
        ('U 52+', 'three.tex:51'), ('center 52+', 'three.tex:55'),
        ('bridge', 'three/thresholds.tex:26')],
    'five(2) 37-79': [
        ('common', 'five/seven.tex:4'), ('bridge', 'five/seven.tex:4'), ('gain6', 'five/seven.tex:8'),
        ('prefix', 'five/seven.tex:9'), ('palette', 'five/seven.tex:24')],
    'four 28-79': [
        ('common', 'four.tex:31'), ('bridge', 'four.tex:47'), ('gain6', 'four.tex:58'),
        ('prefix', 'four.tex:59'), ('palette', 'four.tex:62'), ('five(1) 20-36', 'four.tex:233')],
    'six 37-79': [
        ('bridge', 'six.tex:427'), ('gain6', 'six.tex:1247'), ('prefix', 'six.tex:1005')],
    'large 80-999': [('common', 'large.tex:1625'), ('bridge', 'large.tex:1627')],
    'main 1-999': [
        ('initial 1-12', 'join.tex:19'), ('U 13-27', 'join.tex:21'), ('U 28-51', 'join.tex:21'),
        ('U 52+', 'join.tex:21'), ('T 13-19', 'join.tex:22', 'teen:bound'),
        ('T 20-27', 'join.tex:23', 'twenties:bound'), ('L 20-27', 'join.tex:23', 'twenties:bound'),
        ('T 28-51', 'join.tex:25', 'three:bound'), ('T 52+', 'join.tex:25', 'three:bound'),
        ('five(1) 20-36', 'join.tex:40'), ('five(2) 37-79', 'join.tex:41'),
        ('four 28-79', 'join.tex:41'), ('six 37-79', 'join.tex:41'), ('large 80-999', 'join.tex:42')],
}


def check_citations():
    """Return the citations whose line does not show the expected text."""
    wrong = []
    for result, uses in GRAPH.items():
        for used, place, *text in uses:
            name, number = place.split(':')
            lines = (ARTICLE / name).read_text().splitlines()
            wanted = text[0] if text else '{' + LABEL[used.split()[0]] + '}'
            if used not in GRAPH or int(number) > len(lines) or wanted not in lines[int(number) - 1]:
                wrong.append(f'{result} <- {used} [{place}]: expected {wanted!r}')
    return wrong


def sort(extra=()):
    """Return (order, None), or (None, cycle). `extra` lists additional (result, used) pairs."""
    uses = {v: [u[0] for u in GRAPH[v]] + [w for x, w in extra if x == v] for v in GRAPH}
    order, state = [], {}

    def visit(v, path):
        if state.get(v) == 'open':
            return path[path.index(v):] + [v]
        if v in state:
            return None
        state[v] = 'open'
        for w in uses[v]:
            cycle = visit(w, path + [v])
            if cycle:
                return cycle
        state[v] = 'done'
        order.append(v)
        return None

    for v in uses:
        cycle = visit(v, [])
        if cycle:
            return None, cycle
    return order, None


def other_references():
    """References in the article to one of the results, at lines that GRAPH does not cite."""
    cited = {place for uses in GRAPH.values() for _, place, *_ in uses}
    for path in sorted(ARTICLE.rglob('*.tex')):
        for number, line in enumerate(path.read_text().splitlines(), 1):
            place = f'{path.relative_to(ARTICLE)}:{number}'
            for label in re.findall(r'ref\{([^}]*)\}', line):
                if label in LABEL.values() and place not in cited:
                    yield place, label


def main():
    failed = False
    for message in check_citations():
        print('WRONG CITATION', message)
        failed = True
    order, cycle = sort()
    if cycle:
        print('CYCLE', ' -> '.join(cycle))
        return 1
    for number, v in enumerate(order, 1):
        uses = ', '.join(f'{u[0]} [{u[1]}]' for u in GRAPH[v])
        print(f'{number:2d}. {v:17s} <- {uses or "(general lemmas only)"}')
    for wrong in (('U 28-51', 'center 28-51'), ('multi 13-27', 'shortlinks 20-27')):
        cycle = sort([wrong])[1]
        print(f'control: "{wrong[0]} uses {wrong[1]}" gives',
              'the cycle ' + ' -> '.join(cycle) if cycle else 'NO CYCLE')
        failed |= not cycle
    if '--references' in sys.argv[1:]:
        for place, label in other_references():
            print('also', place, label)
    if failed:
        return 1
    print(f'PASS order: {len(GRAPH)} results, {sum(map(len, GRAPH.values()))} uses, no cycle')
    return 0


if __name__ == '__main__':
    sys.exit(main())
