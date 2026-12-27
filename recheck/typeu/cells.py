"""Print the cells that the author's twenties/cover.py defers to the "common labels" test.

A cell is a line `n c z q t p g limit`: order, pivot, residue modulo 6, number of quartets through the
common triple, least numbers of genuine rows (all, step one, larger steps) and the bound on crooked
rows that is needed. The cells and their limits come from the author's code in ../../checker/check,
which is imported and not changed. Only the five positions with deferred cells are run; the number
of cells at each is compared with logs/replay.log.
"""
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
PACKAGE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PACKAGE / 'checker' / 'check'))
from common import launch                    # noqa: E402
from four import meter, placements          # noqa: E402

LABELS = {'DF': 5, 'TF': 15}


def main():
    log = (PACKAGE / 'logs' / 'replay.log').read_text()
    expected = [(int(n), case, int(c), int(z), int(count)) for n, case, c, z, count in
                re.findall(r'^\[twenties\] fixed (\d+) (\w\w) (\d+) (\d+) (\d+)$', log, re.M)]
    assert len(expected) == 5
    with launch.rust(PACKAGE / 'checker' / 'check' / 'four' / 'graph.rs') as program:
        graph = placements.Graph(program)
        for n, case, c, z, count in expected:
            board = placements.Placement(graph, n, 5, c, z)
            pending = []
            for s in [5] if case == 'DF' else range(5, 9):
                board.close(case, s, placements.band(meter.grid(n, case, s, 6)), defer=pending.append)
            assert len(pending) == count, (n, case, c, z, len(pending), count)
            for t, p, g, limit in sorted(set(pending)):
                print(n, c, z, LABELS[case], t, p, g, limit)
        graph.close()


if __name__ == '__main__':
    main()
