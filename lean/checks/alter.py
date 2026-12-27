#!/usr/bin/env python3
"""Alter an isolated copy of a source file for a negative control.

usage: alter.py CHANGE FILE

Of Explora/Conclusion.lean: none, removed, weakened, unfinished, assumed, unconditional.
Of checks/Challenge.lean: statement, definition.
"""
from pathlib import Path
import sys

PREMISE = '    (P : Plano.Pendiente) : ∀ n ≥ 1, maxArithInterCard n = erdos_272.answer n := by\n'
SMALL = '''/-- Orders settled in this package without any hypothesis. -/
theorem small (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 12) :
    maxArithInterCard n = erdos_272.answer n := by
'''


def once(text, old, new):
    if text.count(old) != 1:
        sys.exit('ALTER FAIL expected once: ' + old)
    return text.replace(old, new)


def main():
    change, path = sys.argv[1], Path(sys.argv[2])
    text = path.read_text(encoding='utf-8')
    if change == 'statement':
        text = once(text, '(hu : n ≤ 12)', '(hu : n ≤ 13)')
    elif change == 'definition':
        text = once(text, '∃ l > 0, (SetLike', '∃ l ≥ 0, (SetLike')
    elif change == 'unconditional':
        # The reduction without its premises. The same proof then leaves them as the open goal.
        text = once(text, PREMISE, PREMISE.replace('(P : Plano.Pendiente) ', ''))
        text = once(text, '  exact Plano.cierre P (by omega) (by omega)', '  refine Plano.cierre ?_ (by omega) (by omega)')
    elif change != 'none':
        head, tail = once(text, SMALL, '\0').split('\0')
        proof, end = tail.split('\nend Erdos272.Summary\n')
        end = once(end, '#print axioms Erdos272.Summary.small\n', '')
        new = {
            'removed': '',
            'weakened': SMALL.replace('n ≤ 12', 'n ≤ 10') + '  exact exact_ten hn hu\n',
            'unfinished': SMALL + '  sorry\n',
            'assumed': 'axiom shortcut (n : ℕ) : n ≤ 12 → maxArithInterCard n = erdos_272.answer n\n' + SMALL +
                       '  exact shortcut n hu\n',
        }[change]
        text = head + new + '\nend Erdos272.Summary\n' + end
    path.write_text(text, encoding='utf-8')
    print('ALTERED', path.name, change)


if __name__ == '__main__':
    main()
