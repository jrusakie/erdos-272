"""repeat:words (repeat.tex): five disjoint pairs, rows that choose one site from each pair.

A row is a word in {0,1}^5. Two rows meet where their words agree, and this set must be a nonempty
AP. Which sets of three or four positions can be APs is read from real five-element sets: all
quintuples 0 = a0 < ... < a4 <= W. The list of patterns does not grow after W = 16, which is a check and
not a proof that it is complete. An exact search then finds the largest family.
"""
from itertools import combinations, permutations

FULL = 31


def is_ap(values):
    return all(b - a == values[1] - values[0] for a, b in zip(values, values[1:]))


def patterns(width):
    """For each quintuple the sets of 3 or 4 indices that are APs, as a bit set of bit sets."""
    found = set()
    for rest in combinations(range(1, width + 1), 4):
        row = (0,) + rest
        found.add(sum(1 << sum(1 << i for i in chosen) for k in (3, 4)
                      for chosen in combinations(range(5), k) if is_ap([row[i] for i in chosen])))
    return found


def permuted(pattern, order):
    return sum(1 << sum(1 << order[i] for i in range(5) if s >> i & 1)
               for s in range(32) if pattern >> s & 1)


def search(allowed, target):
    """Is there a family of `target` words? Returns the answer, the largest family, the nodes."""
    with_set = {s: frozenset(i for i, p in enumerate(allowed) if p >> s & 1)
                for s in range(32) if s.bit_count() in (3, 4)}
    everything = frozenset(range(len(allowed)))
    largest = nodes = 0

    def add(chosen, word):
        """Add a word: each word keeps the patterns that allow all its sets of agreement."""
        out, own = [], everything
        for other, left in chosen:
            agree = FULL & ~(word ^ other)
            if not agree:
                return None
            if agree in with_set:
                left, own = left & with_set[agree], own & with_set[agree]
                if not left or not own:
                    return None
            out.append((other, left))
        return out + [(word, own)]

    def possible(chosen, word):
        own = everything
        for other, left in chosen:
            agree = FULL & ~(word ^ other)
            if agree in with_set:
                own &= with_set[agree]
                if not own or not left & with_set[agree]:
                    return False
        return True

    def extend(chosen, candidates):
        nonlocal largest, nodes
        nodes += 1
        largest = max(largest, len(chosen))
        if len(chosen) >= target:
            return True
        pairs = {min(c, FULL ^ c) for c in candidates}  # at most one word of each complementary pair
        if len(chosen) + len(pairs) < target:
            return False
        first = min(pairs)
        rest = [c for c in candidates if c not in (first, FULL ^ first)]
        for word in candidates:
            if word in (first, FULL ^ first):
                longer = add(chosen, word)
                if longer and extend(longer, [c for c in rest if possible(longer, c)]):
                    return True
        return extend(chosen, rest)

    return extend([(0, everything)], list(range(1, 31))), largest, nodes


def main():
    by_width = {w: patterns(w) for w in (8, 16, 24, 30)}
    print('patterns by width', {w: len(p) for w, p in by_width.items()})
    assert by_width[16] == by_width[24] == by_width[30]
    base = by_width[30]
    maximal = [p for p in base if not any(p != q and p & ~q == 0 for q in base)]
    allowed = sorted({permuted(p, order) for order in permutations(range(5)) for p in maximal})
    print('maximal patterns after permutation', len(allowed))
    answers = {}
    for target in (10, 11):
        answers[target], largest, _ = search(allowed, target)
        print(f'family of {target} words: {answers[target]}, largest family seen {largest}')
    return 0 if answers == {10: True, 11: False} else 1


if __name__ == '__main__':
    raise SystemExit(main())
