"""Random families of sets, as bit masks, in which any two sets meet in a nonempty AP."""
import random


def is_ap(x):
    if x == 0:
        return False
    x //= x & -x
    if x & (x - 1) == 0:
        return True
    rest = x - 1
    d, top = (rest & -rest).bit_length() - 1, x.bit_length() - 1
    return top % d == 0 and x == ((1 << top + d) - 1) // ((1 << d) - 1)


def progression(a, d, k):
    return sum(1 << a + i * d for i in range(k))


def crooked_or_not(n, steps, largest, extra):
    """A random progression with a few further sites."""
    d = random.choice(steps)
    k = random.randint(3, min(largest, (n - 1) // d + 1))
    x = progression(random.randrange(n - (k - 1) * d), d, k)
    for _ in range(random.choice(extra)):
        x |= 1 << random.randrange(n)
    return x


def greedy(weighted):
    """Take the rows (weight, row) in increasing order while the family stays legal."""
    family, seen = [], set()
    for _, x in sorted(weighted):
        if x not in seen and all(is_ap(x & y) for y in family):
            family.append(x)
        seen.add(x)
    return family
