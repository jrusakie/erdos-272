"""Run the checker on some ranges of a certificate and keep each value that enters an inequality."""
import lzma
import json
import sys
from pathlib import Path

CHECK = Path(__file__).resolve().parents[2] / 'checker' / 'check'
RECORDED = {
    'profiles': ('total', 'common', 'easy', 'vertex', 'overlap', 'lists', 'genuine', 'through', 'ordinary_max',
                 'nonunit_max', 'stock', 'cheap_label'),
    'near': ('cap',), 'root': ('bounds',), 'centers': ('losses',), 'triples': ('affine', 'refund'),
    'two': ('refund',), 'labels': ('upper', 'occupied'), 'pivot': ('cap',)}


def ranges(name, first, last):
    data = json.loads(lzma.decompress((CHECK / 'large' / f'{name}.xz').read_bytes()))
    return [item for item in data if first <= item[0] <= last]


def record(chosen):
    """{(function, arguments): value} for all calls that the checker makes on these ranges."""
    sys.path.insert(0, str(CHECK))
    from common import launch
    from five import marks
    from large import bounds, centers, check, labels, near, pivot, profiles, root, sites, tight, triples, two, vacant
    from six import prices
    values = {}

    def recorded(name, function):
        def call(*args, **options):
            result = function(*args, **options)
            values.setdefault((name, args + tuple(options.values())), result)
            return result
        return call

    class Recorder:
        """Stands for a module; only the calls made through the modules below are kept."""
        def __init__(self, module, name):
            self.module = module
            for f in RECORDED[name]:
                setattr(self, f, recorded(f'{name}.{f}', getattr(module, f)))

        def __getattr__(self, name):
            return getattr(self.module, name)

    bounds.pr = tight.pr = check.profiles = Recorder(profiles, 'profiles')
    bounds.near, bounds.root = Recorder(near, 'near'), Recorder(root, 'root')
    tight.centers = check.centers = Recorder(centers, 'centers')
    bounds.triples = tight.triples = Recorder(triples, 'triples')
    tight.two, bounds.labels = Recorder(two, 'two'), Recorder(labels, 'labels')
    check.pivot = Recorder(pivot, 'pivot')
    vacant.raw = recorded('vacant.raw', vacant.raw)
    tight.distinguished = recorded('tight.distinguished', tight.distinguished)
    marks.profile = recorded('marks.profile', marks.profile)
    prices.extra = recorded('prices.extra', prices.extra)
    income, bound = tight.ceiling_t, sites.bound

    def ceiling(z, k, u, v, facts, use_chain):
        result = income(z, k, u, v, facts, use_chain)
        values.setdefault(('ceiling_t', (z.n, k, u, v, tuple(facts.get(('upper', k), ())), use_chain)), result)
        return result

    class Sites:
        @staticmethod
        def bound(z, key):
            return values.setdefault(('sites.bound', (tuple(z), key)), bound(z, key))

    tight.ceiling_t, bounds.sites = ceiling, Sites
    for item in chosen:
        check.records([item], item[0], item[1])
    launch.finish()
    return values
