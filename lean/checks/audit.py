#!/usr/bin/env python3
"""Read the graph written by Audit.lean, and check the export with Nanoda.

usage: audit.py graph SPEC WORK REPORTS
       audit.py export SPEC WORK EXPORTER
       audit.py nanoda SPEC WORK REPORTS CHECKER

graph   every expected declaration is present with its kind; no theorem of the package
        depends on an axiom outside propext, Classical.choice and Quot.sound; and only
        the theorems listed in CONDITIONAL depend on the structures of premises.
        Writes REPORTS/axioms-expected.tsv.
export  writes WORK/main.ndjson with `leanexport`, for all theorems of the package and
        everything they use.
nanoda  the export has exactly the declarations of the graph; Nanoda accepts it; Nanoda
        accepts the export cut after `Summary.small` and rejects the same input when the
        type of that theorem is replaced by `False`, or its proof by `True.intro`.
"""
from array import array
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SMALL, REDUCTION = 'Erdos272.Summary.small', 'Erdos272.Summary.reduction'
MAIN = [SMALL]
ROOT_MODULE = 'Explora.Conclusion'
LEAN = {'version': '4.36.0', 'githash': '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'}
# The structure of the 18 premises, and the structure of the 15 case statements that follow from them.
PREMISES = {'Erdos272.Plano.Pendiente', 'Erdos272.Plano.Hojas'}
# Expected theorems with one of them as a hypothesis. No other expected theorem may use them.
CONDITIONAL = {REDUCTION, 'Erdos272.Plano.cierre', 'Erdos272.Plano.tramo_exacto'}
PRINTED = [REDUCTION, SMALL, 'Erdos272.lower_bound', 'Erdos272.exact_8000', 'Erdos272.IsArithInterSet',
           'Erdos272.maxArithInterCard', 'Erdos272.erdos_272.answer', 'Set.IsAPOfLength', 'Set.IsAPOfLengthWith']


def need(condition, message):
    if not condition:
        sys.exit('AUDIT FAIL ' + message)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def rows(path):
    return [line.split('\t') for line in path.read_text(encoding='utf-8').splitlines()]


def expected(spec):
    table = {name: kind for kind, name in rows(spec / 'expected.tsv')}
    need(CONDITIONAL | set(MAIN) <= set(table), 'the main theorems must be expected')
    return table


def graph(spec, work, reports):
    nodes = rows(work / 'nodes.tsv')
    index = {name: i for i, (name, _, _) in enumerate(nodes)}
    need(len(index) == len(nodes), 'repeated declaration')
    local = (work / 'local.txt').read_text(encoding='utf-8').splitlines()
    modules = (spec / 'modules.txt').read_text(encoding='utf-8').split()
    inside = {n for n, m, _ in nodes if m in modules}
    need(inside <= set(local), 'local declarations')
    axioms = {n for n, _, k in nodes if k == 'axiom'}
    need(axioms == ALLOWED, 'axioms of the closure: ' + ', '.join(sorted(axioms)))
    for name, kind in expected(spec).items():
        need(name in index and name in set(local), 'missing declaration ' + name)
        need(nodes[index[name]][2] == kind, 'kind of ' + name)
    forward, backward, count = [array('I') for _ in nodes], [array('I') for _ in nodes], 0
    with (work / 'edges.tsv').open(encoding='utf-8') as f:
        for line in f:
            a, _, b = line.rstrip('\n').split('\t')
            forward[index[a]].append(index[b])
            backward[index[b]].append(index[a])
            count += 1

    def reach(table, start):
        todo, seen = [start], {start}
        while todo:
            for j in table[todo.pop()]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        return seen
    users = {a: reach(backward, index[a]) for a in ALLOWED}

    def used(name):
        return ','.join(sorted(a for a in ALLOWED if index[name] in users[a])) or '-'
    for name, kind in expected(spec).items():
        if kind != 'thm':
            continue
        names = {nodes[i][0] for i in reach(forward, index[name])}
        need(bool(PREMISES & names) == (name in CONDITIONAL), name + ' and the premises')
        print('CLOSURE', name, len(names), 'declarations,', len(names & inside), 'of this package,',
              'WITH PREMISES' if name in CONDITIONAL else 'without premises')
    (reports / 'axioms-expected.tsv').write_text(
        ''.join(k + '\t' + n + '\t' + used(n) + '\n' for n, k in expected(spec).items()), encoding='utf-8')
    for name in expected(spec):
        print('AXIOMS', name, used(name))
    print('KINDS', dict(sorted(Counter(k for _, _, k in nodes).items())))
    print('AXIOM AUDIT PASS', len(expected(spec)), 'expected,', len(inside), 'of the package,', len(nodes),
          'in the closure,', count, 'references')


def export(spec, work, exporter):
    modules = set((spec / 'modules.txt').read_text(encoding='utf-8').split())
    theorems = [n for n, m, k in rows(work / 'nodes.tsv') if m in modules and k == 'thm']
    # The names go to the program as arguments, so only those that no other theorem uses are given.
    used = set()
    with (work / 'edges.tsv').open(encoding='utf-8') as f:
        for line in f:
            a, _, b = line.rstrip('\n').split('\t')
            if a != b:
                used.add(b)
    names = MAIN + sorted(set(theorems) - used - set(MAIN))
    clock = time.monotonic()
    env = dict(os.environ, LEAN_ABORT_ON_PANIC='1')
    with (work / 'main.ndjson').open('wb') as out:
        code = subprocess.run([exporter, ROOT_MODULE, '--', *names], stdout=out, env=env).returncode
    need(code == 0, 'the exporter failed')
    print('EXPORT', len(names), 'requested of', len(theorems), 'theorems,', (work / 'main.ndjson').stat().st_size, 'bytes,',
          round(time.monotonic() - clock, 1), 's, exporter', digest(Path(exporter)))


def declarations(record):
    if 'inductive' in record:
        for group, kind in (('types', 'ind'), ('ctors', 'ctor'), ('recs', 'rec')):
            for item in record['inductive'][group]:
                yield kind, item
        return
    need(len(record) == 1, 'unknown record')
    (kind, item), = record.items()
    need(kind in ('thm', 'opaque', 'def', 'axiom', 'quot'), 'unknown declaration ' + kind)
    yield kind, item


def read_export(path):
    """Names and kinds, position of each main theorem, indices of False and True.intro."""
    names, found, cuts, constants = {0: ''}, {}, {}, {}
    with path.open('rb') as f:
        meta = json.loads(next(f))['meta']
        need(meta['lean'] == LEAN, 'the export comes from another Lean')
        print('FORMAT', json.dumps(meta, sort_keys=True))
        for number, line in enumerate(f, 1):
            if b'"ie":' in line:
                if len(constants) < 2 and b'"const":' in line:
                    record = json.loads(line)
                    name = names[record['const']['name']]
                    if name in ('False', 'True.intro'):
                        constants[name] = record['ie']
                continue
            if b'"il":' in line:
                continue
            record = json.loads(line)
            if 'in' in record:
                part = record.get('str', record.get('num'))
                prefix = names[part['pre']]
                last = str(part.get('str', part.get('i')))
                names[record['in']] = prefix + '.' + last if prefix else last
                continue
            for kind, item in declarations(record):
                name = names[item['name']]
                need(name not in found, 'exported twice ' + name)
                need(not item.get('isUnsafe', False) and item.get('safety', 'safe') == 'safe', 'unsafe ' + name)
                found[name] = kind
                if name in MAIN:
                    need(kind == 'thm' and len(constants) == 2, 'position of ' + name)
                    cuts[name] = (number, len(found), dict(constants))
    return found, cuts


def altered_input(path, name, cut, change):
    """The export up to the theorem, whose record is optionally changed."""
    with path.open('rb') as f:
        for number, line in enumerate(f):
            if number < cut:
                yield line
                continue
            record = json.loads(line)
            for field, value in change.items():
                need(record['thm'][field] != value, 'empty change')
                record['thm'][field] = value
            yield json.dumps(record, separators=(',', ':')).encode() + b'\n'
            return


def run_checker(checker, work, reports, tag, lines, printed=()):
    config = {'use_stdin': True, 'num_threads': 1, 'stack_size_bytes': 536870912,
              'permitted_axioms': sorted(ALLOWED), 'unpermitted_axiom_hard_error': True,
              'nat_extension': True, 'string_extension': True, 'print_success_message': True,
              'print_axioms': bool(printed)}
    if printed:
        config.update({'pp_declars': list(printed), 'pp_to_stdout': False,
                       'pp_output_path': str((reports / (tag + '.types.txt')).resolve()),
                       'pp_options': {'all': False, 'explicit': False, 'universes': False, 'notation': True,
                                      'proofs': False, 'indent': 2, 'width': 110, 'declar_sep': '\n\n'}})
        (reports / (tag + '.types.txt')).write_text('', encoding='utf-8')
    settings = work / (tag + '.json')
    settings.write_text(json.dumps(config, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    clock = time.monotonic()
    log = work / (tag + '.log')
    with log.open('wb') as sink:
        process = subprocess.Popen([checker, settings.resolve()], stdin=subprocess.PIPE, stdout=sink,
                                   stderr=subprocess.STDOUT, env=dict(os.environ, RUST_BACKTRACE='0'))
        try:
            for line in lines:
                process.stdin.write(line)
            process.stdin.close()
        except BrokenPipeError:
            pass
        code = process.wait()
    output = log.read_text(encoding='utf-8', errors='replace').strip()
    print('NANODA', tag, 'exit', code, round(time.monotonic() - clock, 1), 's:', ' '.join(output.split())[:260],
          flush=True)
    return code, output


def nanoda(spec, work, reports, checker):
    print('CHECKER', digest(Path(checker)))
    path = work / 'main.ndjson'
    found, cuts = read_export(path)
    nodes = {n: k for n, _, k in rows(work / 'nodes.tsv')}
    # Names with numeric parts are printed in guillemets by Lean and bare by the reader above.
    plain = {re.sub(r'«(\d+)»', r'\1', n): k for n, k in nodes.items()}
    need(set(found) == set(plain), 'inventories differ: ' + ' '.join(sorted(set(found) ^ set(plain))[:6]))
    need(found == plain, 'a declaration changes its kind')
    need({n for n, k in found.items() if k == 'axiom'} == ALLOWED, 'axioms in the export')
    print('EXPORT SHA256', digest(path), 'and', len(found), 'declarations, the same as in the graph')
    need(set(cuts) == set(MAIN), 'a main theorem is missing from the export')
    for name in MAIN:
        cut, count, constants = cuts[name]
        tag = 'small'
        code, output = run_checker(checker, work, reports, tag + '-intact', altered_input(path, name, cut, {}))
        need(code == 0 and output == f'Checked {count} declarations with no errors', 'intact input rejected')
        for field, value in (('type', 'False'), ('value', 'True.intro')):
            change = {field: constants[value]}
            code, output = run_checker(checker, work, reports, f'{tag}-altered-{field}',
                                       altered_input(path, name, cut, change))
            need(code != 0 and 'assertion failed: self.def_eq(u, v)' in output,
                 f'altered {field} of {name} not rejected for the expected reason')
            print('REJECTED', name, field, 'replaced by', value)
    with path.open('rb') as full:
        code, output = run_checker(checker, work, reports, 'nanoda', full, PRINTED)
    need(code == 0 and output == f'Checked {len(found)} declarations with no errors', 'the export was rejected')
    types = (reports / 'nanoda.types.txt').read_text(encoding='utf-8')
    headers = re.findall(r'^(?:theorem|def) ([^\s{]+?)(?:\.\{[^}]*\})? ', types, re.M)
    need(sorted(headers) == sorted(PRINTED), 'printed declarations ' + repr(headers))
    print('NANODA PASS', len(found), 'declarations, 2 altered inputs rejected')


if __name__ == '__main__':
    mode, args = sys.argv[1], sys.argv[2:]
    if mode == 'graph' and len(args) == 3:
        graph(*map(Path, args))
    elif mode == 'export' and len(args) == 3:
        export(Path(args[0]), Path(args[1]), args[2])
    elif mode == 'nanoda' and len(args) == 4:
        nanoda(Path(args[0]), Path(args[1]), Path(args[2]), args[3])
    else:
        sys.exit(__doc__)
