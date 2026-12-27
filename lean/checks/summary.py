#!/usr/bin/env python3
"""Write REPORTS/REPORT.md and REPORTS/report.json from the phases actually run.

usage: summary.py REPORTS

A phase without a row in status.tsv is reported as not run. The exit code is 0
only if every phase ran and its last run ended with code 0.
"""
import json
from pathlib import Path
import platform
import re
import sys

PHASES = ['clean', 'sources', 'scan', 'prepare', 'build', 'axioms', 'comparator', 'kernel', 'nanoda', 'controls',
          'fresh']
DECISIVE = ('NO COMPILED FILES', 'LEAN SOURCES OK', 'SCAN PASS', 'Lean (version', 'MATHLIB CACHE', 'PACKAGES PASS',
            'COMPILED', 'Built=', 'Build completed', 'STATEMENTS PASS', 'INVENTORY', 'THEOREMS', 'AXIOM AUDIT PASS',
            'CLOSURE Erdos272.Summary', 'AXIOMS Erdos272.Summary', 'COMPARATOR PASS', 'REGENERATED', 'REPLAY PASS',
            'NANODA PASS', 'CONTROLS PASS', 'FRESH PASS')
FAILURE = re.compile(r'(\w+ )?FAIL |error:|uncaught exception')


def main():
    reports = Path(sys.argv[1])
    status = reports / 'status.tsv'
    rows = {}
    if status.exists():
        for line in status.read_text(encoding='utf-8').splitlines():
            name, start, seconds, peak, code = line.split('\t')
            rows[name] = {'utc_start': start, 'seconds': float(seconds), 'peak_mib': int(peak), 'exit': int(code)}
    out = ['# Lean checks', '', f'System: {platform.system()} {platform.machine()}', '',
           '| Phase | Result | Seconds | Peak MiB | UTC start |', '|---|---|---:|---:|---|']
    results, facts = {}, []
    for name in PHASES + sorted(set(rows) - set(PHASES)):
        row = rows.get(name)
        result = 'not run' if row is None else 'passed' if row['exit'] == 0 else f'FAILED, exit {row["exit"]}'
        results[name] = dict(row or {}, result=result)
        out.append(f'| {name} | {result} | ' + (f'{row["seconds"]:.0f} | {row["peak_mib"]} | {row["utc_start"]} |'
                                                if row else '| | |'))
        log = reports / (name + '.log')
        if row and log.exists():
            facts += [line for line in log.read_text(encoding='utf-8', errors='replace').splitlines()
                      if line.startswith(DECISIVE) or FAILURE.match(line)]
    complete = all(results[name]['result'] == 'passed' for name in PHASES) and set(rows) <= set(PHASES)
    verdict = 'Every phase ran and passed.' if complete else 'Not every phase ran and passed.'
    environment = reports / 'environment.txt'
    system = environment.read_text(encoding='utf-8').splitlines() if environment.exists() else []
    manifest = json.loads((Path(__file__).resolve().parents[1] / 'lake-manifest.json').read_text(encoding='utf-8'))
    packages = {p['name']: p['rev'] for p in manifest['packages']}
    out += ['', verdict, '', '```text', *facts, '```', '', '| Pinned package | Revision |', '|---|---|']
    out += [f'| {name} | `{rev}` |' for name, rev in packages.items()]
    out += ['', '```text', *system, '```', '']
    (reports / 'REPORT.md').write_text('\n'.join(out), encoding='utf-8')
    (reports / 'report.json').write_text(
        json.dumps({'complete': complete, 'phases': results, 'lines': facts, 'packages': packages, 'environment': system}, indent=2) + '\n', encoding='utf-8')
    print('\n'.join(out))
    return 0 if complete else 1


if __name__ == '__main__':
    sys.exit(main())
