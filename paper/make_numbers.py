#!/usr/bin/env python3
"""Write numbers.tex from the logs of the package, so that no figure of the computation is typed by hand.

usage: python3 -I -B paper/make_numbers.py [--check]
With --check the file is not written, only compared.
"""
from pathlib import Path
import re, sys
root = Path(__file__).resolve().parent.parent
def num(v): return f'{int(v):,}'.replace(',', '{,}')
def fail(msg): sys.exit('make_numbers: ' + msg)
replay = (root/'logs'/'replay.log').read_text()
if 'All 13 verification stages passed.' not in replay: fail('incomplete replay')
stages = re.findall(r'^PASS (\w+) ([\d.]+) seconds (\d+) certificate files$', replay, re.M)
if len(stages) != 13: fail('stages')
use = dict(initial='orders 1--12', common='shared tests', bridge='Lemma 9.1', infinite='orders from 1000', star='Lemma 11.1',
           pairs='type U', teen='orders 13--19', twenties='orders 20--27', three='type T, \\emph{centre}', five='at least five sites',
           six='prefixes, six sites', four='type L, $m=4$', large='type L from order 80')
def sec(v): return f'{float(v):,.1f}'.replace(',', '{,}')
cells = [f'\\sid{{{a}}} & {use[a]} & {sec(b)} & {c}' for a, b, c in stages]
half = (len(cells) + 1)//2
rows = [cells[i] + ' & ' + (cells[i+half] if i + half < len(cells) else '& & &') + '\\\\' for i in range(half)]
total = float(re.search(r'^Elapsed ([\d.]+) seconds', replay, re.M)[1])
catalogues = len(re.findall(r'Checked shapes', replay))
mutations = (root/'protocol'/'mutations.log').read_text()
if 'PASS actual positive and adversarial worker checks' not in mutations: fail('mutations')
damaged = len(re.findall(r'^REJECT', mutations, re.M))
summary = (root/'short'/'summary.txt').read_text()
tab = {}
for kind in 'LP':
    head = summary.index('order placements', 0 if kind == 'L' else summary.index('total L'))
    part = summary[head:summary.index(f'total {kind}')].splitlines()[1:]
    tab[kind] = [list(map(int, r.split())) for r in part if r and r[0].isdigit()]
    if [r[0] for r in tab[kind]] != list(range(13, 28)): fail('orders ' + kind)
short = []
for p, l in zip(tab['P'], tab['L']):
    if p[9] < 1 or l[9] < 1: fail('margin')
    short.append(f'{p[0]} & {num(p[1])} & {num(p[3])} & {num(p[8])} & {p[9]} & {num(l[1])} & {num(l[2])} & {num(l[4])} & {num(l[8])} & {l[9]}\\\\')
def lean_checks():
    """Section 9.3, from logs/lean, the reports of one run of `bash lean/verify.sh all`."""
    logs = root/'logs'/'lean'
    if not (logs/'status.tsv').exists(): return '\\emph{(to be filled from logs/lean)}'
    status = {r.split('\t')[0]: r.split('\t') for r in (logs/'status.tsv').read_text().splitlines()}
    phases = 'clean sources scan prepare build axioms comparator kernel nanoda controls fresh'.split()
    if sorted(status) != sorted(phases) or any(r[4] != '0' for r in status.values()): fail('Lean phases')
    def minutes(name): return f'{float(status[name][2])/60:.0f}~min'
    def memory(name): return f'{int(status[name][3])/1024:.1f}~GB'
    def find(name, pattern):
        m = re.search(pattern, (logs/(name + '.log')).read_text(), re.M)
        if not m: fail(f'{name}: {pattern}')
        return m[1]
    theorems, closure = find('axioms', r'^THEOREMS (\d+) of this package'), find('axioms', r'^CLOSURE (\d+) declarations')
    built = find('build', r'Built=(\d+), Replayed=0')
    altered = int(find('controls', r'(\d+) altered inputs rejected')) + int(find('comparator', r'(\d+) altered statements rejected'))
    return f"""All checks were made in one run from a copy without compiled files. The logs, with times and memory, are in \\sid{{logs/lean}}.
\\begin{{enumerate}}[label=(\\arabic*),nosep]
\\item \\emph{{Compilation.}} All ${num(built)}$ modules of the package were compiled from source ({minutes('build')}), none was taken from a cache. Mathlib came compiled from its official cache.
\\item \\emph{{Statements and axioms.}} The types of the main theorems agree with a stored text. The ${num(theorems)}$ theorems of the package and everything they use, ${num(closure)}$ declarations, contain no axiom except the three. Only \\sid{{Plano.cierre}}, \\sid{{Plano.tramo_exacto}} and \\sid{{Summary.reduction}} use the premises.
\\item \\emph{{Kernels.}} Lean's kernel accepted these ${num(closure)}$ declarations again in an empty environment at trust level~$0$ ({minutes('kernel')}). The command {{\\footnotesize\\texttt{{leanchecker -{{}}-fresh}}}} did the same for a module that imports the whole package, with all of the imported part of Mathlib ({minutes('fresh')}, {memory('fresh')}). Nanoda, a kernel written by others in Rust, accepted an export of the ${num(closure)}$ declarations ({minutes('nanoda')}).
\\item \\emph{{Statement.}} The file \\sid{{lean/checks/Challenge.lean}} states three theorems without hypotheses in fifty lines. The command \\sid{{lake comparator}} confirms that the package proves exactly these.
\\item \\emph{{Altered inputs.}} ${altered}$ altered copies were rejected, each for the expected reason: a removed theorem, a weaker statement, the reduction without its premises, a changed definition, an unfinished proof, an added axiom, a wrong proof of $P\\to Q$ given to both kernels, a changed source file, and incomplete logs.
\\end{{enumerate}}"""
lean = lean_checks()
text = '% Written by make_numbers.py from logs/, protocol/ and short/. Do not edit.\n'
text += f'\\newcommand{{\\ReplaySeconds}}{{{num(round(total))}}}\n'
text += f'\\newcommand{{\\CatalogueCount}}{{{catalogues}}}\n\\newcommand{{\\MutationCount}}{{{damaged}}}\n'
text += '\\newcommand{\\StageTable}{\\begin{tabular}{@{}l@{\\ \\ }lrr@{\\quad}l@{\\ \\ }lrr@{}}\\toprule\n'
text += 'Stage & Subject & Time (s) & Files & Stage & Subject & Time (s) & Files\\\\\\midrule\n' + '\n'.join(rows) + '\n\\bottomrule\\end{tabular}}\n'
text += '\\newcommand{\\ShortTable}{\\begin{tabular}{@{}r@{\\quad}rrrr@{\\qquad}rrrrr@{}}\\toprule\n'
text += ' & \\multicolumn{4}{c}{Part \\ref{it:P}} & \\multicolumn{5}{c}{Parts \\ref{it:L2} and \\ref{it:L0}}\\\\\n'
text += '$n$ & Positions & Asked & Vertices & Margin & Positions & Left & Asked & Vertices & Margin\\\\\\midrule\n'
text += '\n'.join(short) + '\n\\bottomrule\\end{tabular}}\n'
text += '\\newcommand{\\LeanChecks}{' + lean + '}\n'
out = root/'paper'/'numbers.tex'
if '--check' in sys.argv:
    if out.read_text() != text: fail('numbers.tex differs from the logs')
    print('numbers.tex agrees with the logs')
else:
    out.write_text(text); print('wrote', out)
