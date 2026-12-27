"""Compile and run the programs of recheck/ and compare their output with recheck/expected/.

usage: python3 -B recheck/run.py [--list] [--only THEME[/STEP]] [--jobs N] [--full]

Without --full only the steps that are not marked `full` run. The steps marked `rustc` also need the
Rust compiler, because they start programs of the checker. CXX selects the C++ compiler.
"""
import argparse
import lzma
import os
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CHECK = 'checker/check'


class Step(NamedTuple):
    name: str         # theme/step
    seconds: int      # processor time that was measured
    full: bool
    commands: tuple   # a .cpp or .rs file stands for its program, <file is the standard input

    @property
    def expected(self):
        return HERE / 'expected' / (self.name.replace('/', '-') + '.txt')

    @property
    def rust(self):
        return any('certificates.py' in c or 'families.py' in c or '.rs' in c for c in self.commands)

    def sources(self):
        return {w for c in self.commands for w in c.split() if w.endswith(('.cpp', '.rs'))}


STEPS = []


def add(name, seconds, *commands, full=False):
    STEPS.append(Step(name, seconds, full, commands))


CONTROLS = ('two 1', 'nested 1', 'missing 1', 'assigned 1', 'nested-units 1', 'marks 1',
            'radial 1', 'radial 2', 'radial 3')
TESTS = ('one', 'two', 'nested', 'missing', 'group', 'assigned', 'nested-units', 'marks', 'radial')

add('star/finite', 7, 'star/finite.cpp')
add('star/finite-control', 7, 'star/finite.cpp lower')
add('reserved/search', 40, *(f'reserved/search.cpp {t}' for t in TESTS))
add('reserved/search-control', 40, *(f'reserved/search.cpp {t}' for t in CONTROLS))
add('reserved/strips', 1, 'reserved/strips.py')
add('reserved/common_rows', 1, 'reserved/common_rows.py')

add('pairs/positions-13-22', 37, 'pairs/compare.py positions pairs/positions.cpp 13 22')
for order, seconds in ((23, 25), (24, 37), (25, 60), (26, 88), (27, 139)):
    add(f'pairs/positions-{order}', seconds,
        f'pairs/compare.py positions pairs/positions.cpp {order} {order}', full=True)
add('pairs/positions-28', 200, 'pairs/positions.cpp 28 28 common', full=True)
add('pairs/colour', 9, 'pairs/compare.py colours pairs/colour.cpp 21 27')

data = f'{CHECK}/twenties/data'
add('twenties/certificates', 17,
    *(f'twenties/certificates.cpp {n} price <{data}/price{n}-0.xz' for n in range(20, 23)),
    *(f'twenties/certificates.cpp {n} supports <{data}/supports{n}-0.xz' for n in range(21, 28)))
add('twenties/occupancy', 1, *(f'twenties/occupancy.cpp {n} <{CHECK}/five/rows{n}.xz' for n in range(20, 28)))
for name in ('moments', 'words', 'projection', 'small_linear', 'labels'):
    add(f'twenties/{name}', 1, f'twenties/{name}.py')
add('twenties/three_triples-part', 10, 'twenties/three_triples.cpp 21 0 10')
for order, seconds in ((21, 91), (22, 115), (23, 145), (24, 160), (25, 190), (26, 213), (27, 240)):
    add(f'twenties/three_triples-{order}', seconds, f'twenties/three_triples.cpp {order}', full=True)

add('links/positions-13-21', 2, 'links/compare.py positions links/positions.cpp 13 21')
for order, seconds in ((22, 2), (23, 2), (24, 4), (25, 5), (26, 7), (27, 10)):
    add(f'links/positions-{order}', seconds,
        f'links/compare.py positions links/positions.cpp {order} {order}', full=True)
add('links/colour-corrected', 14, 'links/compare.py corrected links/colour.cpp')
add('links/colour-21', 1, 'links/compare.py colours links/colour.cpp 21 0 20')
for order, seconds in ((22, 4), (23, 8), (24, 74), (25, 274), (26, 18), (27, 24)):
    add(f'links/colour-{order}', seconds, f'links/compare.py colours links/colour.cpp {order} 0 40', full=True)

add('catalogues/prefixes', 65, 'catalogues/compare.py prefixes catalogues/prefixes.cpp')
add('catalogues/prefixes-slow', 138, 'catalogues/compare.py prefixes catalogues/prefixes.cpp slow', full=True)
add('catalogues/prefixes-unpruned', 20, 'catalogues/compare.py unpruned catalogues/prefixes.cpp')
add('catalogues/prefixes-unpruned-slow', 56, 'catalogues/compare.py unpruned catalogues/prefixes.cpp slow',
    full=True)
add('catalogues/census', 3, 'catalogues/compare.py census catalogues/census.cpp')
add('catalogues/census-checker', 5,
    f'catalogues/compare.py census catalogues/census.cpp {CHECK}/twenties/census.rs', full=True)

add('large/thresholds-15-90', 7, 'large/thresholds.cpp 15 90')
for first, last, seconds in ((91, 110, 42), (111, 125, 96), (126, 140, 195), (141, 151, 124), (152, 299, 11)):
    add(f'large/thresholds-{first}-{last}', seconds, f'large/thresholds.cpp {first} {last}', full=True)
add('large/weights', 19, 'large/weights.py 100000')
add('large/bridge', 24, 'large/bridge.py 3000')
add('large/corners', 46, f'large/corners.py {CHECK}/large/corners.rs 870 3100', full=True)
add('large/families', 37, 'large/families.py 100', full=True)
for name, first, last, seconds in (
        ('lower', 80, 87, 174), ('lower', 88, 95, 133), ('lower', 96, 102, 115), ('nearby', 152, 152, 40),
        ('middle', 201, 201, 51), ('middle', 240, 240, 148), ('middle', 248, 248, 106),
        ('center', 250, 250, 107), ('center', 298, 298, 212)):
    add(f'large/certificates-{first}', seconds,
        f'large/certificates.py large/values.cpp {name} {first} {last}', full=True)

# The other certificates of Section 22 up to n = 299, eight in one step.
for name, seconds, orders in (
        ('inner', 585, (103, 105, 107, 109, 111, 113, 115, 117)),
        ('inner', 447, (119, 121, 122, 124, 126, 128, 130, 131)),
        ('inner', 481, (133, 135, 137, 139, 141, 142, 144, 146)),
        ('inner', 132, (148, 150)),
        ('nearby', 621, (153, 155, 157, 159, 161, 163, 165, 167)),
        ('nearby', 560, (169, 171, 173, 175, 177, 179, 181, 183)),
        ('nearby', 585, (185, 187, 189, 191, 193, 195, 197, 199)),
        ('middle', 699, (202, 204, 206, 208, 210, 212, 214, 216)),
        ('middle', 643, (218, 220, 222, 224, 226, 228, 230, 232)),
        ('middle', 588, (234, 236, 238, 242, 244, 246)),
        ('center', 1108, (252, 254, 256, 258, 260, 262, 264, 266)),
        ('center', 1096, (268, 270, 272, 274, 276, 278, 280, 282)),
        ('center', 1591, (284, 286, 288, 290, 292, 294, 296))):
    add(f'large/certificates-{orders[0]}-{orders[-1]}', seconds,
        *(f'large/certificates.py large/values.cpp {name} {n} {n}' for n in orders), full=True)


def locate(word):
    return HERE / word if (HERE / word).exists() else ROOT / word


def compile_source(source, folder):
    program = Path(folder) / source.replace('/', '-').rsplit('.', 1)[0]
    if source.endswith('.rs'):
        command = ['rustc', '--edition=2021', '-O', '-C', 'overflow-checks=yes', '-o', program, locate(source)]
    else:
        command = [*os.environ.get('CXX', 'c++').split(), '-std=c++17', '-O2', '-o', program, locate(source)]
    subprocess.run(command, check=True)
    return source, str(program)


def execute(step, programs):
    """The output of all commands, each after a line with the command."""
    output = ''
    for command in step.commands:
        words = command.split()
        data = lzma.decompress(locate(words.pop()[1:]).read_bytes()) if '<' in command else b''
        line = [programs.get(w, w) for w in words]
        if words[0].endswith('.py'):
            line = [sys.executable, '-B', str(HERE / words[0]), *line[1:]]
        result = subprocess.run(line, input=data, stdout=subprocess.PIPE, cwd=ROOT)
        output += f'$ {command}\n{result.stdout.decode()}'
        if result.returncode or not result.stdout.strip():
            return output, f'exit code {result.returncode}' if result.returncode else 'no output'
    return output, None


def check(step, programs):
    start = time.monotonic()
    output, problem = execute(step, programs)
    if problem is None and not step.expected.exists():
        problem = 'no expected output'
    elif problem is None and output != step.expected.read_text():
        problem = 'different output'
    return output, problem, time.monotonic() - start


def main():
    parser = argparse.ArgumentParser(description='Run the programs of recheck/.')
    parser.add_argument('--list', action='store_true', help='list the steps and stop')
    parser.add_argument('--only', metavar='THEME[/STEP]', help='one theme or one step')
    parser.add_argument('--jobs', type=int, default=2, metavar='N', help='steps at the same time (2)')
    parser.add_argument('--full', action='store_true', help='include the long steps')
    options = parser.parse_args()
    steps = [s for s in STEPS if options.only in (None, s.name, s.name.split('/')[0])]
    if not steps:
        parser.error(f'unknown step {options.only}')
    if options.list:
        for s in steps:
            print(f'{s.name:36}{s.seconds:5} s  {"full" if s.full else "    "}  {"rustc" if s.rust else ""}'.rstrip())
        return 0
    steps = [s for s in steps if options.full or not s.full or s.name == options.only]
    if not steps:
        parser.error(f'all steps of {options.only} need --full')
    if any(s.rust for s in steps) and shutil.which('rustc') is None:
        print('RECHECK FAIL: rustc is not on the path')
        return 1
    failures = 0
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(max(1, options.jobs)) as pool:
        sources = sorted({source for s in steps for source in s.sources()})
        programs = dict(pool.map(lambda source: compile_source(source, folder), sources))
        waiting = {pool.submit(check, s, programs): s for s in sorted(steps, key=lambda s: -s.seconds)}
        for done in as_completed(waiting):
            step, (output, problem, seconds) = waiting[done], done.result()
            print(f'{"FAIL" if problem else "ok  "} {step.name} ({seconds:.0f} s)', flush=True)
            if problem:
                failures += 1
                print(f'{problem}; the output ends with:\n' + '\n'.join(output.splitlines()[-15:]), flush=True)
    print(f'RECHECK FAIL {failures} of {len(steps)} programs' if failures
          else f'RECHECK PASS {len(steps)} programs')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
