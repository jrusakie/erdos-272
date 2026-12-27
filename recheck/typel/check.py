"""Run the programs of this directory. See README.md.

usage: check.py [--all] [--jobs N] [STEP ...]        steps: five pricing seven boxes closing (default: all)

--all adds the long commands: the remaining orders of "seven" and "boxes", and the cases F, D and V of
"closing". N commands run at the same time (default 2). The commands marked "control" must report a
failure. The times go to the standard error. The last line starts with PASS or FAIL. rustc is needed,
because some imported modules of the author start his Rust programs.
"""
import argparse
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

from tools import HERE, build

CPP = ('rows', 'simple', 'bill', 'gains', 'gaps', 'colour')
# (command, whether it needs --all)
COMMANDS = {
    'five': [('occupancy.py six', 0), ('occupancy.py control', 0), ('occupancy.py quintuples', 0), ('simple', 0),
             ('simple control', 0)],
    'pricing': [('pricing.py gains', 0), ('pricing.py families', 0), ('pricing.py debits', 0), ('pricing.py prefix', 0),
                ('pricing.py control', 0)],
    'seven': [('seven.py 50 55', 0), ('seven.py 50 50 control', 0), ('seven.py 56 67', 1), ('seven.py 68 79', 1)],
    'boxes': [('geometry.py counts', 0), ('geometry.py weights', 0), ('geometry.py covered', 0),
              ('geometry.py quartets', 0), ('geometry.py control', 0), ('boxes.py 28 50', 0), ('boxes.py 79', 1),
              ('boxes.py 79 control', 1)],
    'closing': [('closing.py A 0 24', 0), ('closing.py A 24 24 control', 0), ('closing.py FD 0 24', 1),
                ('closing.py V 0 24 5,6,7,8', 1), ('closing.py V 23 24 9,10,11,12,13', 1),
                ('closing.py V 20 22 9,10,11,12,13', 1), ('closing.py V 0 19 9,10,11,12,13', 1)],
}


def execute(command, folder):
    words, start = command.split(), time.time()
    if words[0].endswith('.py'):
        words = [sys.executable, '-B', str(HERE / words[0]), *words[1:]]
    else:
        words[0] = os.path.join(folder, words[0])
    result = subprocess.run(words, stdout=subprocess.PIPE, text=True, env={**os.environ, 'PROGRAMS': folder})
    print(f'{command}: {time.time() - start:.0f} s', file=sys.stderr, flush=True)
    # After an exception the exit code is 1 too, but then the last line is neither PASS nor FAIL.
    control = 'control' in words
    last = result.stdout.splitlines()[-1:]
    good = result.returncode == control and last == ['FAIL' if control else 'PASS']
    return result, good


def main():
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument('--all', action='store_true')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('steps', nargs='*')
    options = parser.parse_args()
    if set(options.steps) - set(COMMANDS):
        parser.error('unknown step')
    commands = [c for step in options.steps or COMMANDS for c, long in COMMANDS[step] if options.all or not long]
    failed = 0
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(options.jobs) as pool:
        for name in CPP:
            build(name, folder)
        for command, (result, good) in zip(commands, pool.map(lambda c: execute(c, folder), commands)):
            print(f'{"ok   " if good else "WRONG"} {command}{" (must fail)" if "control" in command else ""}')
            print(''.join(f'  {line}\n' for line in result.stdout.splitlines()), end='', flush=True)
            failed += not good
    print(f'{"FAIL" if failed else "PASS"} typel: {len(commands)} commands, {failed} not as expected')
    return 1 if failed else 0


if __name__ == '__main__':
    raise SystemExit(main())
