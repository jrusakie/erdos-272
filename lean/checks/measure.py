#!/usr/bin/env python3
"""Run one phase, copy its output to a log and record time, memory and exit code.

usage: measure.py REPORTS NAME COMMAND...

The exit code is that of COMMAND. A row is appended to REPORTS/status.tsv:
name, UTC start, seconds, peak resident memory in MiB of the largest process,
exit code. The log is REPORTS/NAME.log.
"""
import datetime
from pathlib import Path
import platform
import resource
import subprocess
import sys
import time


def main():
    reports, name, command = Path(sys.argv[1]), sys.argv[2], sys.argv[3:]
    reports.mkdir(parents=True, exist_ok=True)
    start = datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')
    clock = time.monotonic()
    with (reports / (name + '.log')).open('wb') as log:
        process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        for line in process.stdout:
            log.write(line)
            log.flush()
            sys.stdout.buffer.write(line)
            sys.stdout.buffer.flush()
        code = process.wait()
    seconds = time.monotonic() - clock
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    peak /= 2**20 if platform.system() == 'Darwin' else 2**10
    if code < 0:
        code = 128 - code
    row = [name, start, f'{seconds:.1f}', f'{peak:.0f}', str(code)]
    with (reports / 'status.tsv').open('a', encoding='utf-8') as table:
        table.write('\t'.join(row) + '\n')
    print(f'PHASE {name} exit {code}, {seconds:.1f} s, peak {peak:.0f} MiB', flush=True)
    return code


if __name__ == '__main__':
    sys.exit(main())
