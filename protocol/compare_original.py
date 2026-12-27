#!/usr/bin/env python3
"""Show that checker/ is O'Keefe's version 1 supplement plus protocol.diff, and nothing else.

usage: python3 protocol/compare_original.py

The program undoes protocol.diff in memory and compares every file with SHA256SUMS.v1, the inventory inside the
published archive Erdos272-verification-v1.zip (Zenodo 25211062). No download and no worker program is needed.
"""
import hashlib, re, sys
from pathlib import Path
here = Path(__file__).resolve().parent
root = here.parent/'checker'
digest = lambda b: hashlib.sha256(b).hexdigest()
def undo(lines, hunks):
    """Reverse application of the hunks of a unified diff, with every context line compared."""
    out, i = [], 0
    for start, body in hunks:
        out += lines[i:start]; i = start
        for mark, text in body:
            if mark in ' +':
                if i >= len(lines) or lines[i] != text: sys.exit(f'diff does not fit at line {i+1}')
                i += 1
            if mark in ' -': out.append(text)
    return out + lines[i:]
patch, name = {}, None
for line in (here/'protocol.diff').read_text().splitlines(keepends=True):
    if line.startswith('--- v1/'): continue
    if line.startswith('+++ checked/'):
        name = line[len('+++ checked/'):].strip(); patch[name] = []; continue
    m = re.match(r'@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@', line)
    if m:
        patch[name].append((int(m[1]) - (m[2] != '0'), [])); continue
    patch[name][-1][1].append((line[0], line[1:]))
crlf = []
original = dict(reversed(r.split('  ', 1)) for r in (here/'SHA256SUMS.v1').read_text().splitlines())
present = {str(f.relative_to(root)) for f in root.rglob('*') if f.is_file()} - {'SHA256SUMS'}
added = present - set(original)
changed = set(patch) - added
if set(original) - present: sys.exit('files missing from checker/')
if added != {f for f in patch if f not in original}: sys.exit(f'unexplained files {sorted(added)}')
for f in sorted(present):
    data = (root/f).read_bytes()
    if f in patch:
        data = ''.join(undo(data.decode().splitlines(keepends=True), patch[f])).encode()
    if f in added:
        if data: sys.exit(f'{f} is not explained by the diff')
    elif digest(data) != original[f]:
        # The published files changed here have CRLF line ends. prepare.py writes them back with LF.
        if f not in patch or digest(data.replace(b'\n', b'\r\n')) != original[f]: sys.exit(f'{f} differs from version 1')
        crlf.append(f)
print(f'{len(original)} files of version 1: {len(original)-len(changed)} identical, {len(changed)} identical after undoing protocol.diff')
print(f'line ends changed from CRLF to LF in {len(crlf)} of them')
print('added:', *sorted(added))
print('PASS checker is version 1 plus protocol.diff')
