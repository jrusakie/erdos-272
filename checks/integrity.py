#!/usr/bin/env python3
"""Compare every file of the package with SHA256SUMS.

usage: python3 checks/integrity.py ROOT [--write]

Generated directories (.git, .lake, reports, scratch, short/bin, __pycache__) are left out.
Any other file that is missing, added or changed is an error. --write renews the list.
"""
import hashlib
from pathlib import Path
import sys

SKIP = {'.git', '.lake', '__pycache__', '.DS_Store'}
GENERATED = ('reports', 'lean/reports', 'lean/scratch', 'short/bin', 'SHA256SUMS')


def main():
    root = Path(sys.argv[1]).resolve()
    names = []
    for path in root.rglob('*'):
        name = path.relative_to(root).as_posix()
        if SKIP & set(path.relative_to(root).parts) or any(name == g or name.startswith(g + '/') for g in GENERATED):
            continue
        if path.is_symlink():
            sys.exit('INTEGRITY FAIL symbolic link ' + name)
        if path.is_file():
            names.append(name)
    text = ''.join(hashlib.sha256((root / n).read_bytes()).hexdigest() + '  ' + n + '\n' for n in sorted(names))
    listing = root / 'SHA256SUMS'
    if sys.argv[2:] == ['--write']:
        listing.write_text(text, encoding='utf-8')
    elif not listing.exists() or listing.read_text(encoding='utf-8') != text:
        old = set(listing.read_text(encoding='utf-8').splitlines()) if listing.exists() else set()
        bad = sorted({line[66:] for line in old ^ set(text.splitlines())})
        sys.exit('INTEGRITY FAIL ' + str(len(bad)) + ' files differ: ' + ' '.join(bad[:20]))
    print('INTEGRITY PASS', len(names), 'files', hashlib.sha256(text.encode()).hexdigest())


if __name__ == '__main__':
    main()
