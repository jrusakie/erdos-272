#!/usr/bin/env python3
"""Check the Lean sources and the files that decide the result against checks/sources.sha256.

usage: inventory.py ROOT [--write]

One line per file: every module, the project files, the scripts and the expected outputs.
Also checks that checks/modules.txt lists exactly the modules present.
--write renews both lists after an intended change.
"""
import hashlib
from pathlib import Path
import sys

FILES = ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'LICENSE-FC', 'verify.sh')
LIST = 'checks/sources.sha256'


def main():
    root = Path(sys.argv[1]).resolve()
    lean = sorted([*(root / 'Solution').rglob('*'), *(root / 'Explora').rglob('*')])
    paths = lean + [root / f for f in FILES] + [p for p in (root / 'checks').rglob('*')]
    paths = [p for p in paths if not p.is_dir()]
    if any(p.is_symlink() for p in paths) or any(p.suffix != '.lean' for p in lean if not p.is_dir()):
        sys.exit('LEAN SOURCES FAIL symbolic link or unexpected file')
    names = {p.relative_to(root).as_posix(): p for p in paths}
    names.pop(LIST, None)
    modules = sorted(p.relative_to(root).with_suffix('').as_posix().replace('/', '.') for p in lean if not p.is_dir())
    if sys.argv[2:] == ['--write']:
        (root / 'checks/modules.txt').write_text('\n'.join(modules) + '\n')
        names['checks/modules.txt'] = root / 'checks/modules.txt'
    text = ''.join(hashlib.sha256(names[n].read_bytes()).hexdigest() + '  ' + n + '\n' for n in sorted(names))
    if sys.argv[2:] == ['--write']:
        (root / LIST).write_text(text)
    if (root / LIST).read_text() != text:
        old, new = set((root / LIST).read_text().splitlines()), set(text.splitlines())
        sys.exit('LEAN SOURCES FAIL\n' + '\n'.join(sorted(old ^ new)[:20]))
    if (root / 'checks/modules.txt').read_text().split() != modules:
        sys.exit('LEAN SOURCES FAIL checks/modules.txt')
    # The digest covers only the modules: the SHA-256 of their lines in the list, in its order.
    own = ''.join(line + '\n' for line in text.splitlines() if line.split('  ', 1)[1].startswith(('Solution/', 'Explora/')))
    print('LEAN SOURCES OK', len(modules), hashlib.sha256(own.encode()).hexdigest())
    print(len(names), 'files agree with', LIST)


if __name__ == '__main__':
    main()
