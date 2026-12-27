#!/usr/bin/env python3
"""Check that one module imports every module of the package. usage, from lean/: reach.py ROOT_MODULE"""
from pathlib import Path
import re
import sys

imports = {m: re.findall(r'^import ((?:Solution|Explora)\.\S+)', Path(m.replace('.', '/') + '.lean').read_text(), re.M)
           for m in Path('checks/modules.txt').read_text().split()}
seen, todo = set(), [sys.argv[1]]
while todo:
    m = todo.pop()
    if m not in seen:
        seen.add(m)
        todo += imports[m]
if seen != set(imports):
    sys.exit('REACH FAIL not imported: ' + ' '.join(sorted(set(imports) - seen)))
print(sys.argv[1], 'imports all', len(seen), 'modules of the package')
