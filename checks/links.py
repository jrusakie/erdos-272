#!/usr/bin/env python3
"""Check that every relative link of the documents leads to a file of the package.

usage: python3 checks/links.py ROOT

The documents of O'Keefe in checker/ have their own check (checker/review.py) and are left out.
"""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1]).resolve()
count, bad = 0, []
for doc in sorted(root.rglob('*.md')):
    name = doc.relative_to(root)
    if name.parts[0] in ('checker', 'reports') or '.lake' in name.parts:
        continue
    text = re.sub(r'```.*?```|`[^`\n]*`', ' ', doc.read_text(encoding='utf-8'), flags=re.S)
    for target in re.findall(r'\]\(([^)\s]+)\)', text):
        if re.match(r'[a-z]+:|#', target):
            continue
        count += 1
        if not (doc.parent / target.split('#')[0]).exists():
            bad.append(f'{name}: {target}')
if bad:
    sys.exit('LINKS FAIL ' + '; '.join(bad))
print('LINKS PASS', count, 'relative links')
