#!/usr/bin/env python3
"""Search the compiled sources for unfinished proofs and trust shortcuts.

usage: scan.py ROOT

Two passes over every .lean file of Solution/ and Explora/:
  raw   words that may not appear at all, comments included;
  code  words that may not appear outside comments and strings, except in the modules
        listed in TERMS. These define term elaborators that turn the text of a certificate
        into a Lean term. The kernel checks the resulting term like any other, and no
        elaborator is part of a proof.
Then the scanner is tested on planted copies of each word. This text search is a
convenience for the reader. The axiom audit and the kernel replay decide.
"""
from pathlib import Path
import re
import sys

RAW = ['sorry', 'native_decide', 'unsafe', 'implemented_by', 'extern',
       'sorryAx', 'trustCompiler', 'ofReduceBool', 'ofReduceNat', 'skipKernelTC']
CODE = ['csimp', 'opaque', 'partial', 'initialize', 'builtin_initialize', 'run_cmd', 'run_elab',
        'run_meta', 'run_tac', 'by_elab', 'elab', 'elab_rules', 'macro', 'macro_rules', 'syntax',
        'notation', 'addDecl', 'debug', 'constant', 'postulate', 'admit', 'axiom']
TERMS = {'Explora/CertBloques.lean': {'elab', 'partial'}, 'Explora/CertMeta.lean': {'elab', 'partial'},
         'Explora/CertMeta2.lean': {'elab'}, 'Explora/CertMeta3.lean': {'elab'},
         'Explora/RaizDatos.lean': {'elab', 'partial'}, 'Explora/CertFormas38.lean': {'notation'}}


def pattern(words):
    return re.compile(r'(?<![\w.])(?:' + '|'.join(map(re.escape, words)) + r')(?!\w)')


def raw_pattern():
    return re.compile(r'\b(?:' + '|'.join(map(re.escape, RAW)) + r')\b')


def strip(text):
    """Replace comments and string contents by spaces. Lean block comments nest."""
    out, i, depth, line, quoted = [], 0, 0, False, False
    while i < len(text):
        two, char = text[i:i + 2], text[i]
        if line:
            line = char != '\n'
        elif depth:
            if two in ('/-', '-/'):
                depth += 1 if two == '/-' else -1
                out.append('  ')
                i += 2
                continue
        elif quoted:
            if char == '\\':
                out.append('  ')
                i += 2
                continue
            quoted = char != '"'
        elif two == '--':
            line = True
        elif two == '/-':
            depth = 1
            out.append('  ')
            i += 2
            continue
        elif char == '"':
            quoted = True
        else:
            out.append(char)
            i += 1
            continue
        out.append('\n' if char == '\n' else ' ')
        i += 1
    if depth or quoted:
        raise SystemExit('SCAN FAIL unterminated comment or string')
    return ''.join(out)


def findings(text):
    found = []
    for name, body, expression in (('raw', text, raw_pattern()), ('code', strip(text), pattern(CODE))):
        for match in expression.finditer(body):
            found.append((name, body.count('\n', 0, match.start()) + 1, match.group()))
    return found


def main():
    root = Path(sys.argv[1])
    files = sorted([*(root / 'Solution').rglob('*.lean'), *(root / 'Explora').rglob('*.lean')])
    modules = (root / 'checks/modules.txt').read_text(encoding='utf-8').split()
    if {'.'.join(p.relative_to(root).with_suffix('').parts) for p in files} != set(modules) or len(files) != len(modules):
        sys.exit('SCAN FAIL module inventory')
    lines = 0
    bad = []
    for path in files:
        text = path.read_text(encoding='utf-8')
        lines += text.count('\n')
        name = path.relative_to(root).as_posix()
        hits = findings(text)
        allowed = TERMS.get(name, set())
        if not allowed <= {word for _, _, word in hits}:
            sys.exit('SCAN FAIL the exception is not needed: ' + name)
        bad += [(name, *hit) for hit in hits if not (hit[0] == 'code' and hit[2] in allowed)]
    for path, kind, line, word in bad:
        print(f'FOUND {path}:{line}: {word} ({kind})')
    if bad:
        sys.exit('SCAN FAIL')
    for name in sorted(TERMS):
        print('ALLOWED', name, *sorted(TERMS[name]))
    sample = files[0].read_text(encoding='utf-8')
    for word in RAW:
        for planted in (f'\ntheorem planted : False := by {word}\n', f'\n-- {word}\n'):
            if not any(hit[2] == word for hit in findings(sample + planted)):
                sys.exit('SCAN FAIL planted word not found: ' + word)
    for word in CODE:
        if not any(hit[2] == word for hit in findings(sample + f'\n{word} planted\n')):
            sys.exit('SCAN FAIL planted word not found: ' + word)
        if any(hit[2] == word for hit in findings(f'/- a /- nested -/ {word} -/\n-- {word}\ndef s := "{word}"\n')):
            sys.exit('SCAN FAIL comments are not separated: ' + word)
    print('SCAN PASS', len(files), 'files,', lines, 'lines,', len(RAW), 'words excluded everywhere,',
          len(CODE), 'excluded outside comments with', len(TERMS), 'exceptions,', len(RAW) + len(CODE), 'planted words found')


if __name__ == '__main__':
    main()
