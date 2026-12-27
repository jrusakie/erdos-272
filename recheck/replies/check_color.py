"""The reply of the program color.rs to checker/check/six/prices.py.

usage: check_color.py

color.rs returns one line: the debit, the number of colour classes and the number of translates that it
has treated. The function color() of prices.py reads the three numbers and uses only the first. This
program imports prices.py without any change, asks for the debits of the stage "six", and checks

  - that the third number is the number of translates, sum of (n - span + 1) over the sets that fit, that
    the second is at most the third, and that the debit is positive exactly if the third is;
  - that a reply cut after any byte makes color() fail or leaves the debit unchanged.

The control is the reply "0 0 0": color() accepts it, and the first check must reject it. This was
written after prices.py had been read. It says nothing on the value of the debits; ../typel computes eight of
them again. The last line starts with PASS or FAIL. Needs rustc.
"""
import subprocess
import sys
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'checker' / 'check'))
from six import bands, prices               # noqa: E402  the author's modules, not the package "six"

assert Path(prices.__file__).parent.name == 'six' and hasattr(prices, 'color')
# bands.debit embeds the board in one of four orders; prefix.check uses 65, 72 and 79.
DOMAINS = [(n, k, p, q) for n in (49, 61, 72, 79) for k, pairs in bands.PRICES.items() for p, q in pairs]
DOMAINS += [(65, 8, 32, 21), (79, 6, 15, 10)]                                   # the last one is not in "six"


def consistent(n, weights, reply):
    debit, classes, count = map(int, reply.split())
    translates = sum(n - bits.bit_length() + 1 for _, bits in weights if bits.bit_length() <= n)
    return count == translates and classes <= count and (debit > 0) == (count > 0)


def main():
    calls, original = [], subprocess.check_output

    def record(command, input, text):
        reply = original(command, input=input, text=text)
        calls.append((input, reply))
        return reply

    wrong = failing = unchanged = 0
    for n, k, p, q in DOMAINS:
        with mock.patch.object(subprocess, 'check_output', record):
            debit = prices.extra(n, k, p, q)
        (data, reply), = calls
        calls.clear()
        header, *lines = data.splitlines()
        weights = [tuple(map(int, line.split())) for line in lines]
        assert header == f'{n} {len(weights)}' and int(reply.split()[0]) == debit
        good = consistent(n, weights, reply) and not consistent(n, weights, '0 0 0\n')
        for size in range(len(reply)):
            with mock.patch.object(subprocess, 'check_output', lambda *_, **__: reply[:size]):
                try:
                    value = prices.color(n, weights)
                except ValueError:
                    failing += 1
                else:
                    unchanged += 1
                    good &= value == debit
        with mock.patch.object(subprocess, 'check_output', lambda *_, **__: '0 0 0\n'):
            assert prices.color(n, weights) == 0
        wrong += not good
        print(f'{"ok   " if good else "WRONG"} n {n} k {k} prices {p} {q}: reply {reply.strip()}', flush=True)
    print(f'cut replies: {failing} make the reader fail, {unchanged} leave the debit unchanged')
    print(f'{"FAIL" if wrong or not failing or not unchanged else "PASS"} color replies, {len(DOMAINS)} domains, {wrong} wrong')
    return 1 if wrong or not failing or not unchanged else 0


if __name__ == '__main__':
    raise SystemExit(main())
