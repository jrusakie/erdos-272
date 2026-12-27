# Replies of the colour program, stage `six`

`checker/check/six/prices.py` asks the program `color.rs` for a debit. The reply has three numbers: the debit, the number
of colour classes and the number of translates that were treated. The function `color()` uses only the first. This test
runs `prices.py` without any change and looks at the three numbers.

```sh
python3 -B recheck/replies/check_color.py
```

| Command | Time | What is checked | What is not |
|---|---|---|---|
| `check_color.py` | 5 s | For 30 domains: the third number is the sum of n − span + 1 over the sets that fit, the second is at most the third, and the debit is positive exactly if the third is. A reply cut after any byte makes `color()` fail or leaves the debit unchanged | The value of the debits. `../typel` computes eight of them again. The replies of other programs |

The domains are the 28 of the prices in `bands.PRICES` at the orders 49, 61, 72 and 79, the domain (65, 8, 32, 21) and the
domain (79, 6, 15, 10). The stage `six` does not use the last one; it was added because `../typel` uses it.
It was written after `prices.py` had been read. It needs `rustc`.

**Expected output.** The last line is `PASS color replies, 30 domains, 0 wrong`. Of the 428 cut replies, 290 make `color()`
fail and 138 leave the debit unchanged: they lose only digits of the third number, or the end of the line.

**Control.** The reply `0 0 0` is accepted by `color()`, and the first check rejects it. So the checker relies on `color.rs`
for the value of the debit, but a shortened reply cannot lower it.
