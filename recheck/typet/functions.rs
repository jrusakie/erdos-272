// Small functions of the author's checker/check/three/links.rs against brute force.
//
// The functions count intervals, rows and pairs with closed formulas. Here the same objects are listed
// one by one, for random boards [-l,r], pivots w, sizes and pairs of sites (sections 19.1, 19.4 and 19.5
// of the article). This was written after links.rs had been read, and it tests that program, not the
// article. check.py compiles it together with an unmodified copy of the functions of links.rs.
//
// Not covered: joint, weighed, path, refine and settle (families.rs calls the last two).
//
// usage: functions [control]        control: one closed formula is raised by one, and must be noticed
#![allow(dead_code)]
include!(env!("LINKS"));

struct Random(u64);
impl Random {
    fn within(&mut self, a: I, b: I) -> I {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        a + (self.0 % ((b - a + 1) as u64)) as I
    }
}

fn is_ap(v: &[I]) -> bool {
    !v.is_empty() && (v.len() < 3 || (2..v.len()).all(|i| v[i] - v[i - 1] == v[1] - v[0]))
}
fn common_divisor(a: I, b: I) -> I {
    if b == 0 { a.abs() } else { common_divisor(b, a % b) }
}

/// Rows of step d and at least k sites whose span contains w: those through 0 or those that miss it.
fn rows(l: I, r: I, w: I, d: I, k: I, root: bool) -> Vec<Pair> {
    let mut list = vec![];
    for i in -l..=r {
        for j in (i + d * (k - 1)..=r).step_by(d as usize) {
            if i <= w && w <= j && (i % d == 0 && i <= 0 && 0 <= j) == root {
                list.push((i, j));
            }
        }
    }
    list
}
fn has(row: Pair, d: I, x: I) -> bool {
    row.0 <= x && x <= row.1 && (x - row.0) % d == 0
}
fn number<T>(list: &[T], test: impl Fn(&T) -> bool) -> I {
    list.iter().filter(|x| test(x)).count() as I
}

/// disc, stock, inv and collision
fn numbers() -> u64 {
    let mut count = 0;
    for b in 1..8 {
        for f in -3..400 {
            let enough = |d: I| (d + 2) * (d + 2) >= 4 * f - 4 * b + 4;
            let d = disc(b, f);
            assert!(enough(d) && (d == 0 || !enough(d - 1)), "disc {b} {f}");
            count += 1;
        }
    }
    for n in 1..70 {
        for k in 2..75 {
            assert_eq!(stock(n, k), (k..=n).map(|j| j.min(n + 1 - j)).sum(), "stock {n} {k}");
        }
    }
    for m in 1..60 {
        for u in 0..300 {
            let balanced = |q: I| (0..m).map(|i| c(q / m + (i < q % m) as I)).sum::<I>();
            let j = inv(m, u);
            assert!(balanced(j) <= u && balanced(j + 1) > u, "inv {m} {u}");
        }
    }
    for d in 1..100 {
        let divisors: Vec<I> = (1..=d).filter(|i| d % i == 0).collect();
        let pairs = divisors.iter().flat_map(|a| divisors.iter().map(move |b| (*a, *b)));
        assert_eq!(pairs.filter(|(a, b)| a < b && b % a != 0).count() as I, collision(d), "collision {d}");
    }
    count
}

/// through, omit, housed, both, nonunit, combined, shift, extra, beta, degree and neighbors
fn boards(g: &mut Random, control: I) -> [u64; 3] {
    let mut count = [0; 3];
    for _ in 0..40000 {
        let n = g.within(8, 34);
        let l = g.within(0, n - 1);
        let r = n - 1 - l;
        let w = g.within(0, r);
        let s = g.within(4, (n - 3).max(4));
        let k = g.within(3, 4);
        let at = format!("n {n} l {l} w {w} s {s} k {k}");
        let through_0 = rows(l, r, w, 1, k, true);
        let omitters = rows(l, r, w, 1, s, false);
        assert_eq!(through(l, r, w, k), through_0.len() as I, "through {at}");
        assert_eq!(omit(w, r, s), omitters.len() as I, "omit {at}");
        let a = g.within(-l, r);
        let b = g.within(-l, r);
        if a != 0 && b != 0 && a != b {
            let pair = |x: &Pair| has(*x, 1, a) && has(*x, 1, b);
            assert_eq!(housed(l, w, r, k, a, b), number(&through_0, pair), "housed {at} {a} {b}");
            assert_eq!(both(w, r, s, a, b) + control, number(&omitters, pair), "both {at} {a} {b}");
            // rows of steps d >= 2 when {0,a,b} is a row and all omitters meet {a,b}
            let (x, y) = span(a, b);
            let mut sum = 0;
            for d in 2..=(l + r) / (k - 1) {
                let root = number(&rows(l, r, w, d, k, true), |q| !(has(*q, d, x) && has(*q, d, y) && !ap(x, y)));
                let away = rows(l, r, w, d, s, false);
                let line = |e: I| {
                    number(&away, |q| q.0.rem_euclid(d) == e && (has(*q, d, x) || has(*q, d, y)))
                        + if e == 0 { root } else { 0 }
                };
                sum += (0..d).map(line).max().unwrap();
            }
            assert_eq!(nonunit(l, r, w, s, k, x, y), sum, "nonunit {at} {x} {y}");
            count[0] += 1;
        }
        // rows containing one of 1 to 4 pairs
        let size = g.within(1, 4);
        let mut pairs = vec![];
        while (pairs.len() as I) < size {
            let a = g.within(-l, r);
            let b = g.within(-l, r);
            if a != 0 && b != 0 && a != b {
                pairs.push((a, b));
            }
        }
        for d in 1..=(n - 1) / 2 {
            let away = rows(l, r, w, d, s, false);
            let contains = |q: &Pair, p: &Pair| has(*q, d, p.0) && has(*q, d, p.1);
            let line = |e: I| number(&away, |q| q.0.rem_euclid(d) == e && pairs.iter().any(|p| contains(q, p)));
            let most = (0..d).map(line).max().unwrap();
            assert_eq!(combined(l, r, w, d, s, &pairs, true), most, "combined {at} {d} {pairs:?}");
            let crooked = |q: &Pair| pairs.iter().any(|p| !ap(p.0, p.1) && contains(q, p));
            let lost = number(&rows(l, r, w, d, k, true), crooked);
            assert_eq!(combined(l, r, w, d, k, &pairs, false), lost, "combined, root, {at} {d} {pairs:?}");
            count[1] += 1;
        }
        // pairs reserved around an ordinary omitter, three:shift
        let b = if g.within(0, 3) == 0 { 0 } else { g.within(w, r) };
        let mut around = 0;
        for i in 1..w {
            around += (w.max(b) + 1..=r).filter(|&j| j - i - 1 >= s && j != 2 * i).count() as I;
        }
        assert_eq!(shift(w, r, b, s), around, "shift {at} {b}");
        // rows with a single deficient pair outside the extent [-a,b]
        let a = g.within(0, l);
        let mut exceptions = 0;
        for d in 1..=n {
            for (all, x) in [(l, a), (r, b)] {
                exceptions += ((4 * d <= all && 4 * d > x) || (6 * d <= all && 6 * d > x)) as I;
            }
            if 2 * d <= l && 2 * d <= r {
                exceptions += !(2 * d <= a && d <= b) as I + !(d <= a && 2 * d <= b) as I;
            }
        }
        assert_eq!(extra(a, b, l, r), exceptions, "extra {at} {a} {b}");
        let by_step = (1..=n).map(|d| beta(a / d, b / d, l / d, r / d, 0, 0)).sum::<I>();
        assert_eq!(by_step, exceptions, "beta {at} {a} {b}");
        // longest AP with half of the sites, or a run that misses 0 and x
        let mut degrees = vec![];
        for x in (-l..=r).filter(|x| *x != 0) {
            let mut longest = (n + 1) / 2;
            let mut run = 0;
            for q in -l..=r {
                run = if q == 0 || q == x { 0 } else { run + 1 };
                longest = longest.max(run);
            }
            assert_eq!(longest, degree(n, l, x), "degree {at} {x}");
            degrees.push(longest);
        }
        degrees.sort();
        let half = degrees.iter().sum::<I>() / 2;
        let largest = degrees.iter().rev().take(s as usize).sum();
        assert_eq!(neighbors(l, r, s), half.min(largest), "neighbors {at}");
        count[2] += 1;
    }
    count
}

/// Native: rows of one step d less the reserved pairs, for an extent of the ordinary rows. The gain is
/// the largest value over all unions of rows. Returns the comparisons, and the cases in which a line
/// that misses 0 has fewer rows than its length allows (there the author's number is greater).
fn steps(g: &mut Random) -> [u64; 2] {
    let mut count = [0; 2];
    for _ in 0..3000 {
        let n = g.within(10, 40);
        let l = g.within(0, n - 1);
        let r = n - 1 - l;
        let w = g.within(0, r);
        let s = g.within(4, n - 3);
        let k = g.within(3, 4);
        let shifted = g.within(0, 1) == 1;
        for d in 2..=(n - 1) / (k - 1) {
            let table = Native::new(l, r, d, w, k, s, shifted);
            let (u, v) = (l / d, r / d);
            let omitters = rows(l, r, w, d, s, false);
            let line = |e: I| number(&omitters, |q| q.0.rem_euclid(d) == e);
            let away = line(0);
            let off = (1..d).map(line).max().unwrap();
            let length = (1..d).map(|e| (-l..=r).filter(|x| x.rem_euclid(d) == e).count() as I).max().unwrap();
            let gross = stock(length, s);
            assert!(gross >= off);
            let (three, four) = (rows(l, r, w, d, k, true), rows(l, r, w, d, 4, true));
            let mut pairs: Vec<Pair> = vec![];
            for x in -u..=v {
                for y in x + 1..=v {
                    let nested = shifted && x > 0 && x * d < w && w < y * d && (y - x) * d - 1 >= s;
                    if x != 0 && y != 0 && common_divisor(x, y) == 1 && !ap(x, y) && !nested {
                        pairs.push((x, y));
                    }
                }
            }
            for _ in 0..6 {
                let a = g.within(0, l);
                let b = if g.within(0, 4) == 0 { 0 } else { g.within(w, r) };
                let a = if b == 0 && w > 0 { 0 } else { a };
                let (mut gain, mut twice) = (I::MIN, I::MIN);
                for i in 0..=u {
                    for j in 0..=v {
                        let inside = |q: &Pair| q.0 >= -i * d && q.1 <= j * d;
                        let paid = number(&pairs, |p| p.0 >= -i && p.1 <= j && !(p.0 >= -(a / d) && p.1 <= b / d));
                        let found = number(&three, inside);
                        gain = gain.max(found - paid + away);
                        twice = twice.max(found + number(&four, inside) - paid + 2 * away);
                    }
                }
                let cell = table.get(a / d, b / d);
                let expected = (gain.max(gross), twice.max(2 * gross));
                assert_eq!((cell.gain, cell.twice), expected, "Native n {n} l {l} w {w} s {s} k {k} d {d} {a} {b}");
                count[1] += (cell.gain != gain.max(off) || cell.twice != twice.max(2 * off)) as u64;
                count[0] += 1;
            }
        }
    }
    count
}

/// Costs.marks: the sites t such that Q with t is a possible row, for each site or pair of an AP Q.
fn marks(g: &mut Random) -> [u64; 2] {
    let mut count = [0; 2];
    for _ in 0..700 {
        let n = g.within(9, 26);
        let l = g.within(0, n - 1);
        let r = n - 1 - l;
        let w = g.within(0, r);
        let s = g.within(4, (n - 3).min(9));
        let k = g.within(3, 4);
        let through_0 = rows(l, r, w, 1, k, true);
        let omitters = rows(l, r, w, 1, s, false);
        let (all_o, all_f) = (omitters.len() as I, through_0.len() as I);
        let need = Need { o: g.within(all_o * 2 / 3, all_o), y: 0, t: 0, f: g.within(all_f * 2 / 3, all_f), g: 0 };
        let costs = Costs { single: false, n, l, r, w, k, s, hi: all_o, ymax: 1000 };
        for root in [true, false] {
            let found = costs.marks(need, root);
            let least = if root { 3 } else { s - 1 };
            let mut expected = vec![0u128; (n * n) as usize];
            for d in 1..n {
                for a in -l..=r {
                    let mut line = vec![a];
                    loop {
                        if line.len() as I >= least && line.contains(&0) == root {
                            for t in -l..=r {
                                if line.contains(&t) || (!root && t == 0) {
                                    continue;
                                }
                                let mut row = line.clone();
                                row.push(t);
                                row.sort();
                                if is_ap(&row) || row[0] > w || row[row.len() - 1] < w {
                                    continue;
                                }
                                let compatible = |list: &[Pair]| {
                                    number(list, |x| {
                                        let trace: Vec<I> =
                                            row.iter().copied().filter(|y| x.0 <= *y && *y <= x.1).collect();
                                        is_ap(&trace)
                                    })
                                };
                                if compatible(&omitters) < need.o || compatible(&through_0) < need.f {
                                    continue;
                                }
                                for &x in &line {
                                    if root {
                                        expected[(x + l) as usize] |= 1 << (t + l);
                                    } else {
                                        for &y in line.iter().filter(|y| x < **y) {
                                            expected[((x + l) * n + y + l) as usize] |= 1 << (t + l);
                                        }
                                    }
                                }
                            }
                        }
                        let next = line[line.len() - 1] + d;
                        if next > r {
                            break;
                        }
                        line.push(next);
                    }
                }
            }
            for i in 0..if root { n } else { n * n } {
                if root && i == l {
                    continue;
                }
                let e = expected[i as usize];
                assert_eq!(found[i as usize], e, "marks n {n} l {l} w {w} s {s} k {k} root {root} {i} {need:?}");
                count[0] += 1;
                count[1] += e.count_ones() as u64;
            }
        }
    }
    count
}

fn main() {
    let control = std::env::args().any(|x| x == "control") as I;
    let mut g = Random(88172645463325252);
    println!("numbers: {} values of disc, and stock, inv, collision", numbers());
    let [pairs, combinations, cases] = boards(&mut g, control);
    println!("boards: {cases}, pairs of sites {pairs}, combinations of pairs {combinations}");
    let [cells, longer] = steps(&mut g);
    println!("steps: {cells} cells, {longer} where the author takes the length of a line instead of its rows");
    let [sites, marked] = marks(&mut g);
    println!("marks: {sites} sites and pairs, {marked} marks");
    println!("0 differences");
}
