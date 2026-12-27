// The bounds of the author's checker/check/three/links.rs against legal families with one site h common
// to all rows of size at most three (section 19.4 of the article).
//
// Random families of at least three-point sets, whose intersections in pairs are all nonempty APs, are
// built for 13 <= n <= 26. For each pivot, in both directions, the numbers of the family are compared with
// every bound: Y(o), three:edge, B_0, the numbers of links and slots, H, J and J', and the lower bounds
// of settle and refine when the target is the size of the family. No bound may reject the family.
//
// This was written after links.rs had been read, and it tests that program, not the article. check.py
// compiles it with a copy of links.rs in which only target(n) is replaced, so that the target can be set.
// It does not discriminate much, because the families are small: a target that is raised by 40 rejects
// none of 327 cases, and one raised by 90 rejects 62 of them.
//
// usage: families SEED NUMBER [RAISE]        exit code 1 if some case is rejected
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

fn low(m: u64) -> I {
    m.trailing_zeros() as I
}
fn high(m: u64) -> I {
    63 - m.leading_zeros() as I
}
fn size(m: u64) -> I {
    m.count_ones() as I
}
fn step(m: u64) -> I {
    low(m & (m - 1)) - low(m)
}
fn is_ap(m: u64) -> bool {
    if size(m) < 3 {
        return size(m) > 0;
    }
    low(m) + step(m) * (size(m) - 1) == high(m) && (0..size(m)).all(|i| m >> (low(m) + i * step(m)) & 1 == 1)
}

/// An AP with up to three additional sites.
fn random_row(g: &mut Random, n: I) -> u64 {
    let kind = g.within(0, 9);
    let d = if g.within(0, 2) == 0 { 1 } else { g.within(1, (n - 1) / 2) };
    let a = g.within(0, n - 1);
    let length = g.within(1, (n - 1 - a) / d + 1);
    let mut m = (0..length).fold(0, |m, i| m | 1 << (a + i * d));
    let more = [0, 0, 0, 0, 1, 1, 1, 1, 2, 3][kind as usize];
    for _ in 0..more {
        m |= 1 << g.within(0, n - 1);
    }
    m
}

fn add(family: &mut Vec<u64>, h: I, m: u64) -> bool {
    let small = size(m) < 3 || (size(m) == 3 && m >> h & 1 == 0);
    let legal = !small && family.iter().all(|x| *x != m && is_ap(*x & m));
    if legal {
        family.push(m);
    }
    legal
}

fn random_family(g: &mut Random, n: I, h: I) -> Vec<u64> {
    let mut family = vec![];
    // some rows that miss h
    let wanted = g.within(2, 8);
    let mut found = 0;
    for _ in 0..400 {
        let m = random_row(g, n) & !(1 << h);
        if size(m) >= 4 && add(&mut family, h, m) {
            found += 1;
            if found >= wanted {
                break;
            }
        }
    }
    // links, that is triples through h, in random order
    let mut triples = vec![];
    for a in 0..n {
        for b in a + 1..n {
            if a != h && b != h {
                triples.push(1u64 << a | 1 << b | 1 << h);
            }
        }
    }
    for i in (1..triples.len()).rev() {
        let j = g.within(0, i as I) as usize;
        triples.swap(i, j);
    }
    let tried = if g.within(0, 1) == 0 { triples.len() } else { g.within(2, 30) as usize };
    for &m in triples.iter().take(tried) {
        add(&mut family, h, m);
    }
    // other rows
    for _ in 0..g.within(200, 4000) {
        let m = random_row(g, n);
        let through = g.within(0, 3) > 0;
        add(&mut family, h, if through { m | 1 << h } else { m });
    }
    family
}

/// The numbers of the family that the proof bounds, with h at 0 and the pivot w >= 0.
#[derive(Default, Debug)]
struct Count {
    o: I,       // ordinary rows missing 0
    y: I,       // crooked rows missing 0
    f: I,       // ordinary rows through 0 with at least k sites
    g: I,       // rows of steps d >= 2
    crooked: I, // crooked rows through 0 with at least k sites
    three: I,   // those with three sites
    a: I,       // the extent [-a,b] of the ordinary rows through 0
    b: I,
}
fn count(rows: &[u64], l: I, k: I) -> Count {
    let mut x = Count::default();
    for &m in rows {
        let unit = is_ap(m) && step(m) == 1;
        if m >> l & 1 == 0 {
            if unit {
                x.o += 1;
            } else if is_ap(m) {
                x.g += 1;
            } else {
                x.y += 1;
            }
        } else if size(m) >= k {
            if unit {
                x.f += 1;
                x.a = x.a.max(l - low(m));
                x.b = x.b.max(high(m) - l);
            } else if is_ap(m) {
                x.g += 1;
            } else {
                x.crooked += 1;
                x.three += (size(m) == 3) as I;
            }
        }
    }
    x
}

/// The bounds that reject the family, and the smallest margins of B_0, t, y, "links and intervals", H, J.
fn rejected(n: I, l: I, w: I, s: I, slots: I, t: I, rows: &[u64], total: I, margins: &mut [I; 6]) -> Vec<&'static str> {
    let r = n - 1 - l;
    let k = if slots == 4 { 4 } else { 3 };
    let x = count(rows, l, k);
    assert_eq!(total, x.o + x.y + x.f + x.g + x.crooked + (k - 3) * t);
    let mut bad = vec![];
    let mut require = |holds: bool, name| {
        if !holds {
            bad.push(name);
        }
    };
    let mut links = Links::new(n, s, slots);
    if slots == 2 {
        let most = neighbors(l, r, s);
        for v in links.top.iter_mut() {
            *v = (*v).min(most);
        }
    }
    let saving = bft(n, s);
    let free = (slots - 1) * ((saving + 2) * (saving + 2) / 4);
    require(x.y <= links.ymax - (disc(1, (x.o - free).max(0)) - saving).max(0), "Y(o)");
    require(x.y > links.ymax || t <= links.top[x.y as usize], "three:edge");
    let need = Need { o: x.o, y: x.y, t, f: x.f, g: x.g };
    let costs = Costs { single: false, n, l, r, w, k, s, hi: x.o, ymax: links.ymax };
    let root = costs.root(need, &grids(n));
    require(2 * x.crooked - x.three <= root, "B_0");
    let top = links.top[x.y.min(links.ymax) as usize];
    let (most_t, most_y) = geometry(l, r, w, &links, need, root, top, true, x.o, links.ymax);
    require(t <= most_t && x.y <= most_y, "geometry");
    let by_intervals = interval_links(n, r, s, w, x.o, x.y, saving);
    require(t <= by_intervals, "links and intervals");

    // H, J and J' for the extent of this family, as in the function inspect of links.rs
    let (a, b, last) = (x.a, x.b, n - 1);
    let v = s * (n - 2) - c(s);
    let gross = (2..=last / (k - 1)).map(|d| {
        let (first, arm) = ((w + d - 1) / d, w / d);
        let away = area(arm, r / d - first + 1, s - 1 - first + arm);
        let length = 1 + last / d - (l % d == 0 && last % d == 0) as I;
        stock(length, s).max(through(l / d, r / d, first, k) + away)
    }).sum::<I>();
    require(x.g <= gross, "rows of steps at least two");
    let f = through(a, b, w, k);
    let mandatory = if n <= 39 && a + b > 0 { (b.max(a + w) - 5).max(0) } else { 0 };
    let h = v + gross + f - mandatory.max(disc(2, f) - 1);
    let free = c(last) - c(a + b) - count_ap(l, r) + count_ap(a, b);
    let mut cell = Cell { gain: f, twice: f + through(a, b, w, 4) + extra(a, b, l, r) }.add(free);
    let mut shifted = cell.twice - shift(w, r, b, s);
    for d in 2..=last / (k - 1) {
        shifted += Native::new(l, r, d, w, k, s, true).get(a / d, b / d).twice;
        cell = cell.sum(Native::new(l, r, d, w, k, s, false).get(a / d, b / d));
    }
    let through_0 = x.crooked + x.f + x.g;
    let twice = 2 * through_0 - (4 - k) * t;
    let all_o = omit(w, r, s);
    require(through_0 <= h, "H, prices");
    require(through_0 <= cell.gain, "H, pairs");
    require(twice <= cell.twice, "J");
    require(twice + 2 * x.o <= shifted + 2 * all_o, "J'");
    let range = Range {
        h: h.min(cell.gain),
        j: cell.twice,
        jshift: shifted,
        fr: v,
        mandatory,
        root: h - gross,
        fa: f,
        bprof: 1000000,
        a,
        b,
        raw: cell.twice,
    };
    require(!links.passes(total, range.h, range.j, all_o), "passes");
    let floors = [
        ("settle", settle(l, r, w, &links, &[range], total, gross, 0, all_o)),
        ("settle at o", settle(l, r, w, &links, &[range], total, gross, x.o, x.o)),
        ("refine at o", refine(l, r, w, &links, &[range], total, gross, x.o, x.o)),
    ];
    for (name, floor) in floors {
        let below = |z: Need| z.o <= x.o && z.y <= x.y && z.t <= t && z.f <= x.f && z.g <= x.g;
        require(floor.is_some_and(below), name);
    }
    require(!coarse_at(n, s, s, l, w, upper(l, r, s)), "coarse");
    let found = [
        root - 2 * x.crooked + x.three,
        most_t - t,
        most_y - x.y,
        if x.o > 0 { by_intervals - t } else { I::MAX },
        cell.gain - through_0,
        cell.twice - twice,
    ];
    for (m, v) in margins.iter_mut().zip(found) {
        *m = v.min(*m);
    }
    bad
}

fn main() {
    let words: Vec<u64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let (seed, wanted, raise) = (words[0], words[1], words.get(2).copied().unwrap_or(0) as I);
    let mut g = Random(seed * 7919 + 12345);
    let (mut cases, mut margins, mut failures) = ([0; 5], [I::MAX; 6], 0);
    for _ in 0..wanted {
        let n = g.within(13, 26);
        let h = g.within(0, n - 1);
        let family = random_family(&mut g, n, h);
        let links: Vec<Pair> = family.iter().filter(|m| size(**m) == 3).map(|m| m & !(1 << h)).map(|m| (low(m), high(m))).collect();
        // h must be the only common site of the triples
        if links.len() < 2 || (0..n).any(|v| links.iter().all(|e| e.0 == v || e.1 == v)) {
            continue;
        }
        let mut neighbours = vec![0u64; n as usize];
        for e in &links {
            neighbours[e.0 as usize] |= 1 << e.1;
            neighbours[e.1 as usize] |= 1 << e.0;
        }
        let four_cycle = (0..n as usize).any(|i| (0..i).any(|j| size(neighbours[i] & neighbours[j]) >= 2));
        let matching = neighbours.iter().all(|x| size(*x) <= 1);
        let slots = if four_cycle { 2 } else if matching { 4 } else { 3 };
        // a shortest row missing h, at most n-3 sites; two rows miss h and any other site (lem:star)
        let Some(s) = family.iter().filter(|m| **m >> h & 1 == 0).map(|m| size(*m)).min() else { continue };
        let missing = |x: I| family.iter().filter(|m| **m >> h & 1 == 0 && **m >> x & 1 == 0).count();
        if s > n - 3 || (0..n).any(|x| x != h && missing(x) < 2) {
            continue;
        }
        let first = family.iter().map(|m| low(*m)).max().unwrap();
        let last = family.iter().map(|m| high(*m)).min().unwrap();
        assert!(first <= last);
        for pivot in first..=last {
            for reflected in [false, true] {
                let (l, w) = if reflected { (n - 1 - h, h - pivot) } else { (h, pivot - h) };
                if w < 0 || (w == 0 && l > n - 1 - l) {
                    continue;
                }
                let rows: Vec<u64> = family.iter().map(|m| if reflected { m.reverse_bits() >> (64 - n) } else { *m }).collect();
                let total = rows.len() as I;
                TARGET.store(total - 1 + raise, std::sync::atomic::Ordering::Relaxed);
                let bad = rejected(n, l, w, s, slots, links.len() as I, &rows, total, &mut margins);
                cases[slots as usize] += 1;
                if !bad.is_empty() {
                    failures += 1;
                    if raise == 0 {
                        println!("REJECTED by {bad:?}: n {n} l {l} w {w} s {s} slots {slots} rows {rows:?}");
                    }
                }
            }
        }
    }
    println!("cases with 2, 3, 4 slots: {:?}; margins of B_0, t, y, intervals, H, J: {margins:?}; rejected {failures}", &cases[2..]);
    std::process::exit((failures > 0) as i32);
}
