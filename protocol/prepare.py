"""Reproducibly instrument a new, checked copy of the v1 supplement."""
from pathlib import Path
import difflib, hashlib, subprocess, sys, zipfile

HERE=Path(__file__).resolve().parent
ZIP_HASH='abb74537b0e17b90f908a68cc26530ef8621917a0dea516f93a1ab4abf3c0f1d'
def digest(data):
    return hashlib.sha256(data).hexdigest()
def one(s,a,b):
    if s.count(a)!=1:
        raise ValueError(('unexpected patch count',a))
    return s.replace(a,b)
def changes(f,s):
    if f=='check/six/shapes.rs':
        s=one(s,'    for line in io::stdin().lock().lines() {','''    let mut domain = vec![];
    for line in io::stdin().lock().lines() {''')
        s=one(s,'        collect(n, t, p, &mut rows);','''        collect(n, t, p, &mut rows);
        domain.push((n,t,p));''')
        s=one(s,'    for (mask, (f, delta)) in rows { println!("{mask} {f} {delta}") }','''    let (n,k,p) = domain[0];
    assert_eq!(domain, (k..=n).map(|t|(n,t,p)).collect::<Vec<_>>());
    let total = rows.len();
    for (mask, (f, delta)) in rows { println!("{mask} {f} {delta}") }
    println!("complete {n} {k} {p} {} {total}", domain.len());''')
    elif f=='check/six/prices.py':
        old=s[s.index('    problem = '):s.index('\n\n\ndef color')]
        s=one(s,old,'''    from common.gates import checked_catalogue
    return checked_catalogue(program, n, k, p)''')
    elif f=='check/pairs/both.rs':
        s=one(s,'                count[0] += 1;', '''                if n <= 27 { eprintln!("box {n} {b} {w} {a}"); }
                count[0] += 1;''')
        s=one(s,'println!("rank {n} {x} {g} {w} {p} {low}");','''eprintln!("row {n} {b} {w} {a} {x} {g} {t} {f} {h} {cx} {cy}");
                                        println!("rank {n} {x} {g} {w} {p} {low}");''')
        s=one(s,'            println!("end {n}");','''            eprintln!("close {n}");
            println!("end {n}");''')
    elif f=='check/three/links.rs':
        s=one(s,'                if w == 0 && l > r || !single && coarse_at', '''                if n <= 27 { eprintln!("box {n} {} {s} {l} {w}", usize::from(single)); }
                if w == 0 && l > r || !single && coarse_at''')
        s=one(s,'                    hits += 1;', '''                    if n <= 27 { eprintln!("hit {n} {} {s} {l} {w} {k}", usize::from(single)); }
                    hits += 1;''')
        s=one(s,'                                println!("rank {n}', '''                                eprintln!("row {n} {} {s} {l} {w} {} {} {} {}", usize::from(single), t.r, a.g, a.f, a.o);
                                println!("rank {n}''')
        s=one(s,'            println!("end {n} {one} {several}");','''            eprintln!("close {n}");
            println!("end {n} {one} {several}");''')
    elif f=='check/pairs/early.py':
        s=one(s,'    data = run([both, "short"], stdout=PIPE, text=True, check=True)','''    from gates import checked_short
    data = checked_short(both, "pair")''')
        s=one(s,'data.stdout.splitlines()', 'data.splitlines()')
    elif f=='check/three/check.py':
        s=one(s,'    lines = run([exe, "short"], check=True, text=True, stdout=PIPE)','''    from common.gates import checked_short
    lines = checked_short(exe, "link")''')
        s=one(s,'short_ranks(proc, lines.stdout.splitlines())','short_ranks(proc, lines.splitlines())')
    return s

def main(archive,dest,patch):
    zpath=Path(archive)
    if not __debug__ or digest(zpath.read_bytes())!=ZIP_HASH:
        raise RuntimeError("Require correct input and assertions")
    root=Path(dest).resolve()
    root.mkdir(exist_ok=False)
    with zipfile.ZipFile(zpath) as z:
        names=z.namelist()
        assert len(names)==len(set(names))==303 and sum(i.file_size for i in z.infolist())<90000000
        assert all(not Path(f).is_absolute() and '..' not in Path(f).parts for f in names)
        z.extractall(root)
    manifest=root/'SHA256SUMS'
    before={f:h for h,f in (s.split('  ',1) for s in manifest.read_text().splitlines())}
    assert sorted(before)==sorted(f for f in names if f!='SHA256SUMS')
    assert all(digest((root/f).read_bytes())==h for f,h in before.items())
    print('Verified original',len(before),'checksums plus manifest',digest(manifest.read_bytes()))
    diffs=[]
    def change(f,original,after):
        diffs.extend(difflib.unified_diff(original.splitlines(True),after.splitlines(True),'v1/'+f,'checked/'+f))
        (root/f).write_text(after,encoding='utf-8')
    for f in ('check/six/shapes.rs','check/six/prices.py','check/pairs/both.rs','check/pairs/early.py',
              'check/three/links.rs','check/three/check.py'):
        old=(root/f).read_text(encoding='utf-8')
        new=changes(f,old)
        assert old!=new
        change(f,old,new)
    for name in ('gates.py','receipts.json'):
        f='check/common/'+name
        assert f not in before
        change(f,'',(HERE/name).read_text(encoding='utf-8'))
    Path(patch).write_text(''.join(diffs),encoding='utf-8')
    after={str(f.relative_to(root)):digest(f.read_bytes()) for f in root.rglob('*') if f.is_file() and f!=manifest}
    manifest.write_text(''.join(f'{after[f]}  {f}\n' for f in sorted(after)),encoding='ascii')
    print('Changed',[(f,h) for f,h in sorted(after.items()) if h!=before.get(f)])
    print('Instrumented inventory',digest(manifest.read_bytes()),'patch',digest(Path(patch).read_bytes()))
    subprocess.run([sys.executable,'-I','-B','-S',root/'verify.py','--integrity-only'],check=True)

if __name__=='__main__':
    main(*sys.argv[1:])
