"""Reconstruct full query receipts for the supplement. Use CPython with assertions."""
from collections import defaultdict, Counter
from hashlib import sha256
from itertools import combinations as choose
from math import gcd, comb
from pathlib import Path
import ast, json, subprocess, sys, time, zipfile
from domains import BASE, envelope, usages

if not __debug__:
    raise RuntimeError("activate assertions")
def digest(b):
    return sha256(b).hexdigest()

def validate_domain(requests):
    for n,t,p in requests:
        assert 6<=t<=n<=120 and 1<=p<=min(comb(t,3),67)
        assert any(z>=n and s==t and r>=p for z,s,r in envelope()),(n,t,p)

def packet(rows):
    return b''.join(('%d %d %d\n'%u).encode() for u in rows)

def read_batch(payload,requests):
    assert payload.endswith(b'\n')
    src=iter(payload.splitlines())
    for z in requests:
        key=('%d %d %d'%z).encode()
        assert next(src,None)==b'begin '+key,('missing head',z)
        rows=[]
        n,t,p=z
        for line in src:
            if line.startswith(b'end '):
                assert line.startswith(b'end '+key+b' ')
                num,runs,nodes,leaves=map(int,line.split()[4:])
                assert num==len(rows) and 0<=runs<=t-3 and 0<=nodes<=15000000 and leaves>=0
                yield z,rows,(runs,nodes,leaves)
                break
            u,f,d=map(int,line.split())
            assert u&1 and u.bit_length()<=n and u.bit_count()==t and 0<f<p and 0<d<=t-3
            assert not rows or rows[-1][0]<u
            rows.append((u,f,d))
        else:
            raise ValueError(('missing end',z))
    assert next(src,None)==b'done %d'%len(requests)
    assert next(src,None) is None

def run(prog,reqs):
    return subprocess.check_output([prog],input=packet(reqs),timeout=120)

def exact(n,t,p):
    # Independent exhaustive enumeration using all arithmetic subprogressions.
    ans=[]
    for tail in choose(range(1,n),t-1):
        a=(0,*tail)
        good=set()
        l=2
        for x,y in choose(a,2):
            window=[x,y]
            while window[-1]+y-x in a:
                window.append(window[-1]+y-x)
            l=max(l,len(window))
            good.update(choose(window,3))
        f=comb(t,3)-len(good)
        if l<t and f<p:
            ans.append((sum(1<<j for j in a),f,t-l))
    return sorted(ans)

def verify_raises(rows,archive):
    # Interpret the auxiliary weights as data. Build failures at a root by
    # constructing *all* APs, not via a gcd test for hull containment.
    with zipfile.ZipFile(archive) as z:
        read=lambda f:ast.parse(z.read('check/six/'+f+'.py').decode())
        def data(f,id):
            return ast.literal_eval(next(t.value for t in read(f).body if isinstance(t,ast.Assign)
                                     and isinstance(t.targets[0],ast.Name) and t.targets[0].id==id))
        tags=data('holes','TAGS')
        table=data('raises','TABLE')
    tags[6]=tags[7]+[(-2,3,1),(2,9,1)]
    tags[7]=tags[7]+[(-2,5,1),(5,8,1),(7,12,1)]
    def val(tariff,u,v):
        # Integer multiple test, up to swapping; no normalization convention needed.
        return sum(w for a,b,w in tariff if (u*b==a*v and v%b==0) or (v*b==a*u and u%b==0))
    totals={}
    for k,bound in [(6,15),(7,22)]:
        keys=[key for key in table if key[0]==k]
        assert len(keys)==(4 if k==6 else 2)
        assert max(max(p-i*(2*k-6)//j,q-i*(k-2)//j) for _,p,q,i,j in keys)==bound
        roots=0
        margin={key:10**9 for key in keys}
        for mask,f,d in rows[79,k,bound]:
            x={i for i in range(79) if mask>>i&1}
            good=set()
            longest=2
            for a,b in choose(sorted(x),2):
                run=[a,b]
                while run[-1]+b-a in x:
                    run.append(run[-1]+b-a)
                longest=max(longest,len(run))
                good.update(choose(run,3))
            assert d==len(x)-longest
            bad=set(choose(sorted(x),3))-good
            assert len(bad)==f
            for h in x:
                roots+=1
                pairs=[tuple(a-h for a in triple if a!=h) for triple in bad if h in triple]
                base=sum(1+val(tags[k],u,v) for u,v in pairs)
                assert base >= (k-2 if d==1 else 2*k-6)
                for key in keys:
                    _,p,q,i,j=key
                    extra=sum(val(table[key],u,v) for u,v in pairs)
                    slack=f*j+i*base+extra-(q if d==1 else p)*j
                    assert slack>=0,(mask,h,key,slack)
                    margin[key]=min(margin[key],slack)
        assert roots=={6:24606,7:42994}[k]
        totals[k]=(roots,sorted(margin.items()))
    return totals

def main(a,b,archive,target):
    tic=time.monotonic()
    uses=usages(archive)
    queries=sorted(BASE|{(n,k,p) for n,k,p,_ in uses})
    print('ID20',len(uses),sum(uses.values()),sorted(uses.items()),flush=True)
    validate_domain([(n,t,p) for n,k,p in queries for t in range(k,n+1)])
    tests=[(n,t,min(67,comb(t,3))) for n in range(6,12) for t in range(6,n+1)]
    for z,rows,_ in read_batch(run(a,tests),tests):
        assert rows==exact(*z),z
    print('exhaustive controls',len(tests),flush=True)
    reqs=envelope()
    result=run(a,reqs)
    batches=list(read_batch(result,reqs))
    print('independent enumeration',len(batches),'queries',sum(len(r) for _,r,_ in batches),
          'rows',sum(stat[1] for _,r,stat in batches),'nodes',sum(stat[2] for _,r,stat in batches),
          'leaves',round(time.monotonic()-tic,2),'s',flush=True)
    bysize=defaultdict(set)
    for (n,t,p),rows,stats in batches:
        bysize[t].update(rows)
        if stats[0]:
            print('size',n,t,p,len(rows),*stats)
    assert max(t for t,x in bysize.items() if x)<=16
    merged={}
    receipts={}
    for n,k,p in queries:
        rows=sorted((u,f,d) for t in range(k,n+1) for u,f,d in bysize[t] if u.bit_length()<=n and f<p)
        assert len({u for u,f,d in rows})==len(rows)
        merged[n,k,p]=rows
        data=packet(rows)
        receipts['%d %d %d'%(n,k,p)]=[len(rows),digest(data)]
    # Same published executable, queried at the envelope thresholds in groups.
    # Any silent call here must fail, even though sublists may be empty.
    for n in sorted(set(n for n,_,_ in reqs)):
        sub=[z for z in reqs if z[0]==n]
        got=run(b,sub)
        expected=packet(sorted(u for z,r,_ in batches if z[0]==n for u in r))
        assert got==expected and got, (n,digest(got),digest(expected))
        print('author envelope',n,len(sub),len(got.splitlines()),digest(got),flush=True)
    for key in queries:
        print('catalogue',key,len(merged[key]),flush=True)
    assert not merged[79,6,6]
    print('independent rooted tests',verify_raises(merged,archive),flush=True)
    Path(target).write_text(json.dumps(receipts,indent=2,sort_keys=True)+'\n')
    print('PASS catalogues',len(receipts),digest(Path(target).read_bytes()),round(time.monotonic()-tic,2),'s')

if __name__=='__main__':
    main(*sys.argv[1:])
