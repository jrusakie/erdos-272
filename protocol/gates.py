"""Cross-check each worker response before exposing it to O'Keefe's reader."""
from collections import Counter
import hashlib, json
from pathlib import Path
import subprocess

if not __debug__:
    raise RuntimeError("No optimized execution")
def require(b,message):
    if not b:
        raise ValueError(message)
def sha(x):
    return hashlib.sha256(x).hexdigest()

def catalogue_response(data,n,k,p,receipts):
    tag='%d %d %d'%(n,k,p)
    require(tag in receipts,('unregistered domain',tag))
    total,digest=receipts[tag]
    require(data.endswith(b'\n'),('silent or truncated catalogue',tag))
    body,sep,end=data[:-1].rpartition(b'\n')
    fields=end.split()
    require(len(fields)==6 and fields[0]==b'complete',('missing footer',tag))
    require(tuple(map(int,fields[1:]))==(n,k,p,n-k+1,total),('incomplete domain',tag,end))
    body+=sep
    require(sha(body)==digest,('incorrect body',tag))
    rows=tuple(tuple(map(int,line.split())) for line in body.splitlines())
    require(len(rows)==total,('wrong number of rows',tag))
    prev=0
    for u,f,d in rows:
        require(prev<u and u&1 and u.bit_length()<=n and k<=u.bit_count() and
                0<f<p and 0<d<=u.bit_count()-3,('bad row',u,f,d))
        prev=u
    return rows

def checked_catalogue(program,n,k,p):
    source=Path(__file__).with_name('receipts.json')
    receipts=json.loads(source.read_text())
    problem=''.join(f'{n} {t} {p}\n' for t in range(k,n+1)).encode('ascii')
    reply=subprocess.run([program],input=problem,capture_output=True,check=True)
    require(not reply.stderr,'catalogue diagnostics')
    rows=catalogue_response(reply.stdout,n,k,p,receipts)
    print('Checked shapes',n,k,p,len(rows),flush=True)
    return list(rows)

def coords(kind,n):
    if kind=='pair':
        for b in range(4,n):
            for w in range(n):
                for a in range(4,min(9,b)+1):
                    yield b,w,a
    else:
        require(kind=='link','bad worker')
        for one in ((1,) if n<20 else (1,0)):
            for s in range(4,n-2):
                for l in range(n):
                    for w in range(n-l):
                        yield one,s,l,w

def replay(kind,journal):
    """Match the sequence of every outer box even before the first pruning.
    Rebuild the public rows independently from the recorded loop variables.
    """
    require(journal.endswith(b'\n'),'incomplete journal')
    n=13
    rank=[]
    out=[]
    hits=Counter()
    current=None
    scan=iter(coords(kind,n))
    total=0
    for raw in journal.splitlines():
        require(n<=27,'journal overflow')
        word,*vals=raw.split()
        order,*args=map(int,vals)
        require(n==order,('order',n,order))
        if word==b'box':
            current=next(scan,None)
            require(tuple(args)==current,('gap in outer domain',kind,n,current,args))
            total+=1
        elif word==b'hit':
            require(kind=='link' and current==tuple(args[:-1]) and args[-1] in (3,4),'misplaced extent')
            hits[current[0]]+=1
        elif word==b'row':
            require(current is not None,'rank outside domain')
            if kind=='pair':
                b,w,a,x,g,t,f,h,cx,cy=args
                require(current==(b,w,a) and 0<=x<x+g<n and w<=g,'wrong pair box')
                p=f+h+t
                target=1+n*(n-1)//2+(n-1)//4
                lo=max(p,target+1-(n-1)-cx-cy)
                require(min(t,f,h,cx,cy)>=0,'invalid pair counts')
                rank.append(f'rank {n} {x} {g} {w} {p} {lo}')
            else:
                one,s,l,w,branch,g,f,o=args
                require(current==(one,s,l,w) and one==int(n<20),'wrong link box')
                require(branch in (2,3) or (branch==4 and n>=24 and s>=5),'wrong branch')
                require((one==0 or branch==2) and min(g,f,o)>=0,'invalid link counts')
                rank.append(f'rank {n} {s} {l} {w} {one} {branch} {o} {f} {g}')
        elif word==b'close':
            require(not args and next(scan,None) is None,'uncovered suffix')
            end=f'end {n}' if kind=='pair' else f'end {n} {hits[1]} {hits[0]}'
            out.append((n,total,tuple(rank),end))
            n+=1
            rank=[]
            current=None
            scan=iter(coords(kind,n))
            total=0
            hits.clear()
        else:
            raise ValueError(('unexpected journal item',word))
    require(n==28 and len(out)==15,'incomplete journal')
    return out

def stream(out):
    return b''.join(('\n'.join((*rows,end))+'\n').encode('ascii') for n,total,rows,end in out)

def compare(raw,expected):
    require(raw==expected,'rank stream differs from producer journal')

def checked_short(exe,kind):
    packet=subprocess.run([exe,'short'],capture_output=True,check=True)
    out=replay(kind,packet.stderr)
    expected=stream(out)
    compare(packet.stdout,expected)
    for n,total,rows,end in out:
        print('Checked ranks',kind,n,total,len(rows),sha(('\n'.join((*rows,end))+'\n').encode('ascii')),flush=True)
    # This passes the verified bytes, in order, without removing duplicate requests.
    return packet.stdout.decode('ascii')
