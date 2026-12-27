"""One order of one of the two short cases: positions, reduction of the questions, colouring.

usage: python3 -B geometry.py {L,P} n [n ...]     (called by run.py for every order)
       --read    check the stored evidence without running a solver

L is Appendix B of the paper (one common site), P is Appendix A (a pair in every triple).
Paths are relative to this file. run.py builds the three solvers linkproof, pairproof and mixed.
"""
from pathlib import Path
from collections import defaultdict, namedtuple
from math import comb
from time import monotonic
from functools import lru_cache
import sys, subprocess, resource, argparse
import check_mixed as chart
from check_mixed import expect

Query=namedtuple('Query','ident n pivot k s mask guard p g t target')
here=Path(__file__).resolve().parent
base=here/'evidence'/'geometry'
def ids(key):return '.'.join(map(str,key))
def message(q):return ' '.join(map(str,q))+'\n'
def B(n):return comb(n,2)+(n+3)//4
@lru_cache(None)
def slots(n,h,w,k):
    return 1+sum(b-a+1>=k for a in range(h+1) for b in range(h+w,n))
def outer(kind,n):
    if kind=='L':
        for s in range(4,n-2):
            for h in range(n):
                for w in range(n-h):
                    if w==0 and 2*h>=n: continue
                    cap=2 if n<20 else 4 if n>=24 and s>=5 else 3
                    for rho in range(2,cap+1):
                        yield (kind,n,s,h,w,rho),slots(n,h,w,3+(rho==4))
    else:
        for x in range(n):
            for g in range(1,n-x):
                for w in range(g+1):
                    yield (kind,n,x,g,w),comb(n-3,2)
def recover(data,kind,n):
    expect(data.endswith('\n'),'missing final line break')
    rows=iter(data.splitlines())
    queries=[];total=0
    for key,count in outer(kind,n):
        total+=1
        line=next(rows,'').split()
        raw=list(map(str,(*key,count)))
        expect(line[:len(raw)]==raw,('position or domain',key,line[:len(raw)]))
        values=list(map(int,line[len(raw):]))
        expect(len(values)==(3 if kind=='L' else 6),'incomplete position')
        for i in range(len(values)//3):
            p,g,t=values[3*i:3*i+3]
            if (p,g,t)==(-1,-1,-1):continue
            expect(min(p,g,t)>=0 and p+g<=t and t<=n**2,('invalid floors',key,p,g,t))
            if kind=='L':
                _,_,s,h,w,rho=key
                target=B(n)+1-(rho==2)-s*(rho==4)
                queries.append(Query(ids(key),n,h+w,3+(rho==4),s,1<<h,0,p,g,t,target))
            else:
                _,_,x,gap,w=key
                mask=(1<<x)|(1<<(x+gap))
                queries.append(Query(ids((*key,i)),n,x+w,3,4,mask,mask,p,g,t,B(n)))
    expect(next(rows,'')==f'end {kind} {n} {total} {len(queries)}','case end')
    expect(next(rows,None) is None,'excess records')
    if kind=='P':expect(total==comb(n+1,3)+comb(n,2),'count of placements')
    return total,queries

def weaken(q):
    # Smallest target and weakest simultaneous requirements first.
    return (q.target,q.s,q.t,q.p,q.g,q.ident)
def reduce(queries):
    groups=defaultdict(list)
    for q in sorted(queries,key=weaken):
        same=groups[q.n,q.pivot,q.k,q.mask,q.guard]
        if any(a.s<=q.s and a.p<=q.p and a.g<=q.g and a.t<=q.t and a.target<=q.target for a in same):continue
        same.append(q)
    return sorted((q for group in groups.values() for q in group),key=lambda q:
        (q.mask!=1<<q.pivot,q.target<B(q.n)-1,-q.s,q.t,q.ident))

def mutation(data,kind,n):
    lines=data.splitlines()
    def rejected(name,bad):
        try:recover(bad,kind,n)
        except (ValueError,TypeError):
            print('REJECT',kind,name)
        else:raise AssertionError((kind,name))
    i=len(lines)//2
    for name,bad in [('no process output',''),('no footer',lines[:-1]),('footer only',lines[-1:]),
        ('duplicate',lines[:i]+lines[i-1:]),('missing inner',lines[:i]+lines[i+1:]),
        ('interchanged',lines[:i]+[lines[i+1],lines[i]]+lines[i+2:]),('extra',lines+['more'])]:
        rejected(name,('\n'.join(bad)+'\n') if bad else '')
    for name,j in [('domain',6 if kind=='L' else 5),('endpoint',3),('price',-1)]:
        row=lines[i].split();row[j]='-9'
        rejected(name,'\n'.join(lines[:i]+[' '.join(row)]+lines[i+1:])+'\n')

def execute(cmd,data='',timeout=1800):
    r=subprocess.run(cmd,input=data,text=True,capture_output=True,timeout=timeout)
    if r.returncode not in ((0,1) if data else (0,)):
        raise RuntimeError((cmd,r.returncode,r.stderr))
    if not data: print(r.stderr.strip(),flush=True)
    return r
def make(kind,n,dry):
    p=base/f'{kind}{n}.pos'
    if dry:data=p.read_text()
    else:
        name='linkproof' if kind=='L' else 'pairproof'
        args=[str(n)] if kind=='L' else [str(n),str(n)]
        data=execute([str(here/'bin'/name),*args]).stdout
    total,qs=recover(data,kind,n)
    if not dry:p.write_text(data)
    if n==13:mutation(data,kind,n)
    r=reduce(qs)
    print('cover',kind,n,total,len(qs),len(r),flush=True)
    return r

class Scene:
    def __init__(self,kind,n,dry,resume):
        self.n=n;self.dry=dry
        self.path=base/f'{kind}{n}.log'
        self.stored=self.path.read_text().splitlines(keepends=True) if dry or resume else []
        self.i=0
        self.res=[]
        self.failed=0
        self.count=defaultdict(int)
        self.out=None
    def trial(self,q):
        req=message(q)
        if self.i<len(self.stored):
            expect(self.stored[self.i]==req,'record out of order')
            self.i+=1
            j=self.i
            while self.i<len(self.stored) and not self.stored[self.i].startswith('total '):self.i+=1
            expect(self.i<len(self.stored),'partial entry')
            self.i+=1
            response=''.join(self.stored[j:self.i])
            summary,bad=chart.check(req,response,True)
        else:
            expect(not self.dry,('incomplete proof',q))
            run=execute([str(here/'bin'/'mixed')],req,1800)
            response=run.stdout
            summary,bad=chart.check(req,response,True)
            expect(run.returncode==int(bool(bad)),'solver status')
            if not self.out:self.out=self.path.open('a' if self.stored else 'w')
            self.out.write(req+response);self.out.flush()
        if bad:
            self.failed+=1
            return False
        self.count[q.ident.split('.')[0]]+=1
        self.res.extend(summary[self.n])
        return True
    def goal(self,q):
        if self.trial(q):return
        if not q.ident.startswith('L.'):raise ArithmeticError(q)
        # In a strict family at least n+1-u members avoid h.
        u=int(q.ident.split('.')[-1]=='2')
        if self.trial(q._replace(ident='om.'+q.ident,target=q.n+1-u)):return
        if q.n<20:
            h=q.mask.bit_length()-1
            for x in range(q.n):
                if x!=h and max(x,h)>=q.pivot:
                    r=q._replace(ident=f'x.{x}.'+q.ident,guard=q.mask|(1<<x))
                    if not self.trial(r):raise ArithmeticError(r)
            return
        raise ArithmeticError(q)
    def end(self):
        if self.out:self.out.close()
        expect(self.i==len(self.stored),'excess tests')
        print('accepted',dict(self.count),'failed attempts',self.failed)
        if self.res:chart.display({self.n:self.res})

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('kind',choices=['L','P'])
    parser.add_argument('orders',nargs='+',type=int)
    parser.add_argument('--read',action='store_true')
    parser.add_argument('--stage',choices=['tables','graphs','all'],default='all')
    parser.add_argument('--resume',action='store_true')
    parser.add_argument('--budget',type=int,default=36000)
    a=parser.parse_args()
    base.mkdir(exist_ok=True,parents=True)
    for n in a.orders:
        expect(13<=n<=27,'order')
        start=monotonic()
        qs=make(a.kind,n,a.read or a.stage=='graphs')
        if a.stage=='tables':continue
        scene=Scene(a.kind,n,a.read,a.resume)
        for q in qs:
            scene.goal(q)
            if monotonic()-start>a.budget:raise TimeoutError(q)
        scene.end()
        print('finished',a.kind,n,round(monotonic()-start,3),flush=True)
if __name__=='__main__':main()
