"""Read all positions and all colouring answers again, without calling a solver.

usage: python3 -B verify_geometry.py [--receipts]

Standard output is the table of the paper (summary.txt). The refused mutations go to standard error.
With --receipts the two total SHA-256 values are only printed and not compared.
"""
from pathlib import Path
from collections import Counter
import geometry as geo
from math import comb
from contextlib import redirect_stdout
from io import StringIO
import sys
import hashlib

receipts={
    'L':'aaa9b5a5922c53282716c0eaf5e93cd05f19fe0fa4ed486d5dc3c3a88e529898',
    'P':'0600145b54d217bc39f5564af63ed1390bd3152b646d0185135f2228ee4c7e5a',
}
def verify(kind):
    totals=Counter()
    print('order placements min-triples nondominated accepted split-x omit vertices maxvertices margin retries')
    allattempt=Counter()
    digest=hashlib.sha256()
    for n in range(13,28):
        where=geo.base/f'{kind}{n}.pos'
        data=where.read_text()
        count,qs=geo.recover(data,kind,n)
        if n==13:
            with redirect_stdout(sys.stderr):geo.mutation(data,kind,n)
        if kind=='P':
            totals['shapes']+=count*comb(n-3,2)
        jobs=geo.reduce(qs)
        scene=geo.Scene(kind,n,True,False)
        for q in jobs:scene.goal(q)
        with redirect_stdout(StringIO()):scene.end()
        info=scene.res
        lines=scene.path.read_text().splitlines()
        if n==13:
            stop=next(i for i,line in enumerate(lines) if line.startswith('total '))
            with redirect_stdout(sys.stderr):geo.chart.negative(lines[0]+'\n','\n'.join(lines[1:stop+1])+'\n')
        for line in lines:
            if line.startswith('test '):
                row=line.split()
                allattempt[(int(row[4]),int(row[-1]))]+=1
        sites=sum(v for v,_,_ in info)
        peak=max(v for v,_,_ in info)
        minmargin=min(m for _,_,m in info)
        totals.update(dict(positions=count,raw=len(qs),questions=len(jobs),proofs=len(info),
                    split=scene.count['x'],omitted=scene.count['om'],leaves=sites,retries=scene.failed))
        print(n,count,len(qs),len(jobs),len(info),scene.count['x'],scene.count['om'],sites,peak,minmargin,scene.failed)
        digest.update(data.encode())
        digest.update(scene.path.read_bytes())
    print('total',kind,dict(totals))
    print('(modulus,ok)',sorted(allattempt.items()))
    print('sha256 in order, pos before log',kind,digest.hexdigest())
    if '--receipts' not in sys.argv:geo.expect(digest.hexdigest()==receipts[kind],'receipt mismatch')
if __name__=='__main__':
    for kind in ('L','P'):verify(kind)
