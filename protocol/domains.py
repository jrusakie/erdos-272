"""Queries on the actual source tree of O'Keefe v1. No execution of vendor code."""
from collections import Counter
import json, lzma, zipfile

BASE = {(49,7,21)}
BASE.update((79,k,p) for k,p in ((6,6),(6,15),(7,21),(7,22),(7,23),(7,24),
                                    (8,32),(8,33),(9,40),(9,42),(10,54),(11,67)))

def usages(archive):
    seen = Counter()
    terms = Counter()
    def scan(n,t):
        if not t:
            return
        ty=t[0]
        if type(ty)==int or ty=='n':
            assert len(t)==(3 if ty=='n' else 4)
            scan(n-(ty=='n'),t[-2])
            scan(n,t[-1])
            return
        if ty in ('w','p','c'):
            terms['combinations']+=1
            for key,mult in t[{'w':2,'c':4,'p':1}[ty]]:
                if key[0]==20:
                    _,k,u,v,p,q=key
                    assert 7<=k<=n<=120 and 0<=q<=p
                    seen[((n+9)//10*10,k,p,q)]+=1
            if ty!='p':
                scan(n,t[-1])
        else:
            assert ty in ('v','s')
    start=80
    with zipfile.ZipFile(archive) as z:
        for x in ('lower','inner','nearby','middle','center','west','east'):
            for a,n,t in json.loads(lzma.decompress(z.read('check/large/'+x+'.xz'))):
                assert a==start<=n
                start=n+1
                scan(n,t)
                terms['ranges']+=1
    assert start==1000 and terms=={'combinations':357168,'ranges':323}
    return seen

def envelope():
    return ([(79,t,[15,24,33,42,54,67][min(t,11)-6]) for t in range(6,80)]+
            [(90,7,21)]+[(120,t,33 if t==8 else 42) for t in range(8,121)])
