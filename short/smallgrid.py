"""Independently bound the loss at one per crooked row. Used in Appendix B.2 of the paper."""
from itertools import combinations
from math import gcd,lcm
from functools import lru_cache

def power(S):
    for count in range(len(S)+1):
        for s in combinations(sorted(S),count):yield frozenset(s)

def need(ok,msg):
    if not ok:raise ArithmeticError(msg)

@lru_cache(None)
def div(g):
    return frozenset(x for x in range(1,g+1) if g%x==0)
@lru_cache(None)
def phi(d):
    return sum(gcd(i,d)==1 for i in range(1,d+1))

@lru_cache(None)
def covers(D,u,x):
    above={r for r in D if r>u and r%u==0}
    force={r for r in above if gcd(r,x)==u}
    for C in power(above-force):
        if all(gcd(r,t)!=u for r,t in combinations(above-force-C,2)):
            return len(force)+len(C)
    raise ArithmeticError('cover')

def stats(D,g):
    missing={d for d in div(lcm(*D))-D if div(d)-{d}<=D}
    def bill(x):
        return sum(min(2,((26-g)*u)//g)*covers(D,u,x) for u in D)
    zero=len(missing)-sum(phi(d) for d in D if d>1)+bill(0)
    largest=[v for v in D if not any(r!=v and r%v==0 for r in D)]
    def best(v):
        X=[x for x in div(lcm(*D)) if x%v==0 and lcm(*(div(x)&D))==x]
        def term(x):
            return sum(x%d!=0 for d in missing)-sum(phi(d) for d in D if x%d!=0)+bill(x)
        return max(min(term(x),term(y)) for x in X for y in X if gcd(x,y)==v)
    reserve=min(best(v) for v in largest)
    return zero,reserve

def domains(g):
    for D in power(div(g)):
        if sum(len(div(d))==2 for d in D)<2:continue
        if all(div(d)<=D for d in D):yield D

if __name__=='__main__':
    allpairs=[]
    for g in range(1,27):
        values=[stats(D,g) for D in domains(g)]
        print('gap',g,'ideals',len(values),'prices',sorted(set(values)))
        allpairs+=values
    for s in range(4,25):
        loss=max([0]+[min(z+s-3,r) for z,r in allpairs])
        req=1+(s>=8)+(s>=14)
        print('length',s,'loss',loss,'budget',req)
        need(loss<=req,('loss',s))
    print('complete',len(allpairs),21)
