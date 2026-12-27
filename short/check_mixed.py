"""Validate the entire response of the colouring program, detecting missing interiors and empty messages.

Used by geometry.py while the program runs and by verify_geometry.py when the logs are read again.
negative() damages a correct response in nine ways and requires that each is refused."""
from collections import defaultdict
def expect(b,msg):
    if not b:raise ValueError(msg)
def check(inputs,result,allow_fail=False):
    expect(inputs and result and inputs.endswith('\n') and result.endswith('\n'),'truncated data')
    lines=iter(result.splitlines())
    rows=inputs.splitlines()
    def pull():
        s=next(lines,None)
        expect(s is not None,'truncated record')
        return s.split()
    failed=[]
    summary=defaultdict(list)
    for row in rows:
        key,n,_,_,_,_,_,_,_,_,target=row.split()
        n,target=map(int,(n,target))
        def one(mod,res):
            fields=pull()
            expect(fields[:2]==['test',key],'wrong test')
            order,limit,m,r,runs,nodes,gone,cut,vertices,colors,accepted=map(int,fields[2:])
            expect((order,limit,m,r)==(n,target,mod,res),'wrong position')
            expect(accepted in (0,1) and runs>=0 and 1<=nodes<2<<(n) and min(gone,cut,vertices,colors)>=0,'invalid counter')
            expect(bool(accepted)==(colors<target),'status/count mismatch')
            if accepted:
                expect(gone+cut+vertices==1<<n,'incomplete row census')
                expect(nodes%2==1 and vertices+cut<=(nodes+1)//2,'invalid tree')
                expect(colors<=vertices<=2000000 and bool(colors)==bool(vertices),'bad palette')
                summary[n].append((vertices,colors,target-colors))
            return accepted
        ok=one(1,0) or all(one(6,r) for r in range(6))
        if not ok:
            failed.append(key)
            expect(allow_fail,('unresolved',key))
        expect(pull()==['end',key,str(int(ok))],'end mismatch')
    expect(pull()==['total',str(len(rows)),str(len(failed))],'total mismatch')
    expect(next(lines,None) is None,'excess data')
    return summary,failed

def display(summary):
    for n,stats in sorted(summary.items()):
        print(n,len(stats),sum(x[0] for x in stats),max(x[0] for x in stats),max(x[1] for x in stats),min(x[2] for x in stats))

def negative(query,text):
    rows=text.splitlines()
    i=max(i for i,s in enumerate(rows) if s.startswith('test '))
    a=rows[i].split()
    b=a.copy();b[8]=str(int(b[8])+1)
    c=a.copy();c[4]='6'
    d=a.copy();d[11]=d[3]
    for name,val in [('silent',''),('truncated',text[:-1]),('missing',rows[:i]+rows[i+1:]),
        ('duplicate',rows[:i+1]+rows[i:]),('bad count',rows[:i]+[' '.join(b)]+rows[i+1:]),
        ('phase',rows[:i]+[' '.join(c)]+rows[i+1:]),('equality',rows[:i]+[' '.join(d)]+rows[i+1:]),
        ('no footer',rows[:-1]),('extra',rows+[rows[-1]])]:
        if isinstance(val,list):val='\n'.join(val)+'\n'
        try:check(query,val)
        except ValueError as e: print('REJECT',name,e)
        else:raise AssertionError(name)
