"""Actual worker receipts, exact reconstruction, fail-closed mutation checks."""
from pathlib import Path
import json, sys, subprocess
from gates import catalogue_response, replay, stream, compare, sha

if not __debug__:
    raise RuntimeError("Enable assertions")
def reject(name,func,*args):
    try:
        func(*args)
    except (ValueError,TypeError) as e:
        print('REJECT',name,str(e)[:130])
        return
    raise AssertionError(('accepted bad input',name))
def build(root,where,f):
    out=where/('probe-'+f.split('/')[-1])
    subprocess.run(['rustc','--edition=2021','-O','-C','codegen-units=1','-C','overflow-checks=yes',
                    root/(f+'.rs'),'-o',out],check=True,timeout=90)
    return out
def main(root,where):
    root,where=Path(root)/'check',Path(where)
    receipts=json.loads((root/'common/receipts.json').read_text())
    assert (root/'common/gates.py').read_bytes()==Path(__file__).with_name('gates.py').read_bytes()
    exe=build(root,where,'six/shapes')
    for n,k,p in ((79,6,6),(79,6,15)):
        payload=''.join(f'{n} {t} {p}\n' for t in range(k,n+1)).encode()
        raw=subprocess.check_output([exe],input=payload,timeout=90)
        rows=catalogue_response(raw,n,k,p,receipts)
        rows2=raw.splitlines(keepends=True)
        print('PASS shapes',n,k,p,len(rows),rows2[-1].strip())
        reject('silent',catalogue_response,b'',n,k,p,receipts)
        reject('truncated',catalogue_response,raw[:-1],n,k,p,receipts)
        reject('missing footer',catalogue_response,b''.join(rows2[:-1]),n,k,p,receipts)
        reject('prefix domain',catalogue_response,raw.replace(b' 74 ',b' 73 '),n,k,p,receipts)
        if rows:
            mid=len(rows)//2
            reject('interior omission',catalogue_response,b''.join(rows2[:mid]+rows2[mid+1:]),n,k,p,receipts)
            rows2[mid]=rows2[mid-1]
            reject('substituted witness',catalogue_response,b''.join(rows2),n,k,p,receipts)
            reject('false empty',catalogue_response,b'complete 79 6 15 74 0\n',n,k,p,receipts)
    for kind,f in [('pair','pairs/both'),('link','three/links')]:
        exe=build(root,where,f)
        packet=subprocess.run([exe,'short'],capture_output=True,check=True,timeout=300)
        raw,journal=packet.stdout,packet.stderr
        out=replay(kind,journal)
        expected=stream(out)
        compare(raw,expected)
        print('PASS',kind,sha(raw),sha(journal),'boxes',sum(row[1] for row in out),
              'ranks',sum(len(row[2]) for row in out))
        for n,total,rows,end in out:
            print('record',kind,n,total,len(rows),sha(('\n'.join((*rows,end))+'\n').encode('ascii')))
        for title,blob,mark in [('stream',raw,b'rank '),('ledger',journal,b'box '),('ledger',journal,b'row ')]:
            parts=blob.splitlines(keepends=True)
            indices=[i for i,line in enumerate(parts) if line.startswith(mark)]
            assert len(indices)>3
            i=indices[len(indices)//2]
            j=next(z for z in reversed(indices) if z!=i and parts[z]!=parts[i])
            assert 0<i<len(parts)-1
            cases={
                'omission':b''.join(parts[:i]+parts[i+1:]),
                'duplication':b''.join(parts[:i]+parts[i:i+1]+parts[i:]),
                'same count':b''.join(parts[:i]+parts[j:j+1]+parts[i+1:]),
                'truncated':blob[:-2],
                'silent':b''
            }
            for reason,other in cases.items():
                label=(kind,title,mark,reason)
                if title=='stream':
                    reject(label,compare,other,expected)
                else:
                    reject(label,lambda a:compare(raw,stream(replay(kind,a))),other)
    print('PASS actual positive and adversarial worker checks')
if __name__=='__main__':
    main(*sys.argv[1:])
