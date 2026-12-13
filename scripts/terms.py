"""Canonical fingerprints for export format 3.1.0. Bound variable labels and binder hints are omitted. No constant name substitutions."""
from pathlib import Path
import hashlib, json, subprocess, sys, time
from array import array
HERE=Path(__file__).resolve().parent
ALIASES={}
FINAL='Erdos364.erdos_364.variants.strong'
STEP='Gap364.strong_of_forms'
def digest(path):
    with path.open("rb") as f:return hashlib.file_digest(f,'sha256').hexdigest()
def H(b):return hashlib.sha256(b).digest()
def jbytes(x):return json.dumps(x,separators=(',',':'),sort_keys=True).encode()
def compute(arc):
    names=[()];namehashes=[H(b'[]')]
    levels=[H(b'zero')]
    exprs=bytearray()
    bodies=array('I')
    def expr(n):
        i=n*32
        if i+32>len(exprs) or i<0:raise ValueError(n)
        return bytes(exprs[i:i+32])
    ds={}
    def record(kind,z):
        original=names[z['name']]
        name='.'.join(map(str,original))
        assert name not in ds,name
        ty=expr(z['type']).hex()
        val=expr(z['value']).hex() if 'value' in z else None
        if name==STEP:
            # Remove the universally quantified degree function and the one hypothesis.
            t=z['type']
            for _ in range(2):
                assert bodies[t] != 0xffffffff
                t=bodies[t]
            ds['$conditional_conclusion']=('conclusion',expr(t).hex(),None,None)
        d=z.copy()
        for k in ('type','value','name'): d.pop(k,None)
        for k in ('all','levelParams','ctors'):
            if k in d:d[k]=[names[i] for i in d[k]]
        if 'induct' in d: d['induct']=names[d['induct']]
        for rule in d.get('rules',[]):
            rule['rhs']=expr(rule['rhs']).hex()
            if 'ctor' in rule:rule['ctor']=names[rule['ctor']]
        ds[name]=(kind,ty,val,H(jbytes(d)).hex())
    start=time.monotonic()
    p=subprocess.Popen(['zstd','-qdc',arc],stdout=subprocess.PIPE,bufsize=1048576)
    with p.stdout as stream:
        top=json.loads(next(stream))['meta']
        assert top['lean']['version']=='4.34.1' and top['format']['version']=='3.1.0'
        for raw in stream:
            j=json.loads(raw)
            if 'ie' in j:
                i=j.pop('ie')
                assert i==len(bodies)
                (t,x),=j.items()
                body=0xffffffff
                if t=='app':h=H(b'A'+expr(x['fn'])+expr(x['arg']))
                elif t=='const':
                    h=H(b'C'+namehashes[x['name']]+b''.join(levels[u] for u in x['us']))
                elif t=='bvar':h=H(b'B'+str(x).encode())
                elif t=='forallE' or t=='lam':
                    h=H((b'F' if t=='forallE' else b'L')+expr(x['type'])+expr(x['body']))
                    if t=='forallE':body=x['body']
                elif t=='sort':h=H(b'S'+levels[x])
                elif t=='natVal':h=H(b'N'+x.encode())
                elif t=='strVal':h=H(b'T'+x.encode())
                elif t=='letE':h=H(b'E'+expr(x['type'])+expr(x['value'])+expr(x['body']))
                elif t=='proj':
                    h=H(b'P'+namehashes[x['typeName']]+expr(x['struct'])+str(x['idx']).encode())
                else:raise ValueError(t)
                exprs.extend(h);bodies.append(body)
                if i and i%5000000==0:print('processed',i,'expressions',round(time.monotonic()-start,1),'seconds',flush=True)
            elif 'in' in j:
                assert j.pop('in')==len(names)
                (t,x),=j.items()
                assert t in ('str','num')
                n=names[x['pre']]+(x['str'] if t=='str' else x['i'],)
                names.append(n);namehashes.append(H(jbytes(ALIASES.get(n,n))))
            elif 'il' in j:
                assert j.pop('il')==len(levels)
                (t,x),=j.items()
                if t in ('max','imax'): h=H(t.encode()+levels[x[0]]+levels[x[1]])
                elif t=='param':h=H(b'param'+namehashes[x])
                elif t=='succ':h=H(b'succ'+levels[x])
                else:raise ValueError(t)
                levels.append(h)
            else:
                (t,x),=j.items()
                if t=='inductive':
                    for field in ('types','ctors','recs'):
                        for z in x[field]:record(field,z)
                else:
                    assert t in ('axiom','def','opaque','thm','quot')
                    record(t,x)
    assert p.wait()==0
    print(arc.parent.name,'expressions',len(bodies),'declarations',len(ds)-int(STEP in ds),'time',round(time.monotonic()-start,1),flush=True)
    return ds
