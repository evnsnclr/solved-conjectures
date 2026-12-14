"""Encode pinned Schanuel proof terms plus the arithmetic bridge.

Produces a compact sequence of unsigned little-endian words, UTF-8 string
payloads and declaration boundaries for the Lean 4.33.1 reader. The compiler
regenerates recursors and constructor metadata from inductive declarations.
The packed result must match the previously checked reader input exactly.
"""
import hashlib, itertools, json, struct, subprocess, sys
from collections import Counter
from pathlib import Path

MIT = 'b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556'
RELEASE = '5045d0056413266e57c625dcd7c365b10e377c52'
ARCHIVE = '2eccf6d224366d322ffcb03bbfa776bd79e32ce6251ffd00d975449414fb704a'
EXT = 'ca8aa6ce6922501431d674e93c186766c8e4f2b47ac6efe1ab01c6f93f2b1c71'
SUFFIX = 'e5341205a57e45266f1f519e4cf6a93ad7ab5fbf241d0fe642e90c0338679d82'
JOINED = '7bb1e91f38819dea546872266aa785c6d290e7f4ddd140b62e2140ba75c769d0'
PACK = 'c3cc1c59a51fd09a1cb1a335bef0521b93679d6aff66a9423225f77aad1cbb83'
src, suffix, out = map(Path,sys.argv[1:])
digest = hashlib.sha256()

def verify(path, expected):
    with path.open('rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest() != expected:
            raise ValueError(f'unexpected bytes in {path}')

def rows(path, archive, plain):
    verify(path, archive)
    h = hashlib.sha256()
    with subprocess.Popen(['zstd', '-dcq', '--', str(path)], stdout=subprocess.PIPE) as z:
        with z.stdout as f:
            for row in f:
                digest.update(row)
                h.update(row)
                yield row
        if z.wait() != 0 or h.hexdigest() != plain:
            raise ValueError(f'cannot decode {path} with expected digest')
    print(path.name, plain, flush=True)

counts = [1,1,0]
binds = {'default':0,'implicit':1,'strictImplicit':2,'instImplicit':3}
stats = Counter()
word = struct.Struct('<I').pack
pair = struct.Struct('<2I').pack
triple = struct.Struct('<3I').pack
quad = struct.Struct('<4I').pack
five = struct.Struct('<5I').pack
six = struct.Struct('<6I').pack

def string(s):
    b=s.encode()
    put(word(len(b)))
    put(b)

def indices(xs):
    put(word(len(xs)))
    for x in xs: put(word(x))

def info(m):
    if m.get('isUnsafe',False) or m.get('safety','safe')!='safe':
        raise ValueError('not safe')
    put(pair(m['name'],m['type']))
    indices(m['levelParams'])

def emit(tag,x):
    stats[tag]+=1
    if tag=='str':
        put(pair(1,x['pre']))
        string(x['str'])
    elif tag=='num': put(triple(2,x['pre'],x['i']))
    elif tag=='param': put(pair(3,x))
    elif tag=='succ': put(pair(4,x))
    elif tag=='max': put(triple(5,*x))
    elif tag=='imax': put(triple(6,*x))
    elif tag=='bvar': put(pair(7,x))
    elif tag=='sort': put(pair(8,x))
    elif tag=='const':
        put(pair(9,x['name']))
        indices(x['us'])
    elif tag=='app': put(triple(10,x['fn'],x['arg']))
    elif tag in ('lam','forallE'):
        put(five(11 if tag=='lam' else 12,x['name'],x['type'],x['body'],binds[x['binderInfo']]))
    elif tag=='letE':
        put(six(13,x['name'],x['type'],x['value'],x['body'],int(x['nondep'])))
    elif tag=='proj': put(quad(14,x['typeName'],x['idx'],x['struct']))
    elif tag in ('natVal','strVal'):
        put(word(15 if tag=='natVal' else 16))
        string(x)
    elif tag in ('axiom','quot','def','thm','opaque'):
        put(word({'axiom':17,'quot':18,'def':19,'thm':20,'opaque':21}[tag]))
        info(x)
        if tag in ('def','thm','opaque'):
            put(word(x['value']))
            indices(x['all'])
            if tag=='def':
                h=x['hints']
                put(word(0 if h=='opaque' else 1 if h=='abbrev' else h['regular']+2))
    elif tag=='inductive':
        put(triple(22,x['types'][0]['numParams'],len(x['types'])))
        for t in x['types']:
            info(t)
            cs=[c for c in x['ctors'] if c['induct']==t['name']]
            if [c['name'] for c in cs]!=t['ctors']:
                raise ValueError('constructor order')
            put(word(len(cs)))
            for c in cs: info(c)
        indices([r['name'] for r in x['recs']])
        if any(r['isUnsafe'] for r in x['recs']): raise ValueError('unsafe recursor')
    else: raise ValueError(tag)

with out.open('xb',buffering=1<<20) as g:
    f = rows(src, ARCHIVE, MIT)
    head=json.loads(next(f))['meta']
    if head['lean']['githash']!=RELEASE or head['format']['version']!='3.1.0':
        raise ValueError('unexpected release')
    put=g.write
    put(triple(1168651,10902,36405538))
    for raw in itertools.chain(f, rows(suffix, SUFFIX, EXT)):
        row=json.loads(raw)
        if len(row)==2:
            j=2 if 'ie' in row else 0 if 'in' in row else 1
            i=row.pop(('in','il','ie')[j])
            if counts[j]!=i:raise ValueError(('ordering',i,counts))
            counts[j]+=1
            if j==2 and i%5000000==0: print('expressions',i,flush=True)
        (tag,x),=row.items()
        emit(tag,x)
    if counts!=[1168651,10902,36405538]:raise ValueError(counts)
    put(word(0))
print('counts',counts,'tags',stats,flush=True)
if digest.hexdigest() != JOINED:
    raise ValueError('wrong joined stream')
verify(out, PACK)
print('joined', JOINED, 'packed', PACK)
