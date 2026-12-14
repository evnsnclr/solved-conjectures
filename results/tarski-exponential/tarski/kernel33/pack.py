"""Stream the pinned Lean 4.33.1 proof and pack all data for the native kernel.

Adapts the kernel34 encoder. Declaration data, expression fields and
indices are independently checked against the original stream.
"""
from collections import Counter
from compression import zstd
from pathlib import Path
import hashlib,json,re,struct,sys

ARCHIVE='18f4edc597bf49505bcf8c6159c9947e313f49b5a907cb3ffb4a4dde0469b307'
ALL='88cec761e1e4c96f4685390318a261a48131ff28ced4ed1667fbb87e351181dc'
RELEASE='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
src,out=map(Path,sys.argv[1:])
counts=[1,1,0]
binds={'default':0,'implicit':1,'strictImplicit':2,'instImplicit':3}
stats=Counter()
word,pair,triple,quad,five,six=[struct.Struct(f'<{j}I').pack for j in range(1,7)]

def string(s):
    b=s.encode()
    put(word(len(b)))
    put(b)

def indices(xs):
    put(word(len(xs)))
    for x in xs: put(word(x))

def exact(d,keys):
    if set(d)!=set(keys.split()):
        raise ValueError(('unknown fields',d,keys))

def info(m,extras):
    exact(m,'name type levelParams '+extras)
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
        info(x,{'axiom':'isUnsafe','quot':'kind','def':'all value hints safety',
                'thm':'all value','opaque':'all value isUnsafe'}[tag])
        if tag=='quot':
            put(word({'type':0,'ctor':1,'lift':2,'ind':3}[x['kind']]))
        if tag in ('def','thm','opaque'):
            put(word(x['value']))
            indices(x['all'])
            if tag=='def':
                h=x['hints']
                if isinstance(h,dict):exact(h,'regular')
                put(word(0 if h=='opaque' else 1 if h=='abbrev' else h['regular']+2))
    elif tag=='inductive':
        exact(x,'types ctors recs')
        put(pair(22,len(x['types'])))
        for t in x['types']:
            info(t,'numParams numIndices all ctors numNested isRec isUnsafe isReflexive')
            put(pair(t['numParams'],t['numIndices']))
            indices(t['all'])
            indices(t['ctors'])
            put(triple(t['numNested'],t['isRec'],t['isReflexive']))
            stats['types']+=1
        put(word(len(x['ctors'])))
        for c in x['ctors']:
            info(c,'induct cidx numParams numFields isUnsafe')
            put(quad(c['induct'],c['cidx'],c['numParams'],c['numFields']))
            stats['ctors']+=1
        put(word(len(x['recs'])))
        for r in x['recs']:
            info(r,'all numParams numIndices numMotives numMinors rules k isUnsafe')
            indices(r['all'])
            put(six(r['numParams'],r['numIndices'],r['numMotives'],r['numMinors'],r['k'],len(r['rules'])))
            stats['recs']+=1
            for q in r['rules']:
                exact(q,'ctor nfields rhs')
                put(triple(q['ctor'],q['nfields'],q['rhs']))
                stats['rules']+=1
    else: raise ValueError(tag)

def digest(f):
    with f.open('rb') as h:return hashlib.file_digest(h,'sha256').hexdigest()

if digest(src)!=ARCHIVE:raise ValueError('wrong compressed input')
print('archive',ARCHIVE,flush=True)
full=hashlib.sha256()
fast=re.compile(rb'\{"app":\{"arg":([0-9]+),"fn":([0-9]+)\},"ie":([0-9]+)\}\n').fullmatch
with zstd.open(src,'rb') as f,out.open('xb',buffering=1<<20) as g:
    meta=next(f)
    full.update(meta)
    size=len(meta)
    head=json.loads(meta)['meta']
    if head['lean']['githash']!=RELEASE or head['format']['version']!='3.1.0':
        raise ValueError('unexpected release')
    put=g.write
    put(triple(0,0,0))
    milestone=5000000
    for raw in f:
        full.update(raw)
        size+=len(raw)
        app=fast(raw)
        if app:
            if int(app[3])!=counts[2]:raise ValueError('expression order')
            counts[2]+=1
            put(triple(10,int(app[2]),int(app[1])))
            stats['app']+=1
        else:
            row=json.loads(raw)
            if len(row)==2:
                j=2 if 'ie' in row else 0 if 'in' in row else 1
                i=row.pop(('in','il','ie')[j])
                if counts[j]!=i:raise ValueError(('ordering',i,counts))
                counts[j]+=1
            (tag,x),=row.items()
            emit(tag,x)
        if counts[2]>=milestone:
            print('expressions',counts[2],flush=True)
            milestone+=5000000
    if full.hexdigest()!=ALL or size!=2627225434:raise ValueError(('proof digest',size,full.hexdigest()))
    if sum(stats[t] for t in ('types','ctors','recs','quot','def','opaque','axiom','thm'))!=244915:
        raise ValueError(('constant count',stats))
    put(word(0))
    g.seek(0)
    put(triple(*counts))
print('stream',size,full.hexdigest())
print('counts',counts,'tags',stats,flush=True)
print('pack',out.stat().st_size,digest(out))
