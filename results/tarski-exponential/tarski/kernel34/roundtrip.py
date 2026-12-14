"""Decode the compact pack back to every original NDJSON record.

Compare without relying on the packer's code or on reindexing after export.
The metadata header comes from the pinned version. Map-key order and JSON
string escapes can differ but all tags, fields, values and indices must agree.
"""
import hashlib,json,mmap,struct,sys
from pathlib import Path

src,ext,packed=map(Path,sys.argv[1:])
full=hashlib.sha256()
metadata={'meta':{'exporter':{'name':'lean4export','version':'3.1.0'},
                  'format':{'version':'3.1.0'},
                  'lean':{'githash':'5045d0056413266e57c625dcd7c365b10e377c52','version':'4.34.1'}}}
with packed.open('rb') as h:
    data=mmap.mmap(h.fileno(),0,access=mmap.ACCESS_READ)
sha=hashlib.sha256(data).hexdigest()
if sha!='e7ad046d6689d7e31d07cb572450c8cb790ed5bcc9e37a0bab768b9e58a37830':
    raise ValueError('packed file digest')
tags='stop str num param succ max imax bvar sort const app lam forallE letE proj natVal strVal axiom quot def thm opaque inductive'.split()
counts=[1,1,0]
u32=struct.Struct('<I').unpack_from
u64=struct.Struct('<II').unpack_from
pos=0
def word():
    global pos
    n=u32(data,pos)[0];pos+=4
    return n
def words():return [word() for _ in range(word())]
def text():
    global pos
    size=word()
    pos+=size
    return data[pos-size:pos].decode('utf8')
def base():return dict(name=word(),type=word(),levelParams=words())
def inductive():
    types=[dict(**base(),numParams=word(),numIndices=word(),all=words(),ctors=words(),
                numNested=word(),isRec=bool(word()),isReflexive=bool(word()),isUnsafe=False)
           for _ in range(word())]
    ctors=[dict(**base(),induct=word(),cidx=word(),numParams=word(),numFields=word(),isUnsafe=False)
           for _ in range(word())]
    recs=[dict(**base(),all=words(),numParams=word(),numIndices=word(),numMotives=word(),
               numMinors=word(),k=bool(word()),isUnsafe=False,
               rules=[dict(ctor=word(),nfields=word(),rhs=word()) for _ in range(word())])
          for _ in range(word())]
    return dict(types=types,ctors=ctors,recs=recs)
def item(t):
    if t==1:return dict(pre=word(),str=text())
    if t==2:return dict(pre=word(),i=word())
    if t in [3,4,7,8]:return word()
    if t in [5,6]:return [word(),word()]
    if t==9:return dict(name=word(),us=words())
    if t in [11,12]:
        return dict(name=word(),type=word(),body=word(),
                    binderInfo=['default','implicit','strictImplicit','instImplicit'][word()])
    if t==13:return dict(name=word(),type=word(),value=word(),body=word(),nondep=bool(word()))
    if t==14:return dict(typeName=word(),idx=word(),struct=word())
    if t in [15,16]:return text()
    if t==17:return dict(**base(),isUnsafe=False)
    if t==18:return dict(**base(),kind=['type','ctor','lift','ind'][word()])
    if t in [19,20,21]:
        d=dict(**base(),value=word(),all=words())
        if t==19:
            a=word()
            d.update(hints='opaque' if a==0 else 'abbrev' if a==1 else dict(regular=a-2),safety='safe')
        if t==21:d['isUnsafe']=False
        return d
    if t==22:return inductive()
    raise ValueError(t)

want=[word(),word(),word()]
for file in [src,ext]:
    nrows=0
    with file.open('rb') as f:
        if file==src:
            head=next(f)
            full.update(head)
            if json.loads(head)!=metadata:raise ValueError('incorrect metadata')
        for raw in f:
            full.update(raw)
            t=u32(data,pos)[0];pos+=4
            nrows+=1
            if t==10:
                fn,arg=u64(data,pos);pos+=8
                if raw!=b'{"app":{"arg":%d,"fn":%d},"ie":%d}\n'%(arg,fn,counts[2]):
                    raise ValueError((file,nrows,'application'))
                counts[2]+=1
                continue
            row={tags[t]:item(t)}
            if t<17:
                j=0 if t<3 else 1 if t<7 else 2
                row[['in','il','ie'][j]]=counts[j]
                counts[j]+=1
            if row!=json.loads(raw):raise ValueError((file,nrows,row))
    print('recovered',nrows,'records',counts,flush=True)
if word()!=0 or counts!=want or pos!=len(data):raise ValueError('end')
if full.hexdigest()!='e6ebb0748c4568f94949433fc63b8a362b21dbc1e0b4087bb0279e4c30b8b6dd':
    raise ValueError('stream digest')
print('PASS all declaration, level, name, expression and rule records',full.hexdigest())
