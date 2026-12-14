"""Index the MIT and bridge exports by structural correspondence. This does NOT check proofs.
Names and levels use exact structural equality. Expressions ignore binder names and
binder styles, both erased by Lean's Expr BEq. All remaining expression data match.
Only a projection of the reference graph (OAI nodes also present in FC) is stored.
"""
from array import array
from collections import Counter
import hashlib, json, re, sys, time
from pathlib import Path

NS = "TarskiExponentialFunctionProblem"
SC = "OAI.NumberTheory.Transcendence.schanuel"
REAL = NS + ".RealSchanuelConjecture"
BRIDGE = NS + ".realSchanuelConjecture_of_schanuelConjecture"
ROOT = NS + ".realSchanuel"
PROJECT = {x:tuple(x.split('.')) for x in [SC,REAL,BRIDGE,ROOT]}
ALLOWED = {("Classical","choice"),("Quot","sound"),("propext",)}
MIT = "b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556"
TAGS = ('in','il','ie')
DECLS = {'axiom','quot','inductive','def','thm','opaque'}
def digest(path):
    with open(path,'rb') as h:
        return hashlib.file_digest(h,'sha256').hexdigest()
def reject(msg):
    raise RuntimeError(msg)
def decl_members(tag,z):
    if tag not in DECLS: reject(('unknown kind',tag))
    if tag=='inductive':
        return z['types']+z['ctors']+z['recs']
    return [z]
def audit(tag,z,names):
    members=decl_members(tag,z)
    for val in members:
        if val.get('isUnsafe',False) or val.get('safety','safe')!='safe':
            reject(('unsafe or partial',val.get('name')))
    if tag=='axiom':
        name=names[z['name']]
        if name not in ALLOWED: reject(('unexpected axiom',name))
        print('axiom',name,flush=True)
    return tuple(v['name'] for v in members)
class Identity:
    def __getitem__(self,index): return index
class Canonical:
    def __init__(self):
        self.N=self.L=self.E=Identity()
        self.names=[()]
        self.nxt=[1,1,0]
        self.decls={}
        self.count=Counter()
        self.axioms=set()
    def key(self,j,tag,z):
        n,l,e=self.N,self.L,self.E
        if j==0:
            if tag=='str': val=z['str']
            elif tag=='num': val=z['i']
            else: reject(('unknown name',tag))
            self.names.append(self.names[z['pre']]+(val,))
            return (n[z['pre']],val)
        if j==1:
            if tag=='param': return (tag,n[z])
            if tag=='succ': return (tag,l[z])
            if tag in ['max','imax']: return (tag,l[z[0]],l[z[1]])
            reject(('unknown level',tag))
        if tag in ['bvar','strVal','natVal']: return (tag,z)
        if tag=='sort': return (tag,l[z])
        if tag=='const': return (tag,n[z['name']],tuple(l[u] for u in z['us']))
        if tag=='app': return (tag,e[z['fn']],e[z['arg']])
        if tag in ['forallE','lam']: return (tag,e[z['type']],e[z['body']])
        if tag=='letE': return (tag,e[z['type']],e[z['value']],e[z['body']],z['nondep'])
        if tag=='proj': return (tag,n[z['typeName']],z['idx'],e[z['struct']])
        reject(('unknown expression',tag))
    def emit(self,j,i,key):
        if self.nxt[j]!=i: reject(('discontinuous index',j,i,self.nxt[j]))
        self.nxt[j]=i+1
    def dec(self,tag,z):
        self.count[tag]+=1
        ids=audit(tag,z,self.names)
        if tag=='axiom': self.axioms.add(self.names[ids[0]])
        return ids
    def read(self,path):
        # The two most common primitive encodings have a short ASCII fast path.
        fast=re.compile(rb'\{"app":\{"arg":([0-9]+),"fn":([0-9]+)\},"ie":([0-9]+)\}\n').fullmatch
        with open(path,'rb') as f:
            self.meta=json.loads(next(f))['meta']
            if self.meta['format']['version']!='3.1.0' or self.meta['lean']['version']!='4.34.1':
                reject(self.meta)
            t=time.monotonic()
            for lineno,line in enumerate(f):
                if lineno and not lineno%5000000: print(lineno,round(time.monotonic()-t,1),flush=True)
                app=fast(line)
                if app:
                    e=self.E
                    self.emit(2,int(app[3]),('app',e[int(app[2])],e[int(app[1])]))
                    continue
                d=json.loads(line)
                if 'ie' in d: j=2
                elif 'in' in d: j=0
                elif 'il' in d: j=1
                else:
                    if len(d)!=1: reject(d)
                    self.dec(*next(iter(d.items())))
                    continue
                i=d.pop(TAGS[j])
                if len(d)!=1: reject(d)
                self.emit(j,i,self.key(j,*next(iter(d.items()))))
        if self.axioms!=ALLOWED: reject(self.axioms)
        print('read',path,self.nxt,self.count,flush=True)
class Local(Canonical):
    def __init__(self):
        super().__init__()
        self.lookup=[{}, {}, {}]
    def emit(self,j,i,key):
        super().emit(j,i,key)
        tab=self.lookup[j]
        if key in tab: reject(('duplicate local node',j,i,key,tab[key]))
        tab[key]=i
    def dec(self,tag,z):
        ids=super().dec(tag,z)
        if ids[0] in self.decls: reject(('duplicate local declaration',ids))
        self.decls[ids[0]]=(tag,z)
        return ids

class Overlap(Canonical):
    def __init__(self,local):
        super().__init__()
        self.local=local
        self.rev=[array("i",[0]),array("i",[0]),array("i")]
        self.N,self.L,self.E=self.rev
        self.offsets=[[-1]*n for n in local.nxt]
        self.offsets[0][0]=self.offsets[1][0]=0
        self.extra={}
        self.allids=set()
    def emit(self,j,i,key):
        super().emit(j,i,key)
        k=self.local.lookup[j].get(key,-1)
        self.rev[j].append(k)
        if k>=0:
            if self.offsets[j][k]>=0: reject(('duplicate shared node',j,k,i))
            self.offsets[j][k]=i
    def dec(self,tag,z):
        ids=super().dec(tag,z)
        if self.allids.intersection(ids): reject(('duplicate OAI declaration',ids))
        self.allids.update(ids)
        k=self.N[ids[0]]
        if k>=0 and k in self.local.decls:
            self.decls[k]=(tag,z)
        if tag=='thm' and self.names[z['name']]==PROJECT[SC]:
            self.extra['complex']=z
        return ids
    def result(self):
        if 'complex' not in self.extra: reject('missing Schanuel')
        if self.meta!=self.local.meta: reject('compiler metadata mismatch')
        extra=set(p for p in self.names if p in PROJECT.values())
        if extra!={PROJECT[SC]}: reject(extra)
        return dict(self.extra,meta=self.meta,positions=self.offsets,counts=self.nxt,
                    shared=self.decls,occupied=sorted(self.allids),oai_kinds=self.count,fc_kinds=self.local.count)

if __name__=='__main__':
    solution,bridge,index=sys.argv[1:]
    if digest(solution)!=MIT: reject('MIT hash mismatch')
    loc=Local()
    loc.read(bridge)
    ref=Overlap(loc)
    ref.read(solution)
    data=ref.result()
    data.update(mit_sha256=MIT,bridge_sha256=digest(bridge))
    print('complex',data['complex'],'shared entries',len(ref.decls),'of',len(loc.decls))
    with open(index,'x') as out:
        json.dump(data,out,separators=(',',':'))
