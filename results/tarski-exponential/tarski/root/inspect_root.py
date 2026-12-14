"""Recover the application and every target argument from the actual checker bytes.

The two positional inputs are the plain MIT solution and the plain suffix.
The checker validates the proofs. This independent shape test uses the
monotonically numbered records of lean4export for indexed lookups.
"""
from functools import cache
import hashlib,json,mmap,re,sys
from pathlib import Path

here=Path(__file__).resolve().parent
ns='TarskiExponentialFunctionProblem.'
expected=ns+'tarski_exponential_function_problem'
def require(p,why):
    if not p:
        raise ValueError(why)
def tight(s):
    return re.sub(r'\s+','',s)
def main(solution,suffix):
    merge=json.loads((here/'evidence/merge.json').read_text())
    require(merge['target']==expected,'unexpected target')
    total=hashlib.sha256()
    tables=[]
    for file,key in [(solution,'solution_sha256'),(suffix,'suffix_sha256')]:
        part=hashlib.sha256()
        with file.open('rb') as f:
            data=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
            for b in iter(lambda:f.read(2**20),b''):
                part.update(b)
                total.update(b)
        require(merge[key]==part.hexdigest(),key)
        tables.append(data)
    require(merge['result_sha256']==total.hexdigest(),'combined input')
    @cache
    def get(tag,i):
        n=merge['oai_counts'][{'in':0,'ie':2}[tag]]
        data=tables[int(i>=n)]
        low,high=0,len(data)
        token=('"'+tag+'":').encode()
        while low<high:
            mid=(low+high)//2
            start=data.rfind(b'\n',0,mid)+1
            pos=data.find(token,start,high)
            if pos<0:
                high=start
                continue
            start=data.rfind(b'\n',0,pos)+1
            end=data.find(b'\n',pos)
            if end<0:
                end=len(data)
            d=json.loads(data[start:end])
            if d[tag]==i:
                d.pop(tag)
                return d
            if d[tag]<i:
                low=end+1
            elif start==high:
                break
            else:
                high=start
        raise ValueError(('missing record',tag,i))
    @cache
    def name(i):
        row=get('in',i)['str']
        require(re.fullmatch(r'[A-Za-z0-9_]+',row['str']),('name component',row['str']))
        return (name(row['pre'])+'.' if row['pre'] else '')+row['str']
    @cache
    def expr(i):
        row=get('ie',i)
        if 'app' in row:
            v=row['app']
            return 'Lean.Expr.app ('+expr(v['fn'])+') ('+expr(v['arg'])+')'
        v=row['const']
        require(all(u==0 for u in v['us']),('nonzero universe',v))
        return 'Lean.Expr.const `'+name(v['name'])+' ['+', '.join('Lean.Level.zero' for _ in v['us'])+']'
    def application(i):
        v=get('ie',i)['app']
        def cname(j):
            d=get('ie',j)['const']
            require(d['us']==[],('application universes',d))
            return name(d['name'])
        return [cname(v['fn']),cname(v['arg'])]
    records=merge['discharged'][expected]
    data=tables[1]
    last=json.loads(data[data.rfind(b'\n',0,len(data)-1)+1:])['thm']
    require(last==records['declaration'],'unexpected last declaration')
    require(last['all']==[last['name']] and last['levelParams']==[],'root parameters')
    require(name(last['name'])==expected,'root name')
    conclusion=expr(last['type'])
    target=(here/'evidence/target.txt').read_text()
    require(tight(conclusion)==tight(target),'target syntax')
    parents=[application(last['value']),application(merge['declaration']['value'])]
    require(parents==[['TarskiDC.macintyre_wilkie',ns+'realSchanuel'],
                      [ns+'realSchanuelConjecture_of_schanuelConjecture','OAI.NumberTheory.Transcendence.schanuel']],
            'proof applications')
    parent=records['parent']
    require(name(parent['name'])==parents[0][0],'parent name')
    require(name(merge['declaration']['name'])==parents[0][1],'real Schanuel name')
    conditional=get('ie',parent['type'])['forallE']
    require(name(get('ie',conditional['type'])['const']['name'])==ns+'RealSchanuelConjecture','domain')
    require(conditional['body']==last['type'],'body')
    print(json.dumps(dict(root=expected,input_sha256=total.hexdigest(),root_record=last,
          applications=parents,explicit_target=conclusion,
          lean_repr_sha256=hashlib.sha256(target.encode()).hexdigest()),indent=2))
if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
