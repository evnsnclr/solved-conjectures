"""Collect actual clashes of Ax support names with the MIT export.

Before joining, give clashing constants copied from the upstream proof their
own names. Every term then gets rechecked under this spelling. Public target
names, primitive name identities and all declaration types and bodies are
preserved apart from this injection on constant names.
"""
import hashlib,json,sys
from pathlib import Path

allowed={'AxField':{'IntermediateField','AlgebraicIndependent','IsAlgebraic','Transcendental'},'AxLaurent':{'LaurentSeries'},'AxEuler':{'LaurentSeries'}}
def digest(path):
    with Path(path).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def members(line):
    [(tag,d)]=json.loads(line).items()
    return d['types']+d['ctors']+d['recs'] if tag=='inductive' else [d]

def parts(names,row):
    v=row.get('str',row.get('num'))
    return names[v['pre']]+(v.get('str',v.get('i')),)

def check_stream(src,own):
    # All expression records are subsequently audited by scan.py and Nanoda.
    # This pass needs name and declaration records only.
    names=[()]
    matches={}
    found=set()
    with Path(src).open('rb') as inp:
        next(inp)
        for line in inp:
            if b'"ie":' in line or b'"il":' in line:continue
            if b'"in":' in line:
                row=json.loads(line)
                if row['in']!=len(names):raise ValueError('name index')
                names.append(parts(names,row));continue
            for d in members(line):
                nm=names[d['name']]
                if nm in own:matches[nm]=own[nm]
                if nm[0] in {'IntermediateField','LaurentSeries','AlgebraicIndependent','IsAlgebraic','Transcendental'}:
                    found.add(nm)
    return matches,found

def main(origins,solution,local,isolated,report):
    if digest(solution)!='b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556':
        raise ValueError('upstream hash')
    own={}
    for line in Path(origins).read_text().splitlines():
        m,n=json.loads(line)
        if n[0] in allowed.get(m,set()):
            own[tuple(n)]=m
    clashes,existing=check_stream(solution,own)
    names=[()]
    renamed=[()]
    allnew=set()
    reportrows=[]
    edited=[]
    with Path(local).open('rb') as inp,Path(isolated).open('xb') as out:
        out.write(next(inp))
        for line in inp:
            if b'"ie":' in line or b'"il":' in line:
                out.write(line)
                continue
            if b'"in":' in line:
                row=json.loads(line)
                if row['in']!=len(names):raise ValueError('name index')
                old=parts(names,row)
                names.append(old)
                if old in clashes and parts(renamed,row)==old:
                    if 'str' not in row:raise ValueError(('numeric clash',old))
                    row['str']['str']='TarskiAxPort_'+row['str']['str']
                    line=json.dumps(row,separators=(',',':'),ensure_ascii=False).encode()+b'\n'
                    edited.append(row['in'])
                new=parts(renamed,row)
                if new in allnew:raise ValueError(('name collision',old,new))
                allnew.add(new)
                renamed.append(new)
            else:
                for dec in members(line):
                    i=dec['name']
                    old=names[i];new=renamed[i]
                    if old!=new:
                        if old not in own or new in existing:
                            raise ValueError(('unexpected rename',old,new))
                        reportrows.append(dict(module=own[old],name=old,new=new,index=i))
            out.write(line)
    data=dict(origin_map=digest(origins),solution=digest(solution),local=digest(local),
              isolated=digest(isolated),edited_name_records=edited,renamed_declarations=reportrows)
    with Path(report).open('x') as f:
        json.dump(data,f,indent=2,ensure_ascii=False);f.write('\n')
    print('Renamed',len(reportrows),'copied declarations through',len(edited),'name records')
if __name__=='__main__':main(*sys.argv[1:])
