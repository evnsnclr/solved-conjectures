"""Append an FC certificate extension to the immutable Schanuel export.
Independent replay of the produced file is required. The merger is not a checker.
"""
import json, shutil, sys
from collections import Counter
from pathlib import Path
from scan import NS, SC, REAL, BRIDGE, ROOT, MIT, TAGS, PROJECT, digest, reject, decl_members

def rewrite_primitive(j,d,N,L,E):
    t,v=next(iter(d.items()))
    if j==0: v['pre']=N[v['pre']]
    elif j==1:
        if t=='param': d[t]=N[v]
        elif t=='succ': d[t]=L[v]
        elif t in ['max','imax']: d[t]=[L[a] for a in v]
        else: reject(t)
    elif t=='sort': d[t]=L[v]
    elif t in ['bvar','strVal','natVal']: pass
    elif t=='const':
        v['name']=N[v['name']]
        v['us']=[L[a] for a in v['us']]
    elif t=='app':
        v['fn'],v['arg']=E[v['fn']],E[v['arg']]
    elif t in ['letE','lam','forallE']:
        v['name']=N[v['name']]
        v['type'],v['body']=E[v['type']],E[v['body']]
        if t=='letE': v['value']=E[v['value']]
    elif t=='proj':
        v['typeName']=N[v['typeName']]
        v['struct']=E[v['struct']]
    else: reject(t)
    return t,v

def rewrite_dec(t,v,N,E):
    for m in decl_members(t,v):
        for field in ('name','induct'):
            if field in m: m[field]=N[m[field]]
        for field in ('all','levelParams','ctors'):
            if field in m: m[field]=[N[a] for a in m[field]]
        for field in ('type','value'):
            if field in m: m[field]=E[m[field]]
        for rule in m.get('rules',[]):
            rule['ctor']=N[rule['ctor']]
            rule['rhs']=E[rule['rhs']]

def run(src,bridge,index,out,report,mode='--real'):
    if mode not in ['--real','--joint']: reject('expected --real or --joint')
    joint=mode=='--joint'
    more={}

    data=json.load(open(index))
    if data['mit_sha256']!=MIT or digest(src)!=MIT or data['bridge_sha256']!=digest(bridge):
        reject('wrong input digests')
    pos=data['positions']
    N,L,E=pos
    occupied=set(data['occupied'])
    n0=data['counts']
    nxt=n0.copy()
    def allocate(j):
        idx=nxt[j]
        nxt[j]+=1
        return idx
    matches=Counter()
    added=Counter()
    names=[()]
    targets={}
    bridge_visible={}
    diffs=[]
    appended=[]
    with open(out,'xb') as f,open(src,'rb') as p,open(bridge,'rb') as b:
        if json.loads(next(b))['meta']!=data['meta']: reject('metadata')
        shutil.copyfileobj(p,f,1<<20)
        def append(obj):
            f.write(json.dumps(obj,separators=(',',':'),ensure_ascii=False).encode()+b'\n')
        for raw in b:
            d=json.loads(raw)
            if 'ie' in d: j=2
            elif 'in' in d: j=0
            elif 'il' in d: j=1
            else:
                t,v=next(iter(d.items()))
                ms=decl_members(t,v)
                old=ms[0]['name']
                rewrite_dec(t,v,N,E)
                ids={m['name'] for m in ms}
                if str(old) in data['shared']:
                    if not ids.issubset(occupied): reject(('name coverage',old))
                    # Compare the actual definitions and proofs as well as their types.
                    if data['shared'][str(old)]!=[t,v]:
                        diffs.append((names[old],data['shared'][str(old)],[t,v]))
                    matches[t]+=1
                else:
                    if ids.intersection(occupied) or t=='axiom': reject(('unexpected extension',t,old))
                    occupied.update(ids)
                    added[t]+=1
                    append(d)
                    if not joint or names[old][0] in (NS,'TarskiDC'):
                        appended.append(names[old])
                if joint and names[old] in [('TarskiDC','of_semantic'),('TarskiDC','SemanticStep'),
                                            ('TarskiDC','signed_search'),('TarskiDC','dc_model_iff')]:
                    targets[names[old][-1]]=v
                if names[old] in [PROJECT[REAL],PROJECT[BRIDGE]]:
                    targets[names[old][-1]]=v
                continue
            i=d.pop(TAGS[j])
            if j==0:
                tag,a=next(iter(d.items()))
                names.append(names[a['pre']]+(a['str'] if tag=='str' else a['i'],))
            new=pos[j][i]==-1
            if new:
                t,v=rewrite_primitive(j,d,N,L,E)
                pos[j][i]=allocate(j)
                if j==2: bridge_visible[pos[j][i]]=(t,v)
                d[TAGS[j]]=pos[j][i]
                append(d)
        if diffs: reject(('nonidentical shared declarations',len(diffs),diffs[:3]))
        if sum(matches.values())!=len(data['shared']): reject('incomplete sharing')
        real=targets['RealSchanuelConjecture']
        fc=targets['realSchanuelConjecture_of_schanuelConjecture']
        sc=data['complex']
        for decl in [real,fc,sc]:
            if decl['levelParams']: reject('unexpected universe parameters')
        shape,arr=bridge_visible[fc['type']]
        if shape!='forallE' or bridge_visible[arr['body']]!=('const',{'name':real['name'],'us':[]}):
            reject('unexpected bridge codomain')
        # FC's narrowed imports and OAI's Mathlib import may elaborate different
        # instance terms. Give the checker the actual expected and actual inferred
        # types in an additional declaration so it checks convertibility itself.
        def const(idx):
            k=allocate(2)
            append({'const':{'name':idx,'us':[]},'ie':k})
            return k
        a=const(fc['name'])
        z=const(sc['name'])
        ns=N[names.index((NS,))]
        converted=allocate(0)
        append({'in':converted,'str':{'pre':ns,'str':'complexSchanuelForFC'}})
        append({'thm':{'all':[converted],'levelParams':[],'name':converted,
                       'type':arr['type'],'value':z}})
        app=allocate(2)
        append({'app':{'arg':z,'fn':a},'ie':app})
        fresh=allocate(0)
        append({'in':fresh,'str':{'pre':ns,'str':'realSchanuel'}})
        # Use the body of RealSchanuelConjecture as target, for an explicit
        # statement in the independent checker's printout.
        final={'all':[fresh],'levelParams':[],'name':fresh,'type':real['value'],'value':app}
        append({'thm':final})
        if joint:
            parent=targets['of_semantic']
            kind,prem=bridge_visible[parent['type']]
            if parent['levelParams'] or kind!='forallE' or prem['type']!=arr['body']:
                reject('unexpected real Schanuel premise')
            kind,res=bridge_visible[prem['body']]
            sem=targets['SemanticStep']
            if kind!='forallE' or bridge_visible[res['type']]!=('const',{'name':sem['name'],'us':[]}):
                reject('unexpected semantic antecedent')
            if ('TarskiDC','decidable_of_semantic') in names: reject('name in use')
            # The body of the first forall does not refer to its argument,
            # so its expression can be reused directly for the final theorem.
            ofsem=const(parent['name'])
            realproof=const(fresh)
            v=allocate(2)
            append({'app':{'arg':realproof,'fn':ofsem},'ie':v})
            t=allocate(0)
            append({'in':t,'str':{'pre':N[names.index(('TarskiDC',))],'str':'decidable_of_semantic'}})
            root={'all':[t],'levelParams':[],'name':t,'type':prem['body'],'value':v}
            append({'thm':root})
            more=dict(conditional_root='TarskiDC.decidable_of_semantic',conditional_declaration=root,
                      conditional_application=[ofsem,realproof,v],semantic_type_index=res['type'],
                      conclusion_index=res['body'],auxiliary_declarations={
                          k:targets[k]['name'] for k in ['of_semantic','dc_model_iff','signed_search','SemanticStep']},
                      added_names_filter=[NS,'TarskiDC'])
    summary=dict(solution_sha256=MIT,bridge_sha256=data['bridge_sha256'],result_sha256=digest(out),
                 shared_declaration_records=matches,added_bridge_records=added,added_names=appended,
                 oai_records=data['oai_kinds'],fc_records=data['fc_kinds'],oai_counts=n0,joined_counts=nxt,
                 root=ROOT,complex=SC,bridge=BRIDGE,definition=REAL,complex_type_index=sc['type'],
                 bridge_domain_index=arr['type'],result_type_index=final['type'],
                 definition_body_index=real['value'],proof_application=[a,z,app],declaration=final,**more)
    with open(report,'x') as f: json.dump(summary,f,indent=2,ensure_ascii=False)
    print({k:v for k,v in summary.items() if k!='added_names'})
if __name__=='__main__': run(*sys.argv[1:])
