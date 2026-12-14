"""Assemble only the suffix of the MIT solution for the unconditional Tarski decision theorem.

Pass the nearby formal/ directory as the first argument for scan and join helpers.
All new proof terms, including the final direct applications, require kernel replay.
"""
import hashlib,json,sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
from scan import NS, SC, REAL, BRIDGE, ROOT, MIT, TAGS, PROJECT, digest, reject, decl_members
from join import rewrite_primitive, rewrite_dec

ROOTS = ['embedded', 'existential_iff', 'existential_search', 'of_equations', 'of_two_pass', 'of_restricted_equations', 'box_decision', 'decidable_of_true_back', 'decidable_of_regular_range','macintyre_wilkie']
def run(src,bridge,index,out,report):
    full = hashlib.sha256()
    with open(src,'rb') as f:
        for block in iter(lambda:f.read(1<<20), b''):
            full.update(block)
    data=json.load(open(index))
    if data['mit_sha256']!=MIT or full.hexdigest()!=MIT or data['bridge_sha256']!=digest(bridge):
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
    with open(out,'xb') as f,open(bridge,'rb') as b:
        if json.loads(next(b))['meta']!=data['meta']: reject('metadata')
        def append(obj):
            line=json.dumps(obj,separators=(',',':'),ensure_ascii=False).encode()+b'\n'
            f.write(line)
            full.update(line)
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
                    if names[old][0] in (NS,'TarskiDC','TarskiContract','TarskiLift','TarskiAx','TarskiAxSupport'):
                        appended.append(names[old])
                if names[old] in [('TarskiDC',k) for k in ROOTS]:
                    if t!='thm': reject(('expected theorem',names[old]))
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
        # Later Lean proofs already refer to the earlier theorems. Reuse
        # the unique existing zero-universe constant node when present.
        constant_ids={v['name']:idx for idx,(kind,v) in bridge_visible.items()
                      if kind=='const' and v['us']==[]}
        def const(idx):
            if idx in constant_ids:
                return constant_ids[idx]
            k=allocate(2)
            constant_ids[idx]=k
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
        realproof=const(fresh)
        discharged={}
        for key in ROOTS:
            parent=targets[key]
            kind,prem=bridge_visible[parent['type']]
            if parent['levelParams'] or kind!='forallE' or prem['type']!=arr['body']:
                reject(('unexpected real Schanuel premise',key))
            namespace='TarskiDC'
            if key=='macintyre_wilkie':
                namespace=NS
                name='tarski_exponential_function_problem'
                # Cross-check the conclusion against the already checked
                # two-premise reduction, dropping precisely its two premises.
                other=targets['decidable_of_true_back']
                typ=other['type']
                for _ in range(2):
                    kind,arrow=bridge_visible[typ]
                    if kind!='forallE': reject('unexpected reduction arity')
                    typ=arrow['body']
                if typ!=prem['body']: reject('unexpected conclusion')
            elif key.startswith('decidable_of_'):
                name=key.replace('decidable_of_', 'decidable_given_')
            else:
                name=('decidable_'+key if key.startswith('of_') else key+'_unconditional')
            if (namespace,name) in names: reject('name in use')
            # The first hypothesis does not occur in the result type.
            # Kernel checking the new theorem verifies this direct application.
            conditional=const(parent['name'])
            v=allocate(2)
            append({'app':{'arg':realproof,'fn':conditional},'ie':v})
            t=allocate(0)
            append({'in':t,'str':{'pre':N[names.index((namespace,))],'str':name}})
            root={'all':[t],'levelParams':[],'name':t,'type':prem['body'],'value':v}
            append({'thm':root})
            discharged[namespace+'.'+name]=dict(declaration=root,applied='TarskiDC.'+key,
                parent=parent,application=[conditional,realproof,v])
        more=dict(target=NS+'.tarski_exponential_function_problem',discharged=discharged,added_names_filter=[NS,'TarskiDC','TarskiContract','TarskiLift','TarskiAx','TarskiAxSupport'])
    summary=dict(solution_sha256=MIT,bridge_sha256=data['bridge_sha256'],result_sha256=full.hexdigest(),suffix_sha256=digest(out),
                 shared_declaration_records=matches,added_bridge_records=added,added_names=appended,
                 oai_records=data['oai_kinds'],fc_records=data['fc_kinds'],oai_counts=n0,joined_counts=nxt,
                 root=ROOT,complex=SC,bridge=BRIDGE,definition=REAL,complex_type_index=sc['type'],
                 bridge_domain_index=arr['type'],result_type_index=final['type'],
                 definition_body_index=real['value'],proof_application=[a,z,app],declaration=final,**more)
    with open(report,'x') as f: json.dump(summary,f,indent=2,ensure_ascii=False)
    print({k:v for k,v in summary.items() if k!='added_names'})
if __name__=='__main__': run(*sys.argv[2:])
