"""Build all extra Lean 4.34.1 modules from the pinned 4.33.1 prepared sources.

Run after formal/compile.py, with Mathlib and its dependencies on LEAN_PATH.
The import changes and local proof spelling changes are listed in sources.json.
"""
import argparse,datetime,hashlib,json,os,re,shutil,subprocess,uuid
from pathlib import Path

HERE=Path(__file__).resolve().parent
SPEC=json.loads((HERE/'roots.json').read_text())

def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def save(path,obj):
    with path.open('x') as f:
        json.dump(obj,f,indent=2)
        f.write('\n')
def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def main():
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path,help='Prepared Lean sources (replay33.py --prepare-only)')
    p.add_argument('root',type=Path,help='New output of formal/compile.py with Root.olean')
    p.add_argument('exporter',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--prepare-only',action='store_true')
    args=p.parse_args()
    src,root,exporter,out=map(Path.resolve,[args.source,args.root,args.exporter,args.out])
    version=subprocess.check_output(['lean','--version'],text=True)
    if '5045d0056413266e57c625dcd7c365b10e377c52' not in version:
        raise RuntimeError(version)
    if not (root/'Root.olean').is_file():
        raise FileNotFoundError(root/'Root.olean')
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),str(root),os.environ['LEAN_PATH']]))
    out.mkdir()
    sources=json.loads((HERE/'sources.json').read_text())
    plan=[]
    for m,s in sources.items():
        source=src/(m+'.lean')
        if sha(source)!=s['sha256']:
            raise RuntimeError('Source changed: '+m)
        text=source.read_text()
        for old,new in s.get('changes',[]):
            if text.count(old)!=1:
                raise RuntimeError('Unexpected proof text in '+m)
            text=text.replace(old,new)
        if 'imports' in s:
            header=''.join('import '+name+'\n' for name in s['imports'])
            text,n=re.subn(r'(?m)^(?:import [A-Za-z0-9_.]+\n)+',lambda _:header,text)
            if n!=1:
                raise RuntimeError('Unexpected import layout: '+m)
        target=out/source.name
        target.write_text(text)
        if sha(target)!=s['port_sha256']:
            raise RuntimeError('Port changed: '+m)
        plan.append((m,['lean','-j2','-DautoImplicit=false','-R',str(out),
                     '-o',str(target.with_suffix('.olean')),str(target)],m+'.log'))
    plan.append(('origins',['lean','-j2','--run',str(HERE/'Origins.lean'),'AxValued'],'origins.ndjson'))
    plan.append(('export',[str(exporter),*SPEC['modules'],'--',*SPEC['roots']],'local.ndjson'))
    key=uuid.uuid4().hex
    save(out/'intent.json',dict(id=key,cwd=str(out),inputs=sources,commands=plan,version=version,
         lean_path=env['LEAN_PATH'],exporter_sha256=sha(exporter),
         purpose='Lean 4.34.1 rebuild of the complete Macintyre-Wilkie implication and prior reductions'))
    if args.prepare_only:
        return
    save(out/'start.json',dict(id=key,pid=os.getpid(),start=stamp()))
    code=1
    try:
        for name,cmd,target in plan:
            free=shutil.disk_usage(out).free
            print(stamp(),name,free,os.getloadavg(),flush=True)
            with (out/target).open('xb') as f:
                subprocess.run(cmd,check=True,cwd=out,env=env,stdout=f)
        code=0
    finally:
        results={t:sha(out/t) for _,_,t in plan if (out/t).is_file()}
        save(out/'end.json',dict(id=key,status=code,end=stamp(),outputs=results))

if __name__=='__main__':
    main()
