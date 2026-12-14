from pathlib import Path
import sys,subprocess,os,datetime,hashlib,json,shutil
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
d=Path(sys.argv[1]).resolve()
cmd=sys.argv[3:]
d.mkdir()
def save(n,**v):(d/n).write_text(json.dumps(dict(id=d.name,utc=now(),**v),indent=2))
save('plan.json',purpose=sys.argv[2],cwd=str(Path.cwd()),command=cmd,inputs={f:sha(f) for f in [__file__,*cmd] if Path(f).is_file()},output=str(d),disk=shutil.disk_usage('.').free,load=os.getloadavg())
save('start.json',plan=sha(d/'plan.json'),pid=os.getpid())
with (d/'log').open('xb') as l:
 r=subprocess.run(cmd,stdout=l,stderr=subprocess.STDOUT,env=dict(os.environ,RUN=str(d)))
save('end.json',start=sha(d/'start.json'),exit=r.returncode,log=sha(d/'log'))
print((d/'log').read_text()[-1200:]);sys.exit(r.returncode)
