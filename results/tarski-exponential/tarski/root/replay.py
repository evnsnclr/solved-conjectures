"""Stream the MIT solution and complete Tarski suffix to Nanoda, retaining a replay receipt.

Usage: python3 -IB replay.py MIT.solution.ndjson.zst /path/to/nanoda_bin new-output-dir
Requires Python 3.11+ and the zstd command. No Lean installation required.
"""
from pathlib import Path
from argparse import ArgumentParser
import datetime,hashlib,json,os,re,shutil,subprocess,uuid

HERE=Path(__file__).resolve().parent
ARCHIVE='2eccf6d224366d322ffcb03bbfa776bd79e32ce6251ffd00d975449414fb704a'
SOLUTION='b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556'
CONFIG='90884e2a7b52f31b1b62c8c8d593d1b45623f56237749b1410e9f9b0e8531181'
def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def save(path,data):
    with path.open('x') as f:
        json.dump(data,f,indent=2)
        f.write('\n')
def check(got,expected):
    if got!=expected:
        raise RuntimeError(f'digest mismatch: {got} != {expected}')
def main():
    p=ArgumentParser()
    p.add_argument('solution',type=Path)
    p.add_argument('checker',type=Path)
    p.add_argument('out',type=Path)
    opt=p.parse_args()
    sol,checker,out=map(Path.resolve,[opt.solution,opt.checker,opt.out])
    cfg=HERE/'nanoda.json'
    ext=HERE/'root-extension.ndjson.zst'
    report=HERE/'evidence'/'merge.json'
    check(digest(report),'5c28c74d209aec01fbdc63b45033819537cb7db697e070c8c9fe4defb6754551')
    check(digest(ext),'778c38fae7259e879381e30c17a33b8a6c1f03d27b6dbf73d1d73bc59d63be2f')
    expected=json.loads(report.read_text())
    check(digest(sol),ARCHIVE)
    check(digest(cfg),CONFIG)
    check(expected['solution_sha256'],SOLUTION)
    cmd=[str(checker),str(cfg)]
    streams=[['zstd','-dcq',str(x)] for x in [sol,ext]]
    out.mkdir()
    key=uuid.uuid4().hex
    save(out/'intent.json',dict(id=key,cwd=str(out),purpose='Check the unconditional Tarski decision theorem',
        checker=cmd,checker_sha256=digest(checker),config_sha256=CONFIG,streams=streams,
        archive=ARCHIVE,compressed_extension=digest(ext),expected=expected['result_sha256'],
        stdout='printed.txt',stderr='errors.txt',disk_free=shutil.disk_usage(out).free))
    total=hashlib.sha256()
    with (out/'printed.txt').open('xb') as target,(out/'errors.txt').open('xb') as errors:
        start=stamp()
        with subprocess.Popen(cmd,stdin=subprocess.PIPE,stdout=target,stderr=errors,cwd=out) as proc:
            run=dict(id=key,pid=os.getpid(),child=proc.pid,start=start)
            save(out/'start.json',run)
            try:
                with proc.stdin as sink:
                    for unpack,want in zip(streams,[SOLUTION,expected['suffix_sha256']]):
                        part=hashlib.sha256()
                        with subprocess.Popen(unpack,stdout=subprocess.PIPE,cwd=out) as child:
                            for block in iter(lambda:child.stdout.read(1024**2),b''):
                                total.update(block)
                                part.update(block)
                                sink.write(block)
                            if child.wait()!=0:
                                raise RuntimeError('zstd stream failed')
                        check(part.hexdigest(),want)
                check(total.hexdigest(),expected['result_sha256'])
            finally:
                code=proc.wait()
                run.update(end=stamp(),checker_exit=code,proof_sha256=total.hexdigest(),
                    printed_sha256=digest(out/'printed.txt'),errors_sha256=digest(out/'errors.txt'))
                save(out/'end.json',run)
    if code!=0:
        raise RuntimeError(f'Nanoda exit {code}')
    text=(out/'printed.txt').read_text()
    if not re.search(r'Checked [0-9]+ declarations with no errors\s*\Z',text):
        raise RuntimeError('missing Nanoda success')
    for name in expected['discharged']:
        if 'theorem '+name not in text:
            raise RuntimeError('missing printed result '+name)
    reference=HERE/'evidence'/'printed.txt'
    if reference.exists():
        check(digest(out/'printed.txt'),digest(reference))
    print(text)
if __name__=='__main__':
    main()
