"""Guanghao Li's Riemann–Roch imports, pinned before and after the 4.34 port."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent


def sources():
    root = Path(os.environ['RR_LEAN']).resolve()
    manifest = json.loads((here/'rr.json').read_text())
    if manifest['pin'] != 'dbca5beed1da77e2ecd1eec207d0451fa57e8aa6':
        raise ValueError('unexpected Li revision')
    code = {}
    with tempfile.TemporaryDirectory(dir=here.parents[2]/'build') as folder:
        for name,h in manifest['sha256'].items():
            f = Path(name.replace('.', '/')+'.lean')
            data = (root/f).read_bytes()
            if hashlib.sha256(data).hexdigest() != h:
                raise ValueError('Li source mismatch in '+name)
            (folder/f).parent.mkdir(exist_ok=True, parents=True)
            (folder/f).write_bytes(data)
        subprocess.run(['git','apply','--unidiff-zero','--whitespace=error',str(here/'rr.patch')],
                       cwd=folder,check=True)
        for name,h in manifest['compiled_source'].items():
            f = Path(name.replace('.', '/')+'.lean')
            data = (folder/f).read_bytes()
            if hashlib.sha256(data).hexdigest() != h:
                raise ValueError('port mismatch in '+name)
            code[name] = data.decode()
    for f in here.glob('*.lean'):
        code[f.stem] = f.read_text()
    return code
