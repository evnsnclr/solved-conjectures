"""Compare a two-theorem export byte for byte with the exact Tarski proof.

The new suffix can be checked together with that proof using Nanoda.
The summary records declaration counts, not a type-checking result.
"""
from collections import Counter
from hashlib import file_digest, sha256
from pathlib import Path
import json
import subprocess
import sys

base, extended, out = [Path(s) for s in sys.argv[1:]]
expected = "88cec761e1e4c96f4685390318a261a48131ff28ced4ed1667fbb87e351181dc"
end = "exists_total_program"


def require(ok, label):
    if not ok:
        raise ValueError(label)


def reader(path):
    return subprocess.Popen(["zstd", "-dcq", "--", path], stdout=subprocess.PIPE)


out.mkdir()
prefix, whole, tail = sha256(), sha256(), sha256()
size = extra = 0
kinds = Counter()
suffix = out / "program-extension.ndjson.zst"
with reader(base) as old, reader(extended) as new, old.stdout as p, new.stdout as q:
    last = b""
    while data := p.read(1024 * 1024):
        require(q.read(len(data)) == data, f"prefix mismatch in block starting at {size}")
        size += len(data)
        prefix.update(data)
        whole.update(data)
        last = (last + data)[-65536:]
    require(old.wait() == 0 and prefix.hexdigest() == expected, "wrong root stream")
    root = json.loads(last.splitlines()[-1])["thm"]["name"]
    reference = None
    theorem = None
    with suffix.open("xb") as f, subprocess.Popen(["zstd", "-T1", "-3", "-cq"],
             stdin=subprocess.PIPE, stdout=f) as sub, sub.stdin as s:
        for raw in q:
            whole.update(raw)
            tail.update(raw)
            extra += len(raw)
            s.write(raw)
            r = json.loads(raw)
            if "in" in r:
                if "str" in r and r["str"]["str"] == end:
                    theorem = r["in"]
                continue
            if "ie" in r:
                if r.get("const") == dict(name=root, us=[]):
                    reference = r["ie"]
                continue
            if "il" in r:
                continue
            [(kind, body)] = r.items()
            if kind == "inductive":
                group = [(k, item) for k in ("types", "ctors", "recs") for item in body[k]]
            else:
                require(kind in ("def", "opaque", "thm"), "unexpected declaration " + kind)
                group = [(kind, body)]
            for k, item in group:
                require(not item.get("isUnsafe") and item.get("safety", "safe") == "safe",
                        "unsafe or partial declaration")
                kinds[k] += 1
        s.close()
        require(sub.wait() == 0 and new.wait() == 0, "compression or decompression")
require(reference is not None and theorem is not None and r["thm"]["name"] == theorem,
        "no occurrence of root constant or missing final theorem")
with suffix.open("rb") as f:
    info = dict(native_sha256=prefix.hexdigest(), native_bytes=size, extra_bytes=extra,
                extension_sha256=tail.hexdigest(), result_sha256=whole.hexdigest(),
                archive_sha256=file_digest(f, "sha256").hexdigest(),
                native_id=root, reference_index=reference, program=r["thm"],
                extension_kinds=kinds, extra_constants=sum(kinds.values()))
with (out / "report.json").open("x") as f:
    json.dump(info, f, indent=2)
    f.write("\n")
print(json.dumps(info, indent=2))
