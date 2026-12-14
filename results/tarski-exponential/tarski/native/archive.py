"""Stream exporter output to zstd and back, checking both processes."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys


def pipe(first, second, target=None):
    digest = sha256()
    size = 0
    with subprocess.Popen(first, stdout=subprocess.PIPE) as producer:
        with producer.stdout as src, subprocess.Popen(second, stdin=subprocess.PIPE,
                                                      stdout=target) as consumer:
            with consumer.stdin as dst:
                for data in iter(lambda: src.read(1024*1024), b""):
                    dst.write(data)
                    digest.update(data)
                    size += len(data)
            if consumer.wait() != 0:
                raise RuntimeError("consumer failed")
        if producer.wait() != 0:
            raise RuntimeError("producer failed")
    if not size:
        raise RuntimeError("empty proof")
    print("uncompressed bytes", size, "sha256", digest.hexdigest(), file=sys.stderr)


if __name__ == "__main__":
    mode, archive, *cmd = sys.argv[1:]
    if mode == "export":
        with Path(archive).open("xb") as target:
            pipe(cmd, ["zstd", "-T1", "-3", "-cq"], target)
    elif mode == "verify":
        pipe(["zstd", "-dcq", "--", archive], cmd)
    else:
        raise ValueError("expected export or verify")
