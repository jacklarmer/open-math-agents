"""Record only the ranges left unacknowledged when the first worker stopped."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic


if __name__=="__main__":
    root=Path(__file__).resolve().parent
    source=root/"verify.py"
    original=root/"full.log"
    lines=original.read_text(encoding="utf-8").splitlines()
    if (sha256(source.read_bytes()).hexdigest()!="131bfdd03b39904b8cfe6bd05b2b4b6dce9c5c6cfb3a21864cf7529a216ffbd8" or
        not lines[-2].startswith("PASS case=68 A=[473,516)/619 ") or
        lines[-1]!="BEGIN case=68 t=6 s=2 losses=11010 A=[516,559)/619"):
        raise RuntimeError("source or recovery checkpoint changed")
    cmd=["-B","-u","verify.py","--shard-triples","700000000","68:516:619","69"]
    log=root/"resume.log"
    metadata=root/"resume.json"
    info={"command":["python",*cmd],"single_core":True,"start_utc":datetime.now(timezone.utc).isoformat(),
          "source_sha256":sha256(source.read_bytes()).hexdigest(),
          "partial_log_sha256":sha256(original.read_bytes()).hexdigest()}
    with log.open("xb") as out:
        metadata.write_text(json.dumps(info,indent=2)+"\n",encoding="utf-8")
        start=monotonic()
        proc=subprocess.run([sys.executable,*cmd],cwd=root,stdout=out,stderr=subprocess.STDOUT)
    info.update(end_utc=datetime.now(timezone.utc).isoformat(),wall_seconds=round(monotonic()-start,3),
                exit_code=proc.returncode,log_sha256=sha256(log.read_bytes()).hexdigest())
    metadata.write_text(json.dumps(info,indent=2)+"\n",encoding="utf-8")
    sys.exit(proc.returncode)
