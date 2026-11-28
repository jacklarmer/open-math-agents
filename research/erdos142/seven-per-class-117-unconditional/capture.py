"""Run the endpoint-free enumeration once, retaining its transcript and execution metadata."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import platform
import subprocess
import sys
from time import monotonic

import numba
import numpy


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    log = root / "full.log"
    metadata = root / "run.json"
    command = ["-B","-u","verify.py","--shard-triples","700000000"]
    info = {
        "command": ["python",*command],
        "single_core": True,
        "max_dense_triples": 51_326_139_063,
        "max_shard_triples": 700_000_000,
        "python": platform.python_version(),
        "numpy": numpy.__version__,
        "numba": numba.__version__,
        "source_sha256": sha256((root / "verify.py").read_bytes()).hexdigest(),
        "start_utc": datetime.now(timezone.utc).isoformat(),
    }
    with log.open("xb") as output:
        metadata.write_text(json.dumps(info, indent=2) + "\n", encoding="utf-8")
        start = monotonic()
        proc = subprocess.run([sys.executable,*command], cwd=root, stdout=output, stderr=subprocess.STDOUT)
    info.update(end_utc=datetime.now(timezone.utc).isoformat(), wall_seconds=round(monotonic()-start,3),
                exit_code=proc.returncode, log_sha256=sha256(log.read_bytes()).hexdigest())
    metadata.write_text(json.dumps(info, indent=2) + "\n", encoding="utf-8")
    sys.exit(proc.returncode)
