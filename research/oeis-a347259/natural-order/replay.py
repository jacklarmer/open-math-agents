"""Rebuild the finite counting and frequency lemmas against the registered A347259 statement."""

import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile


SOURCES = (
    'OMAStatements/S_oeis_a347259.lean',
    'VaryingFactor.lean',
    'IndependentVaryingFactor.lean',
)
UPSTREAM_BLOB = 'ace1679d1231bfb0c00264172d977ba9141badc3'
AXIOMS = '[propext, Classical.choice, Quot.sound]'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean', help='Lean 4.33.1 executable')
    parser.add_argument('--mathlib-path', default=os.environ.get('LEAN_PATH'),
                        help='Search path for the pinned Mathlib and its packages')
    args = parser.parse_args()
    if not args.mathlib_path:
        parser.error('provide --mathlib-path or set LEAN_PATH')
    here = Path(__file__).resolve().parent
    version = subprocess.check_output([args.lean, '--version'], encoding='utf-8').strip()
    if 'version 4.33.1,' not in version:
        raise ValueError(f'Expected Lean 4.33.1, found {version}')
    report = {'lean': version, 'registeredGitBlob': UPSTREAM_BLOB, 'modules': {}}
    paths = [str(Path(p).resolve()) for p in args.mathlib_path.split(os.pathsep) if p]
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), *paths]),
                   LEAN_NUM_THREADS='1', MIMALLOC_EAGER_COMMIT='0')
        for name in SOURCES:
            raw = (here / name).read_bytes()
            if name == SOURCES[0]:
                blob = b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw
                if sha1(blob).hexdigest() != UPSTREAM_BLOB:
                    raise ValueError('Registered statement differs from the pinned upstream source')
            src = build / name
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_bytes(raw)
            obj = Path(name).with_suffix('.olean')
            proc = subprocess.run([args.lean, '-j1', '-o', obj.as_posix(), name], cwd=build,
                                  env=env, capture_output=True, check=False)
            log = (proc.stdout + proc.stderr).decode('utf-8').replace('\r\n', '\n')
            if proc.returncode:
                raise RuntimeError(log)
            if name == SOURCES[-1]:
                expected = [f"'A347259FactorAudit.{t}' depends on axioms: {AXIOMS}"
                            for t in ('frequencies', 'count')]
                if log.strip().splitlines() != expected:
                    raise ValueError(f'Unexpected exact-statement axiom report: {log}')
                report['audit'] = expected
            report['modules'][name] = {'sourceSha256': sha256(raw).hexdigest(),
                                       'objectSha256': sha256((build / obj).read_bytes()).hexdigest()}
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
