"""Rebuild the registered statement, standalone prefix proof, and axiom audit.

Run 'lake env python /path/to/replay.py' from the pinned, built Mathlib
checkout. Use --receipt or --log to retain a machine or text receipt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean', default='lean')
parser.add_argument('--receipt', type=Path)
parser.add_argument('--log', type=Path)
args = parser.parse_args()
full = (here / 'VerifiedH2.lean').is_file()
source = 'VerifiedH2.lean' if full else 'Prefix262143.lean'
statement = 'OMAStatements/S_oeis_a347259.lean'
endpoint = 'A347259.CappedTail.checked_through_8388607' if full else 'A347259.Input17.checked_through_262143'
endpoints = [endpoint, 'A347259.CappedTail.checked_tail'] if full else [endpoint]
revision = '0df444a360eaa60ab8c11dca51a86af692955474'
version = subprocess.check_output([args.lean, '--version'], encoding='utf8').strip()
if not re.search(r'\bversion 4\.33\.1\b', version):
    raise RuntimeError('Expected Lean 4.33.1')

original = (here / statement).read_bytes()
git_blob = b'blob ' + str(len(original)).encode() + b'\0' + original
if hashlib.sha1(git_blob).hexdigest() != 'ace1679d1231bfb0c00264172d977ba9141badc3':
    raise RuntimeError('Registered statement differs from the pinned source')
imports = [p for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
records = []
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(root), *map(os.path.abspath, imports)]),
               LEAN_NUM_THREADS='1')
    for name in [statement, source, 'Audit.lean']:
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if name == 'Audit.lean':
            audit = 'import '+Path(source).stem+'\n'+''.join(f'#print axioms {ep}\n' for ep in endpoints)
            path.write_text(audit, encoding='utf8')
        else:
            shutil.copyfile(here / name, path)
        start = time.monotonic()
        command = [args.lean, '-j1', '-o', Path(name).with_suffix('.olean').as_posix(), name]
        result = subprocess.run(command, cwd=root, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding='utf8')
        records.append({'file':name, 'sourceSha256':hashlib.sha256(path.read_bytes()).hexdigest(),
                        'exit':result.returncode,'seconds':round(time.monotonic()-start,3),
                        'output':result.stdout})
        print(name, records[-1]['seconds'], result.stdout, flush=True)
        if args.log:
            args.log.write_text('\n'.join(r['file']+'\n'+r['output'] for r in records),encoding='utf8')
        result.check_returncode()
        if 'sorryAx' in result.stdout or re.search(r'\berror(?:\([\w.]+\))?:', result.stdout):
            raise RuntimeError('A proof stage reported an error')
for ep in endpoints:
    expected = f"'{ep}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected not in ' '.join(records[-1]['output'].split()):
        raise RuntimeError('Unexpected axioms for '+ep)
receipt = {'lean':version, 'mathlibRevision':revision, 'theorem':endpoint, 'upper':8388607 if full else 262143,
           'registeredBlob':'ace1679d1231bfb0c00264172d977ba9141badc3',
           'checks':records, 'axioms':['propext','Classical.choice','Quot.sound']}
if args.receipt:
    args.receipt.write_text(json.dumps(receipt, indent=2)+'\n', encoding='utf8')
