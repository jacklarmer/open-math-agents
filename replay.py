"""Rebuild the original registered modulus-330 H1 proof on its pinned Lean dependencies."""
import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
FC = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
BASE = 'FormalConjectures/Arxiv/2607.08366/MinModulus.lean'
REDUCTION = 'Arxiv.2607.08366.min_modulus.R2'
PREFIX = 'OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2'
TARGET = PREFIX + '.H1'
ORIGINAL = 'Mod330.UpstreamClosure.original'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
REGISTRY = [
    ('', '55eca4930d9f2bb342288f427483c0ba2f3c1237'),
    ('.H2.R1', '11ef731c475c2a101281aa6e837041d82fb2b285'),
    ('.H2.R1.H2.R1', 'fdff8ccbff342615fd641c967c216672a100dd97'),
    ('.H2.R1.H2.R1.H2.R2', 'b0aacc90f68590e3b5a4bc7df443d77f720423f7'),
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(args, cwd, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = p.stdout.decode('utf-8', errors='replace')
    if p.returncode:
        raise RuntimeError(f'{Path(args[0]).name} returned {p.returncode}\n{text[-15000:]}')
    return text


def blob(data):
    return sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def archive_sources(single):
    ledger = {}
    for line in (ROOT/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        checksum, name = line.split('  ', 1)
        path = PurePosixPath(name)
        require(not path.is_absolute() and '..' not in path.parts and name not in ledger, 'invalid checksum path')
        require(sha256((ROOT/path).read_bytes()).hexdigest() == checksum, 'checksum mismatch: ' + name)
        ledger[name] = checksum
    pins = json.loads((ROOT/'receipts/prerequisites.json').read_bytes())
    expected = [('reductions/' + REDUCTION + suffix + '.lean', oid) for suffix,oid in REGISTRY]
    require([(r['path'],r['gitBlob']) for r in pins] == expected, 'the four original registry prerequisites differ')
    prereqs = []
    allowed_registry = set()
    for name, oid in expected:
        data = (ROOT/name).read_bytes()
        require(name in ledger and blob(data) == oid, 'registered blob mismatch: ' + name)
        module = 'OMAReductions.R_' + Path(name).stem.replace('.', '_')
        allowed_registry.add(module)
        prereqs.append((ROOT/name, Path(*module.split('.')).with_suffix('.lean')))
    if single:
        source = ROOT/'Closed.lean'
        require('Closed.lean' in ledger, 'this source archive does not contain a consolidated proof')
        public = 'OMA.solution' if re.search(r'\btheorem\s+OMA\.solution\b', source.read_text('utf-8')) else ORIGINAL
        modules = [(source, Path('Closed.lean'))]
        endpoint = ('Closed', public)
    else:
        rows = json.loads((ROOT/'receipts/modules.json').read_bytes())
        rows = rows['modules'] if isinstance(rows,dict) else rows
        modules = []
        for row in rows:
            name = row['name'].removesuffix('.lean')
            require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name), 'invalid local module: ' + name)
            rel = 'modular/' + name + '.lean'
            require(ledger.get(rel) == row['sha256'], 'modular source pin differs: ' + rel)
            modules.append((ROOT/rel, Path(name + '.lean')))
        require(len(set(p for _,p in modules)) == len(modules), 'duplicate local module')
        require(any(p == Path('CombinedUpstream.lean') for _,p in modules), 'missing original endpoint module')
        endpoint = ('CombinedUpstream', ORIGINAL)
    # Resolve every non-library import from the sources built by this run. In
    # particular, the separately proposed two-child project reduction is excluded.
    seen = set(allowed_registry)
    for source, local in modules:
        for name in re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)',
                               source.read_text(encoding='utf-8-sig'), re.M):
            if name.split('.')[0] not in {'Init','Lean','Std','Mathlib','Batteries','Aesop','Qq','FormalConjectures','FormalConjecturesForMathlib'}:
                require(name in seen, f'{source.name}: import {name} is absent or out of order')
        seen.add(local.stem)
    return prereqs, modules, endpoint


def replay(project, lean, jobs, single):
    prereqs, modules, (target_module, theorem) = archive_sources(single)
    version = run([lean, '--version'], ROOT)
    require('version 4.33.1,' in version and LEAN in version, 'Lean build differs')
    require(run(['git','rev-parse','HEAD'],project).strip() == FC, 'Formal Conjectures revision differs')
    packages = project/'.lake/packages'
    head = packages/'mathlib/.git/HEAD'
    require((head.is_file() and head.read_text().strip() == MATHLIB) or
            run(['git','rev-parse','HEAD'],packages/'mathlib').strip() == MATHLIB, 'Mathlib revision differs')
    lib = '.lake/build/lib/lean'
    require(blob((project/BASE).read_bytes()) == '310e9266aa4629d99504933e7acabeeff3b8db22' and
            (project/lib/Path(BASE).with_suffix('.olean')).is_file(), 'build the pinned original base theory first')
    with TemporaryDirectory(prefix='mod330-original-h1-') as tmp:
        folder = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[folder,project/lib,*sorted(packages.glob('*/'+lib))])),
                   LEAN_NUM_THREADS=str(jobs), MIMALLOC_EAGER_COMMIT='0', MIMALLOC_ARENA_EAGER_COMMIT='0')
        def compile_file(rel, strict=False):
            print('Checking ' + rel.as_posix(), file=sys.stderr, flush=True)
            opts = ['-DautoImplicit=false','-DrelaxedAutoImplicit=false'] if strict else []
            return run([lean, '-j'+str(jobs), '-M','8192', *opts, '-o',str(rel.with_suffix('.olean')),str(rel)], folder, env)
        for source,rel in prereqs:
            (folder/rel).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source,folder/rel)
            compile_file(rel)
        for source,rel in modules:
            shutil.copyfile(source,folder/rel)
            log = compile_file(rel,strict=single)
            require('declaration uses `sorry`' not in log, 'unexpected unfinished declaration: '+rel.name)
        audit = f'import {target_module}\nexample : {TARGET} := {theorem}\n#print axioms {theorem}\n'
        (folder/'EndpointAudit.lean').write_text(audit,encoding='utf-8')
        output = compile_file(Path('EndpointAudit.lean'),strict=True)
        matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
        require(len(matches)==1 and matches[0][0]==theorem and
                set(a.strip() for a in matches[0][1].split(','))==AXIOMS, 'unexpected axiom report: '+output)
        print(f'{theorem} : {TARGET}\n{output.strip()}')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--formal-conjectures', type=Path, required=True, help='pinned, built Formal Conjectures checkout')
    cli.add_argument('--lean', default='lean', help='Lean 4.33.1 executable')
    cli.add_argument('--jobs', type=int, choices=range(1,9), default=4)
    cli.add_argument('--single', action='store_true', help='check the consolidated Closed.lean source instead of the modular chain')
    args = cli.parse_args()
    lean = shutil.which(args.lean)
    require(lean is not None, 'Lean executable missing')
    replay(args.formal_conjectures.resolve(),lean,args.jobs,args.single)
