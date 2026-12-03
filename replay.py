"""Replay the three-outsider Lean proof in an empty directory on its pinned dependencies."""
import argparse
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
FC = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
PARENT = 'b0082e2c26e8592639a077d3a550f91b19683837'
PROOF = '282aa29725931f699d6e28ab590317a5ad30327f1eea06114bb2c2b6185b0585'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(args, cwd, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = p.stdout.decode('utf8', errors='replace')
    if p.returncode:
        raise RuntimeError(output[-12000:])
    return output


def blob(data):
    return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def replay(project, lean, jobs):
    for line in (ROOT/'SHA256SUMS').read_text('utf8').splitlines():
        digest, name = line.split('  ', 1)
        require(sha256((ROOT/name).read_bytes()).hexdigest() == digest, 'digest mismatch: '+name)
    version=run([lean,'--version'],ROOT)
    require('version 4.33.1,' in version and LEAN in version,'Lean version mismatch')
    require(run(['git','rev-parse','HEAD'],project).strip()==FC,'Formal Conjectures revision mismatch')
    packages=project/'.lake/packages'
    mh=packages/'mathlib/.git/HEAD'
    require((mh.is_file() and mh.read_text().strip()==MATHLIB) or
            run(['git','rev-parse','HEAD'],packages/'mathlib').strip()==MATHLIB,'Mathlib revision mismatch')
    libs='.lake/build/lib/lean'
    base=Path('FormalConjectures/Arxiv/2607.08366/MinModulus.lean')
    require(blob((project/base).read_bytes())=='310e9266aa4629d99504933e7acabeeff3b8db22' and
            (project/libs/base.with_suffix('.olean')).is_file(), 'build the pinned base theory first')
    pins=json.loads((ROOT/'receipts/prerequisites.json').read_bytes())
    proof=ROOT/'Closed.lean'
    require(sha256(proof.read_bytes()).hexdigest()==PROOF,'proof pin differs')
    require(pins[-1]['gitBlob']==PARENT,'pending parent pin differs')
    with TemporaryDirectory(prefix='mod330-h1-') as temp:
        folder=Path(temp)
        env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[folder,project/libs,*sorted(packages.glob('*/'+libs))])),
                 LEAN_NUM_THREADS=str(jobs), MIMALLOC_EAGER_COMMIT='0', MIMALLOC_ARENA_EAGER_COMMIT='0')
        def compile_file(rel):
            print('Checking '+str(rel),file=sys.stderr,flush=True)
            return run([lean,'-j'+str(jobs),'-M','8192','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                        '-o',str(rel.with_suffix('.olean')),str(rel)],folder,env)
        for row in pins:
            source=ROOT/row['path']
            require(blob(source.read_bytes())==row['gitBlob'],'Git blob mismatch: '+row['path'])
            rel=Path('OMAReductions')/('R_'+source.stem.replace('.','_')+'.lean')
            (folder/rel).parent.mkdir(exist_ok=True)
            shutil.copyfile(source,folder/rel)
            compile_file(rel)
        shutil.copyfile(proof,folder/proof.name)
        log=compile_file(Path(proof.name))
        require('declaration uses `sorry`' not in log,'proof reported sorry')
        target=json.loads((ROOT/'receipts/modular-receipt.json').read_bytes())['target']
        (folder/'Audit.lean').write_text('import Closed\nexample : '+target+' := OMA.solution\n#print axioms OMA.solution\n',encoding='utf8')
        audit=compile_file(Path('Audit.lean'))
        match=re.search(r"'OMA.solution' depends on axioms:\s*\[([^\]]*)\]",audit)
        require(match and {x.strip() for x in match[1].split(',')}=={'Classical.choice','Quot.sound','propext'},'unexpected endpoint axioms')
        print(match[0])


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--formal-conjectures',type=Path,required=True)
    cli.add_argument('--lean',default='lean')
    cli.add_argument('--jobs',type=int,choices=range(1,5),default=4)
    args=cli.parse_args()
    lean=shutil.which(args.lean)
    require(lean is not None,'Lean executable missing')
    replay(args.formal_conjectures.resolve(),lean,args.jobs)
