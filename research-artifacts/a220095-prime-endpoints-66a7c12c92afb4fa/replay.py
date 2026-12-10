"""Build the source, audit each Lean theorem, and run a bounded independent integer check."""
import argparse
from hashlib import sha256
import json
from math import isqrt
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
SOURCE = HERE/'PrimeEndpoints.lean'
ALLOWED = {'propext','Classical.choice','Quot.sound'}
EXPECTED = [1,2,11,29,125,126,127]


def arithmetic(limit=200000):
    sieve = bytearray([1])*(limit+1)
    sieve[0:2] = b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p:limit+1:p] = bytes((limit-p*p)//p+1)
    previous = None
    failures = []
    records = []
    largest = 0
    gaps_checked = 0
    for k in range(1,limit+1):
        good = previous is not None and (k-previous)**2 < k
        if not good:
            failures.append(k)
        if k <= 127:
            direct = any(all(p%d for d in range(2,isqrt(p)+1))
                         for p in range(max(2,k-isqrt(k-1)),k))
            assert good == direct
        if sieve[k]:
            if previous is not None and previous >= 127:
                d = k-previous
                assert good == (d*(d-1) < previous)
                gaps_checked += 1
                if largest < d:
                    records.append({'p':previous,'q':k,'gap':d})
                    largest = d
            previous = k
    assert failures == EXPECTED
    assert records[0] == {'p':127,'q':131,'gap':4}
    return {'integerUpperInclusive':limit,'directCheckUpperInclusive':127,
            'failures':failures,'primeEndpointsChecked':gaps_checked,'strictTailRecords':records}


def run(args,build,env):
    p = subprocess.run(args,cwd=build,env=env,capture_output=True,encoding='utf8',errors='replace')
    log = p.stdout+p.stderr
    if p.returncode or 'warning:' in log or 'error:' in log:
        raise RuntimeError(log)
    return log


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipt',type=Path)
    opts = parser.parse_args()
    lean = shutil.which('lean')
    if lean is None:
        raise SystemExit('Run in the pinned Mathlib environment using lake env.')
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    if 'version 4.33.1,' not in version:
        raise SystemExit('Use Lean 4.33.1.')
    deps = [Path(p).resolve() for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
    names = ['PrimeEndpoints.'+n for n in re.findall(r'^theorem (\w+)\b',SOURCE.read_text(encoding='utf8'),re.M)]
    assert len(names)==13 and {'PrimeEndpoints.catalog_iff_records','PrimeEndpoints.bounded_of_andrica'} <= set(names)
    result = {'lean':version,'mathlib':'0df444a360eaa60ab8c11dca51a86af692955474',
              'leanSourceSHA256':sha256(SOURCE.read_bytes()).hexdigest(),'integerReplay':arithmetic()}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,*deps])))
        shutil.copyfile(SOURCE,work/SOURCE.name)
        run([lean,'-j1','-o','PrimeEndpoints.olean',SOURCE.name],work,env)
        audit = ['import PrimeEndpoints','','/-! Audit the prime endpoint results. -/','',
                 *['#print axioms '+name for name in names]]
        (work/'Audit.lean').write_text('\n'.join(audit)+'\n',encoding='utf8')
        log = run([lean,'-j1','Audit.lean'],work,env)
        axioms = {n:[a.strip() for a in deps.split(',') if a.strip()] for n,deps in
                  re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)}
        for n in re.findall(r"'([^']+)' does not depend on any axioms",log):
            axioms[n] = []
        assert set(axioms)==set(names) and all(set(values)<=ALLOWED for values in axioms.values())
        result['axioms'] = axioms
    if opts.receipt:
        opts.receipt.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print('Compiled PrimeEndpoints, audited 13 theorems, and checked all integers 1–200,000.')


if __name__=='__main__':
    main()
