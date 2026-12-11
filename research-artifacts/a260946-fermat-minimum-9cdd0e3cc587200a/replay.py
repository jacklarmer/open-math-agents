"""Replay the five Lean modules under lake env with pinned Mathlib."""

import json
import os
from pathlib import Path
import shutil

import base_replay


MODULES = {
    'Formal': ['fourq_two_products', 'fourq_triangle'],
    'Classification': ['fourq_root_classification', 'fourq_least_hypotenuse'],
    'FermatWitness': ['fermat_residues', 'fermat_witness'],
    'FermatMinimum': ['hypotenuse_at_least_fifteen'],
    'FermatExact': ['fermat_least_hypotenuse'],
}


def run(lean, libraries):
    base_replay.MODULES = MODULES
    return base_replay.run(lean, libraries)


if __name__ == '__main__':
    libs = [Path(p).resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    result = run(shutil.which('lean') or 'lean', libs)
    recorded = Path(__file__).with_name('lean-replay.json')
    if recorded.is_file() and result != json.loads(recorded.read_bytes()):
        raise SystemExit('The replay differs from the signed source hashes or axiom reports.')
    print(json.dumps(result, indent=2))
