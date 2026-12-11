from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import anchor_cover

root = Path(__file__).resolve().parent
manifest = json.loads((root / 'manifest.json').read_bytes())
for name, expected in manifest['files'].items():
    if sha256((root / name).read_bytes()).hexdigest() != expected:
        raise ValueError('Checksum mismatch for ' + name)
with TemporaryDirectory() as work:
    result = Path(work) / 'result.json'
    anchor_cover.inspect(root / 'census.json', result)
    if json.loads(result.read_bytes()) != json.loads((root / 'expected.json').read_bytes()):
        raise ValueError('The replay differs from the certified output')
print('Verified all 382,611 compatible ninth-point extensions.')
