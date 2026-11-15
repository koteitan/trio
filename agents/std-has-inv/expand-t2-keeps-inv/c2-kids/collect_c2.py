"""Collect the distinct C2 frames (matrix, x, r, q) recorded in tmp/codex/seedfo_C2_shapes_20261104 (all t = 2 C2 frames
of the 86 sets) into c2_frames.json (compact)."""
import json, glob
R = '/home/koteitan/proofs/trio'
seen = {}
for f in sorted(glob.glob(R + '/tmp/codex/seedfo_C2_shapes_20261104/set*.json')):
    d = json.load(open(f))
    for r in (d.get('records', []) if isinstance(d, dict) else d):
        if isinstance(r, dict) and 'matrix' in r:
            key = tuple(map(tuple, r['matrix']))
            if key not in seen: seen[key] = (r['x'], r['r'], r['q'])
out = [dict(M=[list(c) for c in k], x=v[0], r=v[1], q=v[2]) for k, v in seen.items()]
json.dump(out, open('c2_frames.json', 'w'))
print(len(out), 'distinct C2 matrices; max len', max(len(o['M']) for o in out), 'min len', min(len(o['M']) for o in out))
