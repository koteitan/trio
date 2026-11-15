"""Sum the lines of a resid.py log. usage: python3 resid_sum.py LOG..."""
import sys, json, collections
tot = collections.Counter(); exs = {}; nsets = 0; nm = 0
for fn in sys.argv[1:]:
    for line in open(fn):
        d = json.loads(line); nsets += 1; nm += d['matrices']
        tot.update(d['counts'])
        for k, v in d['examples'].items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
print('sets', nsets, 'matrices', nm)
for k, v in sorted(tot.items()): print(v, k)
for k, v in sorted(exs.items()): print('EX', k, v)
