import json, random, collections
from c2lib import *
rows = json.load(open('c2_frames.json'))
cnt = collections.Counter()
for row in rows[:400]:
    M = [tuple(c) for c in row['M']]; r = row['r']; q = row['q']; x = row['x']
    C = Ctx(M)
    if not C.ok: continue
    cnt['e2(r)=%d' % M[r][2]] += 1
    cnt['q col rel r: (%d,%d,%d)' % (M[q][0] - M[r][0], M[q][1] - M[r][1], M[q][2])] += 1
    cnt['upg(q-1)==q: %s' % (C.upg(q - 1) == q)] += 1
    cnt['who upgs to q: %s' % sorted(set(('q-1' if i == q - 1 else 'desc') for i in range(len(M)) if C.upg(i) == q))] += 1
    cnt['q-block len %d' % (x - q + 1)] += 1
    cnt['upg(x-1)=%s' % ('q' if C.upg(x - 1) == q else ('anc of r' if C.upg(x - 1) < r else ('r' if C.upg(x - 1) == r else 'between')))] += 1
for k, v in sorted(cnt.items()): print(v, k)
