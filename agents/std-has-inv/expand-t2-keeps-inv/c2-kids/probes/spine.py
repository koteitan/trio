"""Shape of the changed calls in (r, q) at C2 frames (recorded and generated): N = M[n] against M.
Spine = the chain q-1 = p_0, p_1 = P_0(p_0), ..., p_m = (the child of r that contains q-1).
For each frame: are all changed calls (b, i), r < i < q, on the spine; the type of each spine step:
  cnt   : p_{i-1} is the last counted child of p_i, v(p_i) unchanged, the earlier counted children unchanged
  bump  : p_{i-1} is a bump child of p_i
  uncnt : p_{i-1} is an uncounted non-bump child (upgrade target and topped)
usage: spine.py file.json ...   (lists of matrices, or of dicts with key M)"""
import sys, json, collections
from c2lib import *
cnt = collections.Counter(); ex = {}
def note(k, M, info=None):
    cnt[k] += 1
    if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), mstr(M), info)
seen = set()
for f in sys.argv[1:]:
    for row in json.load(open(f)):
        M = [tuple(c) for c in (row['M'] if isinstance(row, dict) else row)]
        if tuple(M) in seen: continue
        seen.add(tuple(M))
        fr = c2frame(M)
        if fr is None or fr['c0'] is None: continue
        C = fr['C']; c0 = fr['c0']; q = fr['q']; r = fr['r']
        cnt['C2 frames'] += 1
        spine = [q - 1]
        while C.e.par(0, spine[-1]) != r: spine.append(C.e.par(0, spine[-1]))
        ctop = spine[-1]
        note('top of the spine is c0: %s' % (ctop == c0), M)
        for n in (2, 3):
            N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
            CN = Ctx(N)
            if not CN.ok: cnt['N unresolved'] += 1; continue
            chg = [(k, i) for i in range(r + 1, q) for k in 'ov'
                   if (CN.o(i) if k == 'o' else CN.v(i)) != (C.o(i) if k == 'o' else C.v(i))]
            if not chg: note('n no change in (r, q)', M, (n,)); continue
            off = [c for c in chg if c[1] not in spine]
            note('n changed calls all on the spine: %s' % (not off), M, (n, r, q, c0, spine, off[:6]))
            note('n o(c0) changed: %s' % (('o', c0) in chg), M, (n,))
            types = []
            for a in range(1, len(spine)):
                p, ch = spine[a], spine[a - 1]
                if M[ch] == C.e.bump(p): t = 'bump'
                elif not C.counted(p, ch): t = 'uncnt'
                else:
                    cl = C.CL(p)
                    ok = (cl and cl[-1] == ch and CN.v(p) == C.v(p) and CN.CL(p) == cl
                          and all(CN.o(d) == C.o(d) for d in cl[:-1]))
                    t = 'cnt' if ok else 'cntX'
                types.append(t)
            note('n spine types: %s' % ' '.join(types), M, (n, r, q, c0, spine))
            vch = [i for k, i in chg if k == 'v']
            note('n v changes only at q-1: %s' % (vch == [q - 1]), M, (n, vch))
for k, v in sorted(cnt.items()): print(v, k)
for k, v in sorted(ex.items()):
    if 'False' in k or 'bump' in k or 'uncnt' in k or 'cntX' in k: print('EX', k, v)
