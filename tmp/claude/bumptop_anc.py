"""t = 1, r = P_1(x): strict ancestors d of r on the row-0 path that are bump children of their parent.
Is arg(o(d)) == arg(o(r))?  Compare v(d) with v(r). (2026-11-15)"""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
from pv2 import load
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter()
    if not M < SRO: return cnt
    x = len(M) - 1
    if x < 1 or M[x][2] != 0 or M[x][1] == 0: return cnt
    C = Ctx(M)
    if not C.ok: return cnt
    r = C.e.par(1, x)
    if r is None: return cnt
    cnt['r bump child=%s' % (C.e.par(0, r) is not None and M[r] == C.e.bump(C.e.par(0, r)))] += 1
    d = C.e.par(0, r)
    while d is not None:
        c = C.e.par(0, d)
        if c is not None and M[d] == C.e.bump(c):
            cnt['anc bump d: arg(d)==arg(r)=%s v(r)<v(d)=%s' % (C.o(d)[1] == C.o(r)[1], lt(C.v(r), C.v(d)))] += 1
        d = c
    return cnt
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter()
    with Pool(3) as pool:
        for f in sets:
            for c in pool.imap_unordered(measure, load(f), chunksize=200): tot.update(c)
    for k, v in sorted(tot.items()): print(v, k)
