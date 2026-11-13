"""HDiagLoc design (2026-11-14): t = 1 last column x, r = P_1(x). Column walk from (o, r) (colwalk.walk):
(a) every o-call (o, i) after the start has v(i) > v(r); (b) cof(arg(o(r))) == big v(r); (c) arg(o(r)) != 0."""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, cof
from pv2 import load
from colwalk import walk
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter()
    if not M < SRO: return cnt
    x = len(M) - 1
    if x < 1 or M[x][2] != 0 or M[x][1] == 0: return cnt
    C = Ctx(M)
    if not C.ok: return cnt
    r = C.e.par(1, x)
    if r is None: return cnt
    seen, stop = walk(C, M, ('o', r))
    Vr = C.v(r)
    oks = all(lt(Vr, C.v(i)) for kind, i in seen[1:] if kind == 'o')
    cnt['(a) v(i) > v(r) on o-calls=%s' % oks] += 1
    B = C.o(r)[1]
    cnt['(c) arg(r)!=0=%s' % (B != Z)] += 1
    if B != Z:
        cb = cof(B)
        cnt['(b) cof B == big v(r)=%s' % (cb == ('big', Vr))] += 1
    cnt['walk reaches x=%s' % any(i == x for _, i in seen)] += 1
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
