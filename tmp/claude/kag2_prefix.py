"""In t = 2 frames (r = P_2(x)), n = 2, 3: is V = v_P(r) (P = M[n-1]) a summand-prefix of V' = v_N(r + L) (N = M[n])?"""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tools', '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD', '/home/koteitan/proofs/trio/tmp/claude']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le
import trio
from pv2 import load
def summ(t):
    out = []
    while t != Z:
        out.append((t[0], t[1])); t = t[2]
    return out
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter()
    if not M < SRO: return cnt
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt
    C = Ctx(M)
    if not C.ok: return cnt
    r = C.e.par(2, x)
    if r is None: return cnt
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        V = CP.v(r); V2 = CN.v(r + L)
        cnt['frames'] += 1
        cnt['prefix=%s' % (summ(V2)[:len(summ(V))] == summ(V))] += 1
        cnt['V<V2=%s' % lt(V, V2)] += 1
    return cnt
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter()
    with Pool(2) as pool:
        for f in sets:
            for c in pool.imap_unordered(measure, load(f), chunksize=200): tot.update(c)
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
