"""c1-last-dom: the shape fact C1UntopShape (V3TopC1U.lean, 2026-11-19) and C1TopNoKid (V3C1Lit.lean) as stated.
C1 matrices, T = M.take x, c0 the last counted child of r in T.
  untopped c0: q - 1 in CL_T(c0), every child of c0 in T is <= q - 1, upg_M(q - 1) = q;
  topped c0: CL_T(c0) = [].
usage: nice -n 15 python3 probe_untop_shape.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SROT: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None or q == r: return cnt, ex
    clM = C.CL(r)
    if clM and clM[-1] == q: return cnt, ex
    if C.upg(x - 1) is not None: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    clT = CT.CL(r)
    if not clT: cnt['CL_T(r) empty'] += 1; return cnt, ex
    c0 = clT[-1]
    if CT.e.topped(c0):
        ok = CT.CL(c0) == []
        k = 'C1TopNoKid ' + ('holds' if ok else 'FAILS'); cnt[k] += 1; keep(ex, k, (len(M), ms(M)))
    else:
        a = (q - 1) in CT.CL(c0); b = all(d <= q - 1 for d in CT.ch(c0)); u = C.upg(q - 1) == q
        k = 'C1UntopShape ' + ('holds' if (a and b and u) else 'FAILS (cl %s, last %s, upg %s)' % (a, b, u))
        cnt[k] += 1; keep(ex, k, (len(M), ms(M)))
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for kk, v in e.items(): keep(exs, kk, v)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for kk, v in e.items(): keep(best, kk, v)
    print('matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
