"""c1-lev-t (2026-12-11): probe_mt.py at every counted frame (k, c) with c a row-0 ancestor of r (or r), not only
along the chain of rewriting frames: the walk continues past frames that do not rewrite and past uncounted links.
Based on probe_mt.py: the comparison of probe_chainkey.py without N.  Case C1 as there, T = M.take x.
Going up from c = r while c is a counted child of k = P_0(c) in M and in T: does the frame (k, c) rewrite in M,
in T (B = the state before c; it is the same in M and T)?  The chain frames of C1LevT rewrite in N, hence in M
(Y <= XM and the same v(k), subscript and B, measured in probe_chainkey.py).  If "rewrites in M => rewrites in T"
holds along this chain, the comparison B < Y => B < X1 is a statement about M and M.take x alone.
With CASES= (empty) every t = 2 matrix is counted, by case (q = r, q the last counted child of r, C1, C2).
usage: [CASES=C1,C2,...] nice -n 15 python3 probe_mt.py SET.(pkl|json) [procs]"""
import sys, pickle, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
import os
CASES = [c for c in os.environ.get('CASES', 'C1').split(',') if c]   # CASES= (empty) for all t = 2 cases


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
    if r is None or q is None: return cnt, ex
    clM = C.CL(r)
    if q == r: case = 'q = r'
    elif clM and clM[-1] == q: case = 'q last counted'
    elif C.upg(x - 1) is not None: case = 'C2'
    else: case = 'C1'
    if CASES and case not in CASES: return cnt, ex
    CT = Ctx(M[:x])
    if not CT.ok: return cnt, ex
    cnt['%s matrices' % case] += 1
    c = r; depth = 0
    while True:
        k = C.e.par(0, c)
        if k is None: break
        cl = CT.CL(k); clm = C.CL(k)
        if c not in clm:
            cnt['%s anyanc: uncounted in M (%s)' % (case, 'at r' if depth == 0 else 'above r')] += 1
            c = k; depth += 1; continue
        if c not in cl:
            cnt['%s anyanc: counted in M, not in T' % case] += 1; keep(ex, 'notT', (len(M), ms(M), k, c))
            c = k; depth += 1; continue
        B = CT.pre(k, cl[:cl.index(c)]); BM = C.pre(k, clm[:clm.index(c)])
        sM, yM, _ = C.o(c); sT, yT, _ = CT.o(c)
        rM = lt(BM, yM) and lt((C.v(k), Z, Z), (sM, yM, Z))
        rT = lt(B, yT) and lt((CT.v(k), Z, Z), (sT, yT, Z))
        key = '%s anyanc frame (%s): same B %s, same v(k) %s, rewrites in M %s, in T %s' % (case,
            'at r' if depth == 0 else 'above r', B == BM, C.v(k) == CT.v(k), rM, rT)
        cnt[key] += 1; keep(ex, key, (len(M), ms(M), k, c))
        pass
        c = k; depth += 1
    return cnt, ex


def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for kk, v in e.items(): keep(exs, kk, v)
    return tot, exs


if __name__ == '__main__':
    f = sys.argv[1]
    data = json.load(open(f)) if f.endswith('.json') else pickle.load(open(f, 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for kk, v in e.items(): keep(best, kk, v)
    print('set', f, 'matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()):
        if 'M True, in T False' in kk or 'same B False' in kk or 'same v(k) False' in kk: print('EX', kk, v)
