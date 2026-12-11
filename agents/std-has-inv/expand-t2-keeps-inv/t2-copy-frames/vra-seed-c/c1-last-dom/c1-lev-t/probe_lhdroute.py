"""c1-lev-t (2026-12-11): a route to C1LevTM through Lhd.  Case C1 as in probe_mt.py, T = M.take x,
X_M = arg o_M(r), X_1 = arg o_T(r).  If Lhd z X_1 X_M (Lean FS.lean: X_1 < X_M and for every u and c in (X_1, X_M]
the components of X_1 at u are dominated by those of c), then a state B with a level u where some component of X_1
is above every component of B (and 0) is not in (X_1, X_M], and B != X_1.  Counts:
  (a) Lhd z X_1 X_M (exact, tools/lhd_exact.py), and LhdE of the o values;
  (b) at every counted frame (k, c) of M and T with c a row-0 ancestor of r (or r) that rewrites in M (B = the state
      before c): whether y_T = arg o_T(c) and y_M = arg o_M(c) are equal or y_T Lhd y_M, whether the subscripts agree, and
      whether some level u has a nonzero component of y_T above every component of B (then B is not in [y_T, y_M]).
usage: nice -n 15 python3 probe_lhdroute.py SET.pkl [procs]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, summ, succ, comps
import lhd_exact as LX
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def tmax(l):
    m = Z
    for g in l:
        if lt(m, g): m = g
    return m
def indices(t, acc):
    if not t: return
    acc.add(t[0]); indices(t[0], acc); indices(t[1], acc); indices(t[2], acc)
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
    XM = C.o(r)[1]; X1 = CT.o(r)[1]; V = C.v(r)
    oM = C.o(r); oT = CT.o(r)
    la = LX.lhd(X1, XM); lo = LX.lhdE(oT, oM)
    key = 'C1: Lhd z X1 XM %s, LhdE o_T(r) o_M(r) %s' % (la, lo)
    cnt[key] += 1; keep(ex, key, (len(M), ms(M)))
    c = r; depth = 0
    while True:
        k = C.e.par(0, c)
        if k is None: break
        cl = CT.CL(k); clm = C.CL(k)
        if c not in clm: c = k; depth += 1; continue
        if c not in cl:
            cnt['frame counted in M, not in T'] += 1; c = k; depth += 1; continue
        B = CT.pre(k, cl[:cl.index(c)])
        sM, yM, _ = C.o(c); sT, yT, _ = CT.o(c)
        rM = lt(B, yM) and lt((C.v(k), Z, Z), (sM, yM, Z))
        rT = lt(B, yT) and lt((CT.v(k), Z, Z), (sT, yT, Z))
        where = 'at r' if depth == 0 else 'above r'
        if rM:
            ly = 'same' if yT == yM else ('Lhd' if LX.lhd(yT, yM) else 'NOT Lhd')
            us = set([Z]); indices(yT, us); indices(B, us)
            good = [u for u in us if any(lt(Z, g) and all(lt(h, g) for h in comps(u, B)) for g in comps(u, yT))]
            key = '%s, rewrites in M: y_T vs y_M %s, s_T = s_M %s, rewrites in T %s, undominated level of y_T over B %s' % (
                where, ly, sT == sM, rT, bool(good) or yT == yM)
            cnt[key] += 1; keep(ex, key, (len(M), ms(M), k, c))
        c = k; depth += 1
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for kk, v in e.items(): keep(exs, kk, v)
    return tot, exs
if __name__ == '__main__':
    f = sys.argv[1]; data = pickle.load(open(f, 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for kk, v in e.items(): keep(best, kk, v)
    print('set', f.split('/')[-1], 'matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
