"""(a) of probe_tail_lev.py split by the argument of o_P(j): y = 0 or y != 0 (2026-11-18); (b) dropped.
Old docstring: Are the summands of v(j) - v(p) at levels <= v(p)?
nestedSubs V n X (V3VDomNested.lean) enters a summand psi_s'(y) only when V < s', so it is empty exactly when every
summand of X has its subscript <= V. probe_nested_src.py found it empty for X = s - V at all 39,246 frames where
NestedKeepLow is read. This probe asks how general that is:
  (a) P = M[n - 1] (n = 2, 3), V = v_P(r): every column j >= r of P with V < v_P(j), split by guarded (r is a row-1
      ancestor of j) or not;
  (b) the matrix X = M itself: every column j and every row-1 ancestor p of j with v(p) < v(j).
For each, the largest subscript of a summand of v(j) - V (resp. v(j) - v(p)): 0, nonzero and <= V, or > V; and
whether V is a summand prefix of v(j).
usage: nice -n 15 python3 probe_tail_lev.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le
import probe_t2vra_esc as E
import trio
from multiprocessing import Pool
import ytosk_eval as Y
T = Y.tstr
def summ(t):
    out = []
    while t:
        out.append((t[0], t[1], Z)); t = t[2]
    return out
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def cls(V, t):
    D = Y.sub(t, V); levs = [q[0] for q in summ(D)]
    if any(lt(V, l) for l in levs): k = 'some summand above V'
    elif any(l != Z for l in levs): k = 'all <= V, some nonzero'
    else: k = 'all at level 0'
    pre = 'prefix' if summ(t)[:len(summ(V))] == summ(V) else 'NOT prefix'
    return k, pre
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def measure(M):
    M = [list(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not [tuple(c) for c in M] < [tuple(c) for c in SRO]: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for j in ([] if True else range(len(M))):
        p = C.e.par(1, j)
        while p is not None:
            Vp, Vj = C.v(p), C.v(j)
            if lt(Vp, Vj):
                k, pre = cls(Vp, Vj)
                key = '(b) %s, V %s' % (k, pre); cnt[key] += 1
                keep(ex, key, (len(M), ms(M), 'j=%d p=%d' % (j, p), 'v(p)=' + T(Vp), 'v(j)=' + T(Vj)))
            p = C.e.par(1, p)
    # (a) on the expansions
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    r = C.e.par(2, x)
    if r is None: return cnt, ex
    for n in (2, 3):
        P = trio.expand(M, n - 1); CP = Ctx(P)
        if not CP.ok: continue
        V = CP.v(r)
        for j in range(r, len(P)):
            Vj = CP.v(j)
            if not lt(V, Vj): continue
            g = 'guarded' if E.le1(CP, r, j) else 'unguarded'
            g += ', y = 0' if CP.o(j)[1] == Z else ', y != 0'
            k, pre = cls(V, Vj)
            key = '(a) %s: %s, V %s' % (g, k, pre); cnt[key] += 1
            keep(ex, key, (len(M), ms(M), n, 'j=%d' % j, 'V=' + T(V), 'v(j)=' + T(Vj)))
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for k, v in e.items(): keep(exs, k, v)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c)
            for k, v in e.items(): keep(best, k, v)
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, v)
