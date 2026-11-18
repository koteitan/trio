"""c1-last-dom: where the components of qnS come from in T = M.take x (2026-11-19).  C1 matrices as in probe_c1.py.
c0 = the last counted child of r in T, k = the columns that upgrade to q in T (upg_T(k) = q), W = omega(1 + bump terms
of q before x) (so qnS = V + W).  Counts, per matrix:
  vq      : qnS = v_T(q)
  P1q     : the row-1 parent of q in T is r
  src     : the upgrade sources k of q: none / k = q - 1 / other; k a row-0 descendant of c0; k under a bump child of c0
  vk      : v_T(k) = v_T(P_1 k) + W  (the upgrade copies the last summand of v_T(q), and W is that summand)
  sub     : W is a subterm of v_T(c0) (reached through subscripts and arguments), and of X1
Matrices are tuples (Ctx compares columns with tuples).
usage: nice -n 15 python3 probe_c1src.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, spa, sumN
import ytosk_eval as Y
from multiprocessing import Pool
T = Y.tstr
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def subterms(t, acc):
    while t:
        acc.add(t); a, b, c = t
        subterms(a, acc); subterms(b, acc); t = c
        acc.add((a, b, Z))
    return acc
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def anc0(C, a, d):
    while d is not None and d > a: d = C.e.par(0, d)
    return d == a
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
    cnt['C1 matrices'] += 1
    info = (len(M), ms(M), r, q)
    V = C.v(r)
    W = Y.omega(sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x]))
    Sq = Y.add(V, W)
    clT = CT.CL(r)
    X1 = spa(CT.v(r), sumN([CT.o(d) for d in clT]))
    k = 'vq ' + ('qnS = v_T(q)' if CT.v(q) == Sq else 'qnS != v_T(q)'); cnt[k] += 1; keep(ex, k, info)
    k = 'P1q ' + ('= r' if CT.e.par(1, q) == r else '!= r'); cnt[k] += 1; keep(ex, k, info)
    if not clT: cnt['no counted child of r in T'] += 1; return cnt, ex
    c0 = clT[-1]
    srcs = [kk for kk in range(x) if CT.upg(kk) == q]
    if not srcs: cnt['src none'] += 1; keep(ex, 'src none', info)
    for kk in srcs:
        pos = 'k = q-1' if kk == q - 1 else 'k other'
        d0 = 'desc of c0' if anc0(CT, c0, kk) else 'not desc of c0'
        bumps = [j for j in CT.ch(c0) if M[j] == CT.e.bump(c0)]
        ub = 'under a bump child of c0' if any(anc0(CT, j, kk) for j in bumps) else 'not under a bump child of c0'
        key = 'src %s, %s, %s' % (pos, d0, ub); cnt[key] += 1; keep(ex, key, info + (kk, c0))
        p1 = CT.e.par(1, kk)
        ok = CT.v(kk) == Y.add(CT.v(p1) if p1 is not None else Z, W)
        key = 'vk ' + ('v_T(k) = v_T(P1 k) + W' if ok else 'NOT'); cnt[key] += 1; keep(ex, key, info + (kk,))
    st0 = subterms(CT.v(c0), set()); stX = subterms(X1, set())
    key = 'sub W in v_T(c0): %s, in X1: %s' % (W in st0, W in stX); cnt[key] += 1; keep(ex, key, info + (T(W), T(CT.v(c0))))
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
