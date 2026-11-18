"""c1-last-dom: why X1 = spArg(V, 0, sum of o_T over CL_T(r)) ends with o_T(c0) in C1 (2026-11-19).  At the last
counted child c0 of r in T = M.take x, with o_T(c0) = psi_s(y) and B the state before c0:
  trig : B < y and Omega_V < psi_s(y) (the frame rewrites);
  cut  : cut(s + 1, y) = y (the rewrite would drop psi_s(y)), split by whether y = 0;
  top  : c0 topped in T or not;  last : the row-1 parent of the last counted child d of c0, and v_T(d) <= s or not.
usage: nice -n 15 python3 probe_x1tail.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, spa, sumN
import ytosk_eval as Y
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
    if not clT: cnt['no counted child'] += 1; return cnt, ex
    c0 = clT[-1]; V = CT.v(r)
    B = CT.pre(r, clT[:-1])
    s, y, _ = CT.o(c0)
    trig = lt(B, y) and lt((V, Z, Z), (s, y, Z))
    cutall = Y.cut(Y.add(s, ONE), y) == y
    top = CT.e.topped(c0)
    cl0 = CT.CL(c0)
    if cl0:
        d = cl0[-1]; p1 = CT.e.par(1, d)
        lastk = 'last cnt child of c0: P1 = %s, v <= s: %s' % ('c0' if p1 == c0 else 'other', le(CT.v(d), s))
    else: lastk = 'c0 has no counted child'
    key = 'top %s, trig %s, y = 0: %s, cut(s+1,y) = y: %s; %s' % (top, trig, y == Z, cutall, lastk)
    cnt[key] += 1; keep(ex, key, (len(M), ms(M), r, q, c0))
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
