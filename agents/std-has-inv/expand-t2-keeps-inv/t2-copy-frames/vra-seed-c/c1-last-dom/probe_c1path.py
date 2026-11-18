"""c1-last-dom: the row-0 path from k = q - 1 up to r in T = M.take x, step by step (2026-11-19).  C1 matrices as in
probe_c1.py, matrices as tuples.  For each step (child j -> its row-0 parent p, from j = k until p = r):
  kind : 'cnt-last' (j is counted at p and is the last child of p), 'cnt-notlast', 'bump-last' (j is a bump child of
         p and the last child), 'bump-notlast', 'unc-last' (j not counted and not a bump child: a topped upgrade
         target), 'unc-notlast'; a bump child j is entered from its last child, so for 'bump-*' the step is from the
         last child of j into v_T(p) through omega.
  carry: whether every component of W at the levels u <= V of r in T is a component of o_T(p) at u  ('carry ok'),
         given that it was one of o_T(j) (or, for bump-*, of the o of the child of j on the path).
At r: whether o_T(c0) is the last summand of X1 ('X1 ends with o(c0)'), and 'X1 = arg of o(c0)' (the trigger cut
everything).  The path signature (the list of kinds) is counted too.
usage: nice -n 15 python3 probe_c1path.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, spa, sumN
from vracopy import frames
import ytosk_eval as Y
from multiprocessing import Pool
T = Y.tstr
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def summ(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out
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
    fT, pT = frames(CT)
    UT = [u for u in pT[r] | {CT.v(r)} if not lt(V, u)]
    def has(t):
        return all(g in comps(u, t) for u in UT for g in comps(u, W))
    j = q - 1; sig = []
    cur_ok = has(CT.o(j))
    cnt['start o(k) carries W: %s' % cur_ok] += 1
    while True:
        p = CT.e.par(0, j)
        if p is None: cnt['path left r'] += 1; break
        chp = CT.ch(p); last = (chp[-1] == j)
        if M[j] == CT.e.bump(p): kind = 'bump'
        elif CT.counted(p, j): kind = 'cnt'
        else: kind = 'unc'
        kind += '-last' if last else '-notlast'
        sig.append(kind)
        ok = has(CT.o(p))
        key = 'step %s, p %s: carry %s' % (kind, 'r' if p == r else 'not r', 'ok' if ok else 'LOST')
        cnt[key] += 1; keep(ex, key, info + (j, p))
        j = p
        if p == r: break
    cnt['sig ' + ' '.join(sig)] += 1
    clT = CT.CL(r)
    if clT:
        c0 = clT[-1]
        X1 = spa(CT.v(r), sumN([CT.o(d) for d in clT]))
        sx = summ(X1)
        key = 'X1 ends with o(c0): %s' % (bool(sx) and sx[-1] == CT.o(c0)); cnt[key] += 1; keep(ex, key, info)
        cnt['X1 = arg of o(c0): %s' % (X1 == CT.o(c0)[1])] += 1
        key = 'W comps in X1: %s' % has(X1); cnt[key] += 1; keep(ex, key, info)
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
