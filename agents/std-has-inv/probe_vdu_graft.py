"""VDomU (V3T2VRAK3.lean, the residual hVD of the top theorems) on the grafted family, present and weak form (2026-11-16).
At the copy frames of P = M[n-1] (n = 2, 3; r <= i, le1 P r i, counted child c, B the state before c, levels u in
LevAt P i with u <= V), for every g in comps u V':
  STRONG: g <= Omega_{f a}  or  g <= sh B  or  g <= a component of f(a) at u           (the present VDomU)
  WEAK  : the same with  g <= app (sh B) Omega_{s'}  in place of g <= sh B, s' = the subscript of sh(o(c))
          (the weak second alternative of the repaired vra; at a copy frame u <= V < V' <= f(a), so u is below the own level)
Same frames and helpers as tmp/claude/measure_vdu.py.
usage: nice -n 15 python3 probe_vdu_graft.py FAMILY.pkl [NPROC]"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, comps, split, succ
from vracopy import sh, shf, frames
import probe_t2vra_esc as E
import trio
from multiprocessing import Pool
def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def measure(M):
    M = [list(c) for c in M]; cnt = collections.Counter(); ex = None
    x = len(M) - 1
    if x < 1 or M[x][2] == 0 or not [tuple(c) for c in M] < [tuple(c) for c in SRO]: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x)
    if r is None: return cnt, ex
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        _, pP = frames(CP)
        V = CP.v(r); V2 = CN.v(r + L)
        for i in range(r, len(P)):
            if not E.le1(CP, r, i): continue
            cl = CP.CL(i); a = CP.v(i); fa = shf(V, V2, a)
            for idx, c in enumerate(cl):
                B = CP.pre(i, cl[:idx]); sB = sh(V, V2, B)
                s = CP.o(c)[0]; s2 = shf(V, V2, s) if lt(V, s) else s
                wb = app(sB, (s2, Z, Z))
                for u in pP[i] | {a}:
                    if not le(u, V): continue
                    cfa = comps(u, fa)
                    for g in comps(u, V2):
                        cnt['components'] += 1
                        if le(g, (fa, Z, Z)) or any(le(g, d) for d in cfa) or le(g, sB): continue
                        cnt['STRONG fails'] += 1
                        if not le(g, wb):
                            cnt['WEAK fails'] += 1
                            # does the copy frame (i + L, c + L) of N rewrite, with a nonzero high part?
                            cy = sh(V, V2, CP.o(c)); s3, y3, _ = cy
                            trig = lt(sB, y3) and lt((fa, Z, Z), (s3, y3, Z))
                            hi = split(y3, (succ(s3), Z, Z))[0] != Z
                            cnt['WEAK fails: copy frame rewrites %d, hi != 0 %d' % (trig, hi)] += 1
                            if trig and hi:
                                cnt['WEAK fails where the copy frame is used'] += 1
                                if ex is None: ex = (len(M), ms(M), n, i, c)
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = []
    for M in batch:
        c, e = measure(M); tot.update(c)
        if e: exs.append(e)
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = []
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 50] for i in range(0, len(data), 50)]):
            tot.update(c); best = sorted(best + e)[:3]
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for b in best: print('EX', b)
