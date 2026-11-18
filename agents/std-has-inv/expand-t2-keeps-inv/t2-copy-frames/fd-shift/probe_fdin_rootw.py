"""FDInW (the restated fd-inputs, 2026-11-18) per rewriting copy frame, in the form of the Lean draft (codex task 15).
Field 1: VDomF V V' a (the components of V' at every level u <= f(a) are <= Omega_{f a} or below a component of f(a)).
Field 2: FDRootW V V' a B s: for u <= V and every component g of B or s at u with not g <= B + Omega_s,
  (1) g <= d for a component d of a at u that is dominated in f(a), or
  (2) every component e of V at u with g <= e is dominated in f(a).
"Dominated in f(a)": <= Omega_{f a} or <= a component of f(a) at u.
The levels: 0, V and every subscript of V, V', f(a), a, B, s (comps u t only changes at these values).
A copy of std-has-inv/probe_fdin_need.py with the exact field 2.
usage: nice -n 15 python3 probe_fdin_rootw.py FAMILY.pkl [NPROC]"""

import sys, pickle, collections
from multiprocessing import Pool
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, comps
from vracopy import sh, shf
from lhd_exact import indices
import probe_t2vrak as K
import trio


def app(x, y): return y if not x else (x[0], x[1], app(x[2], y))
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)


def measure(matrix):
    M = [tuple(c) for c in matrix]; cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x)
    if r is None: return cnt, ex
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        V = CP.v(r); V2 = CN.v(r + L)
        for i in range(r, len(P)):
            if not K.le1(CP, r, i): continue
            cl = CP.CL(i); a = CP.v(i); fa = shf(V, V2, a)
            for idx, c in enumerate(cl):
                s, y, tail = CP.o(c)
                if tail != Z or not lt(V, s): continue
                B = CP.pre(i, cl[:idx])
                if not (lt(B, y) and lt((a, Z, Z), (s, y, Z))): continue
                cnt['rewriting frames'] += 1
                lowP = app(B, (s, Z, Z))
                us = {Z, V}
                for t in (V, V2, fa, a, B, s): indices(t, us)
                bad = False
                for u in us:
                    if lt(fa, u): continue
                    cfa = comps(u, fa)
                    dom = lambda d: le(d, (fa, Z, Z)) or any(le(d, e) for e in cfa)
                    for g in comps(u, V2):
                        cnt['f1 comps'] += 1
                        if not dom(g):
                            cnt['f1 fails'] += 1
                            if 'f1 fails' not in ex: ex['f1 fails'] = (len(M), ms(M), n, i, c)
                    if lt(V, u): continue
                    ca, cV = comps(u, a), comps(u, V)
                    for g in comps(u, B) + comps(u, s):
                        cnt['f2 g'] += 1
                        if le(g, lowP): cnt['f2 g <= B + Omega_s'] += 1; continue
                        alt2 = all(dom(e) for e in cV if le(g, e))
                        alt1 = any(le(g, d) and dom(d) for d in ca)
                        if alt2 and not alt1: cnt['f2 by (2) only'] += 1
                        if alt1 and not alt2: cnt['f2 by (1) only'] += 1
                        if not (alt1 or alt2):
                            cnt['f2 fails'] += 1; bad = True
                            if 'f2 fails' not in ex or len(M) < ex['f2 fails'][0]:
                                ex['f2 fails'] = (len(M), ms(M), n, i, c)
                if bad: cnt['frames with an f2 failure'] += 1
    return cnt, ex


def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for k, v in e.items():
            if k not in exs or v[0] < exs[k][0]: exs[k] = v
    return tot, exs


if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 2) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 20] for i in range(0, len(data), 20)]):
            tot.update(c)
            for k, v in e.items():
                if k not in best or v[0] < best[k][0]: best[k] = v
    print('matrices', len(data))
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(best.items()): print('EX', k, v)
