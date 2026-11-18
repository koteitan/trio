"""FDInWLow (2026-11-19, codex task 20): what is left of FDInW after the term lemmas of V3ACpFFDLow.lean.
At the rewriting copy frames of probe_fdin_rootw.py, at the levels u < V only:
  field 1: the summands q of V' with AbsBase V V' u (desc V (size a) a) q, and their components g at u
           ('f1 absbase comps'; 'f1 fails' if g is not dominated in f(a));
  field 2: the components g of B or s with not g <= B + Omega_s where the first alternative of FDRootW fails
           ('f2 needs (2)'), split by whether some component e of V at u with g <= e is lost in V'
           ('f2 needs a lost e'), and failures ('f2 fails').
usage: nice -n 15 python3 probe_fdinw_low.py FAMILY.pkl [NPROC]"""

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
import ytosk_eval as Y
def size(t): return 0 if not t else 1 + size(t[0]) + size(t[1]) + size(t[2])
def lev(t): return Z if not t else t[0]
def head(t): return Z if not t else (t[0], t[1], Z)
def summ(t):
    out = []
    while t: out.append((t[0], t[1], Z)); t = t[2]
    return out
def desc(V, n, a):
    for _ in range(n):
        if lt(V, lev(Y.sub(a, V))): a = lev(Y.sub(a, V))
        else: break
    return a
def absbase(V, V2, u, a, q):
    d = Y.sub(a, V)
    return q in summ(V2) and lt(q, head(d)) and lt(u, lev(d)) and q not in summ(lev(d))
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
                astar = desc(V, size(a), a)
                for u in us:
                    if not lt(u, V): continue
                    cfa = comps(u, fa)
                    dom = lambda d: le(d, (fa, Z, Z)) or any(le(d, e) for e in cfa)
                    for q in summ(V2):
                        if not absbase(V, V2, u, astar, q): continue
                        for g in comps(u, q):
                            cnt['f1 absbase comps'] += 1
                            if not dom(g):
                                cnt['f1 fails'] += 1
                                if 'f1 fails' not in ex: ex['f1 fails'] = (len(M), ms(M), n, i, c)
                    ca, cV, cV2 = comps(u, a), comps(u, V), comps(u, V2)
                    for g in comps(u, B) + comps(u, s):
                        if le(g, lowP): continue
                        if any(le(g, d) and dom(d) for d in ca): continue
                        cnt['f2 needs (2)'] += 1
                        lost = [e for e in cV if le(g, e) and e not in cV2]
                        if lost: cnt['f2 needs a lost e'] += 1
                        if not all(dom(e) for e in lost):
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
