"""c1-lev-t (2026-12-11): does the consumer of C1LevT need the level premise?  Case C1 as in probe_chainkey.py,
N = M[n] (n = 2, 3), s = v_N(q).  For every u <= V among 0 and the subscripts of X1, s, V, and every component g of s
at u not a component of V at u: is g <= Omega_s, g <= X1, (u != V and g <= X1 + Omega_s), or g <= a component of V at u?  (The disjuncts of the
VSmallRAll conclusion at the frame (r, q) of N; u ranges over all levels, not only the path levels of r in N.)
usage: nice -n 15 python3 probe_need.py SET.(pkl|json) [procs]"""
import sys, pickle, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le
import trio, ytosk_eval as Y
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def keep(ex, key, v):
    if key not in ex or v[0] < ex[key][0]: ex[key] = v
def comps(u, t):
    out = []
    while t:
        s, y, c = t
        if not lt(s, u):
            out.append(y); out += comps(u, y); out += comps(u, s)
        t = c
    return out
def subs(t, out):
    while t:
        s, y, c = t
        out.append(s); subs(s, out); subs(y, out); t = c
def add(a, b): return Y.add(a, b)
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
    V = C.v(r); X1 = CT.o(r)[1]
    for n in (2, 3):
        N = trio.expand(M, n); CN = Ctx(N)
        if not CN.ok: continue
        s = CN.o(q)[0]
        Om = (s, Z, Z)
        us = [Z]; subs(X1, us); subs(s, us); subs(V, us)
        seen = set()
        for u in us:
            if lt(V, u) or repr(u) in seen: continue
            seen.add(repr(u))
            cv = comps(u, V)
            for g in comps(u, s):
                if g in cv: continue
                a = le(g, Om); b = le(g, X1); c = (u != V) and le(g, add(X1, Om)); d = any(le(g, h) for h in cv)
                key = 'g<=Om %s, g<=X1 %s, (u!=V, g<=X1+Om) %s, g<=comp of V %s, u==V %s' % (a, b, c, d, u == V)
                cnt[key] += 1; keep(ex, key, (len(M), ms(M), n, Y.tstr(u), Y.tstr(g)))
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
    print('matrices', len(data))
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
