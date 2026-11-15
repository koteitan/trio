"""Graft test 2: the 32-column counterexample to HUAC (V3HUACFalse.lean).  For each column n that upgrades to an
ancestor, report whether comps(v(P_1 n)) are dominated by comps(v(n)) + [0], and test the t = 0 seeds on
M.take(n+1) ++ [(e0(n)+1, 0, 0)] and on M.take(k) ++ [(e0(k-1)+1,0,0)] for every k."""
from common import *
from lhd_exact import comps as comps_x, tmax
M0 = [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 1), (2, 1, 0), (3, 2, 1), (4, 2, 1), (5, 2, 0), (3, 2, 1), (4, 2, 0), (5, 3, 1), (6, 3, 1), (7, 2, 0), (6, 3, 0), (7, 4, 1), (8, 4, 1), (9, 2, 0), (8, 4, 0), (9, 5, 1), (10, 5, 1), (7, 4, 1), (8, 4, 1), (8, 4, 0), (9, 5, 1), (10, 5, 1), (11, 2, 0), (10, 5, 0), (11, 6, 1)]
def levels(t, acc):
    if not t: return
    acc.add(t[0]); levels(t[0], acc); levels(t[1], acc); levels(t[2], acc)
def dom(a, b):
    """every component of a (at each level u) is 0 or below a component of b"""
    us = {Z}; levels(a, us); levels(b, us)
    for u in us:
        mb = tmax(comps_x(u, b))
        for g in comps_x(u, a):
            if not le(g, mb): return False
    return True
def seeds(M, verbose=True):
    M = [tuple(c) for c in M]; x = len(M) - 1
    out = {}
    if not (M < SRO): return None
    C = Ctx(M)
    if not C.ok: return None
    r = C.e.par(0, x)
    if r is None: return None
    g = C.e.par(0, r); p = C.e.par(0, g) if g is not None else None
    T = Ctx(M[:x])
    out['strong'] = lhd(T.o(r), C.o(r))
    for n in (2, 3):
        N = expand(M, n); CN = Ctx(N)
        if not CN.ok: out['Nfail'] = True; continue
        for i in range(r):
            if not C.e12(i): continue
            for q, WM in abs_windows(C, CN, i):
                out['win n%d i%d%s' % (n, i, ' g' if i == g else (' p' if i == p else ''))] = lhd(q, WM)
        if g is None: continue
        if C.counted(g, r): out['S1 n%d' % n] = lhd(CN.o(g), C.o(g)) and isOT(CN.o(g))
        if M[r] == C.e.bump(g) and C.e12(g): out['S2 n%d' % n] = lhd(CN.v(g), C.v(g))
        if p is not None and C.e12(p) and M[g] == C.e.bump(p): out['S3 n%d' % n] = lhd(CN.v(p), C.v(p))
    return out
if __name__ == '__main__':
    C = Ctx(M0)
    for n in range(len(M0)):
        k = C.upg(n)
        if k is not None and k < n:
            p1 = C.e.par(1, n)
            print('n', n, M0[n], 'upg to ancestor', k, 'HUAC dom:', dom(C.v(p1) if p1 is not None else Z, C.v(n)))
    for k in range(2, len(M0) + 1):
        for a in range(1, M0[k - 1][0] + 2):
            M = M0[:k] + [(a, 0, 0)]
            s = std(M)
            if not s: continue
            res = seeds(M)
            if res is None: continue
            bad = [kk for kk, v in res.items() if v is False and kk != 'strong']
            print(k, (a, 0, 0), 'std', s, res, 'BAD' if bad else '')
