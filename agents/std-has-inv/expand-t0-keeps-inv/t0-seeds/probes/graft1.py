"""Graft test: cut the known 39-column AbsWN counterexample so that the failing column becomes a seed column."""
from common import *
M0 = [(0,0,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,0),(3,2,1),(4,2,1),(5,2,0),(3,2,1),(4,2,1),(5,1,0),(6,2,1),(7,2,1),(8,2,0),(6,2,1),(7,2,1),(8,1,0),(9,2,1),(10,2,1),(11,2,0),(9,2,1),(10,2,1),(11,1,0),(12,1,0),(12,1,0),(12,0,0),(13,1,1),(14,1,1),(14,1,1),(10,2,0),(11,3,1),(12,3,1),(13,1,0),(14,1,0),(15,0,0)]
M1 = [(0,0,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,1),(3,1,0),(1,1,1),(2,1,0),(3,2,1),(4,2,1),(5,2,0),(3,2,1),(4,2,1),(5,1,0),(6,2,1),(7,2,1),(8,2,0),(6,2,1),(7,2,1),(8,1,0),(9,2,1),(10,2,1),(11,2,0),(9,2,1),(10,2,1),(11,1,0),(12,2,0),(12,2,0),(12,0,0),(13,1,1),(14,1,1),(10,2,0),(11,3,1),(12,3,1),(13,1,0),(14,2,0),(15,0,0)]
def test(M):
    M = [tuple(c) for c in M]
    x = len(M) - 1
    print('len', len(M), 'last', M[x], 'std', std(M), 'below SRO', M < SRO)
    C = Ctx(M)
    if not C.ok: print('  eval fails'); return
    r = C.e.par(0, x); g = C.e.par(0, r); p = C.e.par(0, g) if g is not None else None
    print('  r,g,p', r, g, p, 'cols', M[r], M[g] if g is not None else None, M[p] if p is not None else None)
    T = Ctx(M[:x])
    print('  drop at r strong:', lhd(T.o(r), C.o(r)), ' o\'(r)=', tstr(T.o(r)), ' o(r)=', tstr(C.o(r)))
    for n in (2, 3):
        N = expand(M, n); CN = Ctx(N)
        if not CN.ok: print('  N eval fails'); continue
        for i in range(r):
            if not C.e12(i): continue
            for q, WM in abs_windows(C, CN, i):
                print('  n', n, 'window at i', i, M[i], 'AbsAt', lhd(q, WM))
        if g is None: continue
        if C.counted(g, r):
            print('  n', n, 'S1 node lhd', lhd(CN.o(g), C.o(g)), 'isOT', isOT(CN.o(g)))
        if M[r] == C.e.bump(g) and C.e12(g):
            print('  n', n, 'S2', lhd(CN.v(g), C.v(g)))
        if p is not None and C.e12(p) and M[g] == C.e.bump(p):
            print('  n', n, 'S3', lhd(CN.v(p), C.v(p)))
for M in (M0, M1):
    for cut, a in ((36, 13), (37, 14), (38, 15)):
        test(M[:cut] + [(a, 0, 0)]) if cut < len(M) - 1 else test(M)
    print('----')
    for cut in range(30, len(M)-1):
        a = M[cut-1][0] + 1
        test(M[:cut] + [(a, 0, 0)])
    print('====')
