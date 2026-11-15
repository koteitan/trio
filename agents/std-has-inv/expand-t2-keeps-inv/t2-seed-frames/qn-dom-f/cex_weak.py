"""At the counterexamples: which weaker bounds hold at the failing frame of N = M[2]?
For the frame (r, Lc, q) of N: a = v(r), pre = B, o_N(q) = psi_s(y).  For every level/cut u <= a and every g in comps(u, s):
  W1: g <= Omega_s or g <= pre + Omega_s or below a component of a at u          (weak VSmallRAll, at the levels of r)
  W2: g <= y  or below a component of y at u  or below a component of a at u      (at every cut)
usage: python3 cex_weak.py '(0,0,0)...' ..."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qn6 import *
from qnshow import parse
import trio
for s_ in sys.argv[1:]:
    M = parse(s_); x = len(M) - 1; r = par(M, 2, x); q = par(M, 0, x)
    N = [tuple(c) for c in trio.expand([list(c) for c in M], 2)]
    C = Ctx(N); assert C.ok
    fN, pN = frames(C)
    cl = C.CL(r); idx = cl.index(q); a = C.v(r); B = C.pre(r, cl[:idx]); s, y, _ = C.o(q)
    lev = set(u for u in pN[r] | {a} if not lt(a, u))
    us = set([Z, a]) | lev; levels(a, us); levels(s, us); levels(B, us); levels(y, us)
    print('N = M[2], frame (%d, %d): a = %s, pre = %s' % (r, q, Y.tstr(a), Y.tstr(B)))
    print('  s =', Y.tstr(s)); print('  y =', Y.tstr(y)); print('  levels of r:', [Y.tstr(u) for u in lev])
    for u in sorted(us, key=Y.tstr):
        if lt(a, u): continue
        ca = comps(u, a); cy = comps(u, y); cb = comps(u, B)
        for g in comps(u, s):
            old = le(g, (s, Z, Z)) or le(g, B) or any(le(g, d) for d in ca)
            oldF = g == Z or old or any(le(g, d) for d in cb)
            w1 = le(g, (s, Z, Z)) or le(g, app(B, (s, Z, Z))) or any(le(g, d) for d in ca)
            w2 = le(g, y) or any(le(g, d) for d in cy) or any(le(g, d) for d in ca)
            if not oldF or (u in lev and not old):
                print('  u = %s%s  g = %s : VSmallRAll bound %s, FrameDom-type bound %s, W1 %s, W2 %s' % (
                    Y.tstr(u), ' (level)' if u in lev else '', Y.tstr(g), old, oldF, w1, w2))
