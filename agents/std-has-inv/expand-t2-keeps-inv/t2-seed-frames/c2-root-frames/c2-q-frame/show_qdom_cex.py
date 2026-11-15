"""Print the components of s' = v_N(q) that escape QDom (<= Omega_{s'}, <= X', <= a component of V) for one C2 matrix.
usage: nice -n 15 python3 show_qdom_cex.py "(0,0,0)(1,1,1)..." [n]"""
import sys, os, re
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'c2-root-rel'))
import probe_c2res as PR
from probe_c2res import A, trio, Y, Z, ONE, lt, le, lhd, lhdE, summ, mstr, spa, sumN, split, succ, H, comps
from lhd_exact import indices
from fdom_exact import frame_dom
M = [tuple(map(int, t)) for t in re.findall(r'\((\d+),(\d+),(\d+)\)', sys.argv[1])]
n = int(sys.argv[2]) if len(sys.argv) > 2 else 2
t = Y.tstr
C, r, q, Lc0, c0 = PR.c2(M)
x = len(M) - 1; clM = Lc0 + [c0]; V = C.v(r)
N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
XM = spa(V, sumN([C.o(d) for d in clM])); Xp = spa(V, sumN([CN.o(d) for d in clM])); sq, yq, _ = CN.o(q)
print('columns', len(M), ' r, c0, q, x =', r, c0, q, x, ' col r, c0, q:', M[r], M[c0], M[q])
print('V =', t(V)); print('s\' =', t(sq)); print('v_M(q) =', t(C.v(q)))
print('X\' =', t(Xp)); print('X_M =', t(XM)); print('Y =', t(yq)); print('H(s\',Y) =', t(H(sq, yq)))
print('FrameDom V X\' s\' H(s\',Y):', frame_dom(V, Xp, sq, H(sq, yq)))
us = set([Z, V]); indices(sq, us); indices(V, us); indices(Xp, us)
for u in sorted([u for u in us if le(u, V)], key=lambda a: t(a)):
    cv = comps(u, V)
    print('level u =', t(u), ' comps u V =', [t(d) for d in cv])
    for g in comps(u, sq):
        ok = le(g, (sq, Z, Z)) or le(g, Xp) or any(le(g, d) for d in cv)
        if not ok:
            print('   escapes: g =', t(g))
            print('      g <= X\' + Omega_{s\'}:', le(g, Y.add(Xp, (sq, Z, Z))), ' g < Y:', lt(g, yq), ' g <= H:', le(g, H(sq, yq)),
                  ' g <= a component of X\' at u:', any(le(g, d) for d in comps(u, Xp)),
                  ' g <= a component of Y at u:', any(le(g, d) for d in comps(u, yq)),
                  ' g <= a component of X_M at u:', any(le(g, d) for d in comps(u, XM)))
