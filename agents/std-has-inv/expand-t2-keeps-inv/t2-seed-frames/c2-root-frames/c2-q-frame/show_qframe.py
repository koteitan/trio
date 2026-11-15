"""Print the terms of the frame of q at r in N = M[n] for one C2 matrix (default: the smallest one of the 86 sets).
usage: show_qframe.py ["(0,0,0)(1,1,1)..."] [nmax]"""
import sys, os, re
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'c2-root-rel'))
import probe_c2res as PR
from probe_c2res import A, trio, Y, Z, ONE, lt, le, lhd, lhdE, summ, mstr, spa, sumN, split, succ, H
from probe_fdsh import sh, shf
ms = sys.argv[1] if len(sys.argv) > 1 else '(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,2,0)(3,2,1)(4,2,1)(5,1,0)(4,2,1)'
nmax = int(sys.argv[2]) if len(sys.argv) > 2 else 4
M = [tuple(map(int, t)) for t in re.findall(r'\((\d+),(\d+),(\d+)\)', ms)]
t = Y.tstr
C, r, q, Lc0, c0 = PR.c2(M)
x = len(M) - 1; clM = Lc0 + [c0]; V = C.v(r)
T = A.ctx(M[:x])
print('M =', mstr(M)); print('r, c0, q, x =', r, c0, q, x, ' CL_M(r) =', clM, ' CL_T(r) =', T.CL(r))
print('V = v(r)        =', t(V))
print('v_M(q)          =', t(C.v(q)))
print('X_M             =', t(spa(V, sumN([C.o(d) for d in clM]))), '  (state of r in M)')
print('X_T             =', t(spa(T.v(r), sumN([T.o(d) for d in T.CL(r)]))), '  (state of r in M.take x), v_T(r) = v_M(r):', T.v(r) == V)
for d in clM: print('  o_M(%d) = %s   o_T(%d) = %s' % (d, t(C.o(d)), d, t(T.o(d))))
Xprev = None
for n in range(2, nmax + 1):
    N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
    s1 = CN.v(q); Xp = spa(V, sumN([CN.o(d) for d in clM])); sq, yq, _ = CN.o(q)
    print('--- n =', n)
    print('s\' = v_N(q)      =', t(s1))
    for d in clM: print('  o_N(%d) = %s' % (d, t(CN.o(d))))
    print('X\'              =', t(Xp), '  (state before q)')
    print('Y (arg of o_N q) =', t(yq))
    hi, lo = split(yq, (succ(sq), Z, Z))
    print('hi, lo           =', t(hi), '|', t(lo))
    print('o_N(x\')          =', t(CN.o(x)), ' v_N(x\') = s\':', CN.v(x) == s1)
    XN = spa(V, sumN([CN.o(d) for d in CN.CL(r)]))
    print('X_N full         =', t(XN), '  (state of r in N) = H(s\', Y):', XN == H(sq, yq))
    if Xprev is not None:
        print('sh V s\' (X_{n-1} full) =', t(sh(V, s1, Xprev)), ' = arg of o_N(x\'):', sh(V, s1, Xprev) == CN.o(x)[1])
    else:
        XT = spa(T.v(r), sumN([T.o(d) for d in T.CL(r)]))
        print('sh V s\' (X_T)   =', t(sh(V, s1, XT)), ' = arg of o_N(x\'):', sh(V, s1, XT) == CN.o(x)[1])
    Xprev = XN
