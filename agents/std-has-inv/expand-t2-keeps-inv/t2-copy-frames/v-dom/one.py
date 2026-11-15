"""one: print the VDomUR antecedent instances of one matrix, with the components."""
from common import *
from measure_res import descend
import ast as pyast
M = pyast.literal_eval('[' + sys.argv[1].replace(')(', '),(') + ']')
M, x, r, L, C = t2ctx(M)
print('x', x, 'r', r, 'L', L, 'q0', C.e.par(0, x))
for n in (2, 3):
    seen = set()
    for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
        ast_ = descend(V, a); A = Y.sub(ast_, V)
        if not A: continue
        h = (A[0], A[1], Z); sV = summ(V); fa = shf(V, V2, ast_)
        for u in us:
            if not lt(u, h[0]): continue
            for q in summ(V2):
                if not lt(q, h) or (h[0] == V and q in sV): continue
                if (n, i, u, q) in seen: continue
                seen.add((n, i, u, q))
                print('n', n, 'i', i, 'u', T(u), 'q', T(q), 'comps', [T(g) for g in comps(u, q)], 's=V', h[0] == V, 'upg(r+L)', CN.upg(r + L))
print('V', T(V)); print('V2', T(V2))
