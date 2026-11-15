"""show_b: print instances of the case (B) of VDomUR3 (the last summand W of V' >= eps_0, absorbed at the base)."""
from common import *
from measure_res import descend
EPS0 = (Z, (ONE, Z, Z), Z)
def show(matrix, lim=[0]):
    c = t2ctx(matrix)
    if c is None: return
    M, x, r, L, C = c
    if C.e.par(0, x) == r: return
    for n in (2, 3):
        seen = set()
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            ast = descend(V, a); A = Y.sub(ast, V)
            if not A: continue
            h = (A[0], A[1], Z); sV = summ(V); W = last(V2)
            if lt(W, EPS0) or not lt(W, h) or W in sV: continue
            fa = shf(V, V2, a)
            for u in us:
                if not lt(u, h[0]) or (n, i, u) in seen: continue
                seen.add((n, i, u))
                cfa = comps(u, fa)
                how = ['Om' if le(g, (fa, Z, Z)) else ('lit' if g in cfa else ('alt3' if any(le(g, d) for d in cfa) else 'B?')) for g in comps(u, W)]
                print(mstr(M), '\n  n', n, 'r', r, 'q', C.e.par(0, x), 'i', i, P_col(CP, i), 'u', T(u), '| V', T(V), '| W', T(W), '| h', T(h), '| a==a*', a == ast,
                      '| lev h == V', h[0] == V, '| lev W', T(W[0]), '| comps', [T(g) for g in comps(u, W)], how)
                lim[0] += 1
                if lim[0] >= 10: raise SystemExit
def P_col(CP, i): return CP.M[i]
if __name__ == '__main__':
    for f in SETS:
        if f.split('/')[-1].replace('.pkl', '') in sys.argv[1:]:
            data = load(f); random.seed(11)
            if len(data) > 2500: data = random.sample(list(data), 2500)
            for m in data: show(m)
