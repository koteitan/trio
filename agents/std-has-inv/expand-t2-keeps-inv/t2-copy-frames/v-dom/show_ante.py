"""show_ante: print instances of the antecedent of VDomUR (q absorbed at the base, u < s, not via V)."""
from common import *
from measure_res import descend
def show(matrix, lim=[0]):
    c = t2ctx(matrix)
    if c is None: return
    M, x, r, L, C = c
    for n in (2, 3):
        seen = set()
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            ast = descend(V, a); A = Y.sub(ast, V)
            if not A: continue
            h = (A[0], A[1], Z); sV = summ(V)
            for u in us:
                if not lt(u, h[0]): continue
                for q in summ(V2):
                    if not lt(q, h) or (h[0] == V and q in sV): continue
                    key = (n, i, u, q)
                    if key in seen: continue
                    seen.add(key)
                    print(mstr(M), 'n', n, 'r', r, 'i', i, 'P.col(i)', CP.M[i], '\n   u', T(u), '| V', T(V), '| V2', T(V2), '| a', T(a), '| a*', T(ast), '| h', T(h), '| q', T(q))
                    lim[0] += 1
                    if lim[0] >= 12: raise SystemExit
if __name__ == '__main__':
    for f in SETS:
        if f.split('/')[-1].replace('.pkl', '') in sys.argv[1:]:
            data = load(f); random.seed(3); random.shuffle(data)
            for m in data[:3000]: show(m)
