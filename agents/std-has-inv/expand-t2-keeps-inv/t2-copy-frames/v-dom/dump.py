"""Dump the values V, V', a, f(a) at the copy frames of a few small t = 2 matrices."""
from common import *
def dump(M, n=2):
    c = t2ctx(M)
    if c is None: print('not t2'); return
    M, x, r, L, C = c
    print('M', mstr(M), 'x', x, 'r', r, 'L', L, 'n', n)
    seen = set()
    for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
        if not seen: print('  V =', T(V), ' V2 =', T(V2), ' p1 =', C.e.par(1, x), ' vM(x) =', T(C.v(x)))
        if i in seen: continue
        seen.add(i)
        print('  i', i, 'a =', T(a), ' fa =', T(shf(V, V2, a)), ' us', [T(u) for u in us], 'CL', cl)
if __name__ == '__main__':
    import ast
    for s in sys.argv[1:]:
        M = ast.literal_eval('[' + s.replace(')(', '),(') + ']')
        for n in (2, 3): dump(M, n)
