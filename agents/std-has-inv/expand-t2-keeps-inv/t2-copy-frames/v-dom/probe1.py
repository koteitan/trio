"""probe1: VDomU field by field at the copy frames. Which alternative is needed, and the shape of (V, V', a).
Shapes: V = Q ++ R, V' = Q ++ W (Q the longest common summand prefix). pre = (R = 0).
a = Q' ++ A with A = sub a V.  absorb = V' is not a summand prefix of f(a) = add V' (sh A)."""
from common import *
def cpfx(x, y):
    sx, sy = summ(x), summ(y); k = 0
    while k < len(sx) and k < len(sy) and sx[k] == sy[k]: k += 1
    return k, sx, sy
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    for n in (2, 3):
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            fa = shf(V, V2, a); sB = sh(V, V2, B)
            k, sV, sV2 = cpfx(V, V2)
            pre = k == len(sV)
            kf, _, sfa = cpfx(V2, fa)
            absorb = kf < len(sV2)
            for u in us:
                cV2 = comps(u, V2)
                if not cV2: note('no comps'); continue
                cfa = comps(u, fa)
                if all(g in cfa for g in cV2):
                    note('all g in comps(fa) pre=%s absorb=%s' % (pre, absorb)); continue
                bad = [g for g in cV2 if g not in cfa]
                a1 = all(le(g, (fa, Z, Z)) for g in bad)
                a3 = all(any(le(g, d) for d in cfa) for g in bad)
                a2 = all(le(g, sB) for g in bad)
                ok = all(le(g, (fa, Z, Z)) or le(g, sB) or any(le(g, d) for d in cfa) for g in bad)
                note('LOST pre=%s absorb=%s a1=%s a2=%s a3=%s ok=%s' % (pre, absorb, a1, a2, a3, ok),
                     (n, i, cc, T(u), T(V), T(V2), T(a), T(fa), T(B), [T(g) for g in bad]))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
