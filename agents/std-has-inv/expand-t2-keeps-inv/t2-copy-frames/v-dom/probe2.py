"""probe2: VDomU, only the components g of V' above Omega_{f(a)} (the first alternative fails).
Per (frame, level, g): where g sits in V' and which alternative holds.
  kept = g is a component of the summand prefix of V' that survives in f(a) = add V' (sh A)
  lit  = g in comps u (f a);  a3 = g <= some d in comps u (f a);  a2 = g <= sh B."""
from common import *
def pfx_len(x, y):
    sx, sy = summ(x), summ(y); k = 0
    while k < len(sx) and k < len(sy) and sx[k] == sy[k]: k += 1
    return k
def from_summ(l):
    t = Z
    for q in reversed(l): t = (q[0], q[1], t)
    return t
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
            kf = pfx_len(V2, fa); sV2 = summ(V2)
            keptT = from_summ(sV2[:kf]); lostT = from_summ(sV2[kf:])
            pre = pfx_len(V, V2) == len(summ(V))
            for u in us:
                cfa = comps(u, fa); ck = comps(u, keptT)
                for g in set(comps(u, V2)):
                    if le(g, (fa, Z, Z)): cnt['g <= Om_fa'] += 1; continue
                    kept = g in ck
                    lit = g in cfa
                    a3 = any(le(g, d) for d in cfa); a2 = le(g, sB)
                    note('HARD pre=%s a=V:%s kept=%s lit=%s a3=%s a2=%s' % (pre, a == V, kept, lit, a3, a2),
                         (n, i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'fa', T(fa), 'B', T(B), 'g', T(g)))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
