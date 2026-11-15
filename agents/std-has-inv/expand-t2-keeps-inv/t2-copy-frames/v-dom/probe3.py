"""probe3: the summands q = psi_s(y) of V' that are absorbed in f(a) = add V' (sh A), A = sub a V, h = head(sh A) = psi_s'(y').
Per (i, absorbed q, level u): the relation of the subscripts (s vs s'), whether comps u q is empty,
whether every g in comps u q is <= Omega_{f a}, <= y' (if s' >= u), literally a component of f(a)."""
from common import *
def pfx_len(x, y):
    sx, sy = summ(x), summ(y); k = 0
    while k < len(sx) and k < len(sy) and sx[k] == sy[k]: k += 1
    return k
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    for n in (2, 3):
        seen = set()
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            if i in seen: continue
            seen.add(i)
            fa = shf(V, V2, a)
            kf = pfx_len(V2, fa); sV2 = summ(V2)
            if kf == len(sV2): cnt['no absorption (column)'] += 1; continue
            h = summ(fa)[kf]
            for q in sV2[kf:]:
                s, y, _ = q
                rel = 's=s2' if s == h[0] else ('s<s2' if lt(s, h[0]) else 's>s2')
                for u in us:
                    cq = comps(u, q)
                    if not cq: note('%s empty comps' % rel); continue
                    cfa = comps(u, fa)
                    om = all(le(g, (fa, Z, Z)) for g in cq)
                    omV = all(le(g, (V2, Z, Z)) for g in cq)
                    lit = all(g in cfa for g in cq)
                    a3 = all(le(g, (fa, Z, Z)) or any(le(g, d) for d in cfa) for g in cq)
                    note('%s s=0:%s u=0:%s comps: <=Om_fa:%s <=Om_V2:%s lit:%s alt1or3:%s' % (rel, s == Z, u == Z, om, omV, lit, a3),
                         (n, i, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'fa', T(fa), 'q', T(q)))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
