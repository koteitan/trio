"""probe_ka: the two fields of KAG2P at the copy frames, field by field.
KA (field 1): d in comps u a.  a = Q ++ A with A = sub a V (Q = the part of a before sub a V; a prefix of V).
  prefix-case = the excluded case of KAG2P (V' = app V W).
  per (frame, level, d): d from A or from Q only; d <= Om_{f a} (alt1); d literally in comps u (f a); alt3.
KG (field 2): g in compsAN V u (sub s V), cv = psi_s(y), V < s.
  per (frame, level, g): g <= Om_s; g <= B; g literally in compsAN V u (sub a V); g <= some d there;
  and where s = v_P(c) comes from: P_1(c) = i or not; row 2 of c; upg."""
from common import *
def from_summ(l):
    t = Z
    for q in reversed(l): t = (q[0], q[1], t)
    return t
def is_prefix(V, V2):
    sV, sV2 = summ(V), summ(V2)
    return sV2[:len(sV)] == sV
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
            fa = shf(V, V2, a)
            A = Y.sub(a, V); sa = summ(a); Q = from_summ(sa[:len(sa) - len(summ(A))])
            pre = is_prefix(V, V2) and lt(V, V2)
            s, y, tl = CP.o(cc)
            for u in us:
                cfa = comps(u, fa); cA = comps(u, A)
                for d in set(comps(u, a)):
                    if le(d, (fa, Z, Z)): cnt['KA pre=%s d<=Om_fa' % pre] += 1; continue
                    src = 'A' if d in cA else 'Q'
                    lit = d in cfa; a3 = any(le(d, d2) for d2 in cfa)
                    note('KA pre=%s HARD from=%s lit=%s alt3=%s a=V:%s' % (pre, src, lit, a3, a == V),
                         (n, i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'fa', T(fa), 'd', T(d)))
                if tl == Z and lt(V, s):
                    dA = compsA(V, u, Y.sub(a, V)) if le(V, a) else []
                    p1 = CP.e.par(1, cc)
                    kind = 'p1=i' if p1 == i else 'p1!=i'
                    kind += ' e2=%d upg=%s' % (CP.M[cc][2], CP.upg(cc) is not None)
                    for g in set(compsA(V, u, Y.sub(s, V))):
                        if g in dA: cnt['KG g in compsA(a-V) literally'] += 1; continue
                        if le(g, (s, Z, Z)): cnt['KG g<=Om_s (%s)' % kind] += 1; continue
                        b = le(g, B); a3 = any(le(g, d) for d in dA)
                        note('KG HARD %s <=B:%s alt3:%s' % (kind, b, a3),
                             (n, i, cc, 'u', T(u), 'V', T(V), 'a', T(a), 's', T(s), 'B', T(B), 'g', T(g)))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
