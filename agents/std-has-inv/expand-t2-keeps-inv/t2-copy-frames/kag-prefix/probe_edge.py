"""probe_edge: the candidate residual KAEdge for the first field of KAG2P.
KAEdge(V, V', u): every summand q of V that is not a summand of V' has all its components at u <= Omega_{V'}.
Per (frame, level): prefix (V a summand prefix of V'), number of lost summands, and for the lost ones:
  all g <= Om_{V'};  all g <= Om_{V'} or <= a component of last(V');  all g <= Om_{V'} or <= a component of V'.
Also the shape V' = add V W with W = last V' (single)."""
from common import *
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    for n in (2, 3):
        done = set()
        for CN, CP, V, V2, i, a, cl, idx, cc, B, us in copy_frames(M, r, L, n):
            sV, sV2 = summ(V), summ(V2)
            if not done:
                note('root n=%d: V2 = add V (last V2): %s  V = v_M(r): %s' % (n, V2 == Y.add(V, last(V2)), V == C.v(r)))
            lost = [q for q in sV if q not in sV2]
            for u in us:
                if u in done: continue
                done.add(u)
                if not lost: cnt['level: no lost summand'] += 1; continue
                gs = [g for q in lost for g in comps(u, q)]
                if all(g == Z for g in gs): cnt['level: lost summands without nonzero components'] += 1; continue
                cW = comps(u, last(V2)); cV2 = comps(u, V2)
                e1 = all(le(g, (V2, Z, Z)) for g in gs)
                e2 = all(le(g, (V2, Z, Z)) or any(le(g, d) for d in cW) for g in gs)
                e3 = all(le(g, (V2, Z, Z)) or any(le(g, d) for d in cV2) for g in gs)
                note('level: lost with components: allOm=%s Om|W=%s Om|V2=%s' % (e1, e2, e3),
                     (n, 'u', T(u), 'V', T(V), 'V2', T(V2)))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
