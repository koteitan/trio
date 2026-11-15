"""probe6: the instances of the antecedent of VDomUR that have a nonzero component.
Class: s = V (then q is not a summand of V) or s < V;  q = last V' or a summand of V;  lev q;
and how the conclusion holds: all g <= Omega_{f a*} / all g literally in comps u (f a*)."""
from common import *
from measure_res import descend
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
            ast = descend(V, a); A = Y.sub(ast, V)
            if not A: continue
            h = (A[0], A[1], Z); sV = summ(V); sV2 = summ(V2); fa = shf(V, V2, ast)
            for u in us:
                if not lt(u, h[0]): continue
                for q in sV2:
                    if not lt(q, h) or (h[0] == V and q in sV): continue
                    cq = [g for g in comps(u, q) if g != Z]
                    if not cq: cnt['antecedent, zero components only'] += 1; continue
                    cfa = comps(u, fa)
                    note('NONZERO %s q=%s levq=%s | allOm=%s allLit=%s' % (
                        's=V' if h[0] == V else 's<V', 'lastV2' if q == last(V2) and q not in sV else ('inV' if q in sV else 'other'),
                        '0' if q[0] == Z else ('=s' if q[0] == h[0] else '<s'),
                        all(le(g, (fa, Z, Z)) for g in cq), all(g in cfa for g in cq)),
                        (n, i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a*', T(ast), 'q', T(q)))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
