"""probe5: the base of the term recursion for VDomU.
descend(V, a): while the head of sub a V has a subscript s0 > V, replace a by s0.  a* = descend(V, a).
Then A* = sub a* V is 0 or its head h = psi_s(y) has s <= V (sh fixes A*, f(a*) = add V' A*).
Term lemma (to be proved in Lean): VDomU at a follows from VDomU at a* (same B).
At the base, per summand q of V' and frame level u, the cases:
  kept      : q is kept in add V' A*                      (literal)
  nocomp    : comps u q is empty or all 0
  lowlev    : lev h <= u   (then q < h has lev q <= u: no comps, or same level and standard form)   (automatic)
  viaV      : lev h = V and q is a summand of V            (literal through the subscript of h)
  RES       : the rest = the antecedent of the residual VDomUR; with whether the conclusion holds."""
from common import *
def descend(V, a):
    while True:
        A = Y.sub(a, V)
        if A and lt(V, A[0]): a = A[0]
        else: return a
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
            ast = descend(V, a)
            if not le(V, ast): note('BAD a* < V'); continue
            A = Y.sub(ast, V); fa = shf(V, V2, ast); sB = sh(V, V2, B)
            if fa != Y.add(V2, A): note('BAD f(a*) != add V2 A*')
            cnt['frames'] += 1
            if ast != a: cnt['frames with a* != a'] += 1
            if not A: cnt['base A*=0'] += len(us); continue
            h = (A[0], A[1], Z); sV = summ(V); sfa = summ(fa)
            for u in us:
                cfa = comps(u, fa)
                for q in summ(V2):
                    if not lt(q, h): cnt['q kept'] += 1; continue
                    cq = comps(u, q)
                    if not cq or all(g == Z for g in cq): cnt['q absorbed: nocomp'] += 1; continue
                    if le(h[0], u): cnt['q absorbed: lowlev'] += 1; continue
                    if h[0] == V and q in sV: cnt['q absorbed: viaV'] += 1; continue
                    ok = all(le(g, (fa, Z, Z)) or le(g, sB) or any(le(g, d) for d in cfa) for g in cq)
                    om = all(le(g, (fa, Z, Z)) for g in cq)
                    note('RES n=%d levh=V:%s q in V:%s levq=levh:%s concl:%s allOm:%s' % (n, h[0] == V, q in sV, q[0] == h[0], ok, om),
                         (i, cc, 'u', T(u), 'V', T(V), 'V2', T(V2), 'a', T(a), 'a*', T(ast), 'q', T(q)))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
