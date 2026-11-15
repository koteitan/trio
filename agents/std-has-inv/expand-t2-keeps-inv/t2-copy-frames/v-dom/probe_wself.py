"""probe_wself: on M alone, upgrade steps (q = P_0(x) != r): W = last (qnS), V' = qnS.
Are the components of W at the level 0 all <= Omega_{V'} ?   (it would give the case (B) of VDomUR3 at once)
Per step: the class of w = lev W (0, V, <V, >V), W < eps_0 or not, and the answer."""
from common import *
EPS0 = (Z, (ONE, Z, Z), Z)
def measure(matrix):
    cnt = collections.Counter(); ex = {}
    c = t2ctx(matrix)
    if c is None: return cnt, ex
    M, x, r, L, C = c
    def note(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    VM = C.v(r); q = C.e.par(0, x)
    if q is None or q == r: return cnt, ex
    X = sumN([ONE] + [C.bumpTerm(q, j) for j in C.ch(q) if j < x])
    V2 = Y.sf(Y.add(VM, Y.omega(X))); W = last(V2); w = W[0]
    cls = 'w=0' if w == Z else ('w=V' if w == VM else ('w<V' if lt(w, VM) else 'w>V'))
    if lt(W, EPS0): cnt['%s W < eps_0' % cls] += 1; return cnt, ex
    ok = all(le(g, (V2, Z, Z)) for g in comps(Z, W))
    note('%s W >= eps_0: comps of W at 0 all <= Om_V2: %s' % (cls, ok), ('V', T(VM), 'W', T(W)))
    return cnt, ex
if __name__ == '__main__':
    run(measure)
